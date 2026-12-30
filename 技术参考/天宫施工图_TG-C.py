"""K8 天宫 TG-C | CIV 施工图、单件放样及验收。Python 3.10+，仅标准库。

默认先验证再生成。--check 比对磁盘全部派生成果，不改写。
--edge 在 TemporaryDirectory 内渲染、量字、测图线及手册图片。
地标、街线、层原点、接口和物件约束只从一期总表读取。
图上平面用各用地西北角为临时工作原点，出表时严格回到父地标底心。
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from copy import copy, deepcopy
from dataclasses import dataclass, field
from decimal import Decimal
import hashlib
import heapq
import html
import itertools
import json
import math
from math import atan2, ceil, cos, degrees, dist, floor, hypot, pi, radians, sin, sqrt
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / '技术参考/天宫UE5放样坐标.json'
ZONE = 'TG-C'
EPS = 1e-7
NS = '{http://www.w3.org/2000/svg}'
PORTS = 'I09 I10 I11 I12 I13 I14 I21 I46 I50 I52'.split()
SIDES = 'NESW'
CN = dict(zip(SIDES, '北东南西'))
FACE = dict(zip(SIDES, [(0, -1), (1, 0), (0, 1), (-1, 0)]))
PAPER = '#fffdf6'
INK = '#152f39'
SEA = '#086963'
SEA2 = '#37988a'
PALE = '#dfefea'
BRICK = '#a83f2b'
BRONZE = '#8c5b20'
GOLD = '#e7b660'
BLUE = '#1c6385'
WATER = '#cae8ed'
STONE = '#536d70'
MUTED = '#506b71'
RULE = '#afc3bd'
TAN = '#f5e6cb'
MAUVE = '#ede6f4'
ROAD = '#f6dfad'
GREEN = '#e8eed9'
WALL = '#2e484a'
FAINT = '#edf2ef'
CORAL = '#fae6d8'


class Rejected(AssertionError):
    def __init__(self, code, detail):
        super().__init__(f'{code} | {detail}')
        self.code = code


def need(ok, code, detail):
    if not ok:
        raise Rejected(code, detail)


def unique(items):
    d = dict(items)
    need(len(d) == len(items), 'DUPLICATE_KEY', list(d))
    return d


def num(x, n=3):
    return f'{round(x, n):.{n}f}'.rstrip('0').rstrip('.') if n else str(round(x))


def csv(v, sep=', '):
    return sep.join(num(a) if isinstance(a, (int, float)) else str(a) for a in v)


def integer(v, factor=1000):
    z = Decimal(str(v))*factor
    need(z.is_finite() and z == z.to_integral_value(), 'PRECISION', (v, factor))
    return int(z)


def mm(v):
    return round(v*1000)


def measured(x, factor):
    return x//factor if x % factor == 0 else x/factor


def pairs(seq):
    return zip(seq, seq[1:])


def ring(poly):
    return list(pairs(list(poly)+[poly[0]]))


def corners(box):
    x, y, u, v = box
    return [(x, y), (u, y), (u, v), (x, v)]


def center(b):
    return (b[0]+b[2])/2, (b[1]+b[3])/2


def bounds(pts):
    xs, ys = zip(*pts)
    return min(xs), min(ys), max(xs), max(ys)


def pad(box, r):
    return box[0]-r, box[1]-r, box[2]+r, box[3]+r


def within(p, b, tol=EPS):
    return b[0]-tol <= p[0] <= b[2]+tol and b[1]-tol <= p[1] <= b[3]+tol


def inside(p, poly):
    x, y = p
    return bool(sum((a[1] > y) != (b[1] > y) and
                    x < (b[0]-a[0])*(y-a[1])/(b[1]-a[1])+a[0] for a, b in ring(poly)) % 2)


def intersect(a, b, tol=0):
    return a[0] < b[2]-tol and b[0] < a[2]-tol and a[1] < b[3]-tol and b[1] < a[3]-tol


def lerp(a, b, t):
    return tuple(x+(y-x)*t for x, y in zip(a, b))


def near(p, a, b):
    dx, dy = b[0]-a[0], b[1]-a[1]
    q = ((p[0]-a[0])*dx+(p[1]-a[1])*dy)/(dx*dx+dy*dy or 1)
    return tuple(round(x, 8) for x in lerp(a[:2], b[:2], max(0, min(1, q))))


def cut(a, b, box):
    """线段与闭 AABB 的参数交集。"""
    lo, hi = 0., 1.
    for k in (0, 1):
        d = b[k]-a[k]
        if abs(d) < EPS:
            if a[k] < box[k] or a[k] > box[k+2]:
                return None
            continue
        t, u = (box[k]-a[k])/d, (box[k+2]-a[k])/d
        lo, hi = max(lo, min(t, u)), min(hi, max(t, u))
        if lo > hi:
            return None
    return lo, hi


def line_gap(a, b, box):
    if cut(a, b, box):
        return 0.
    return min([dist(p, near(p, a, b)) for p in corners(box)] +
               [hypot(max(0, box[0]-p[0], p[0]-box[2]),
                      max(0, box[1]-p[1], p[1]-box[3])) for p in (a, b)])


def oriented(p, length, width, angle):
    c, s = cos(angle), sin(angle)
    return [(p[0]+c*x-s*y, p[1]+s*x+c*y)
            for x, y in corners((-length/2, -width/2, length/2, width/2))]


def tilt(a, b):
    return 100*(b[2]-a[2])/dist(a[:2], b[:2])


class Control:
    def __init__(self):
        raw = SOURCE.read_text('utf-8-sig')
        self.sha = hashlib.sha256(raw.encode()).hexdigest()
        self.data = d = json.loads(raw, object_pairs_hook=unique)
        self.cfg = d['zones'][ZONE]
        self.level, = self.cfg['sublevels']
        self.land = {k: m for k, m in d['landmarks'].items() if m['zone'] == ZONE}
        self.city = d['city']
        self.wards, self.markets = self.city['wards'], self.city['markets']
        self.ports = {k: v for k, v in d['cross_zone_interfaces'].items()
                      if any(e['sublevel'] == self.level for e in v['ends'])}
        self.tiles = d['sublevels'][self.level]['rects_xy_m']
        self.routes = d['routes']
        self.pos = dict(d['control_points'])
        self.pos.update({k: [integer(x, 10)/1000 for x in m['world_cm']]
                         for k, m in d['landmarks'].items()})
        self.pos.update({k: v['world_m'] for k, v in d['cross_zone_interfaces'].items()})
        self.pos.update({k: v['world_m'] for k, v in d['water_systems']['W1']['nodes'].items()
                         if 'world_m' in v})
        need(self.level == 'L_TG_TianShi' and len(self.land) == 39 and
             set(self.ports) == set(PORTS), 'DOMAIN', (self.level, len(self.land), list(self.ports)))
        need(all(v['sublevel'] == self.level and v['arch_style'] == 'CIV' for v in self.land.values()),
             'CIV', self.level)
        self.targets = {k: (ROOT/self.cfg[k]).resolve() for k in ('svg_dir', 'objects', 'manual')}
        need(self.targets == dict(svg_dir=ROOT/'天宫舆图/TG-C', objects=ROOT/'技术参考/天宫施工物件清册_TG-C.json',
                                  manual=ROOT/'天宫舆图/TG-C建筑施工说明与物件清册.md'), 'PATH', self.targets)

    def point(self, k):
        return tuple(self.pos[k]) if isinstance(k, str) else tuple(k)

    def xy(self, k):
        return self.point(k)[:2]

    def route(self, k):
        return [self.point(p) for p in self.routes[k]['points']]

    def rect(self, k):
        x, y = self.xy(k)
        l, w = self.land[k]['size_m'][:2]
        return x-l/2, y-w/2, x+l/2, y+w/2

    def valid_face(self, k, p):
        """在实际路线端点立断面，独立计算方向、左右路缘、洞顶及相邻坡。"""
        start, end = map(self.point, p['direction_refs'])
        found, samples = False, []
        for name, r in self.routes.items():
            if k not in r['points']:
                continue
            for a, b in pairs(self.route(name)):
                if self.point(k) in (a, b):
                    found |= {a, b} == {start, end}
                    samples.append((name, a, b, tilt(a, b)))
                    need(abs(tilt(a, b)) <= min(r['grade_max_pct'], p['grade_max_pct'])+EPS,
                         'GRADE', (k, name))
        need(found and samples, 'TANGENT', k)
        length = dist(start[:2], end[:2])
        dx = round((start[1]-end[1])*p['width_m']*500/length)
        dy = round((end[0]-start[0])*p['width_m']*500/length)
        x, y, z = map(integer, self.point(k))
        top = z+integer(p['clear_m'])
        face = [(x, y, z), (x-dx, y-dy, z), (x+dx, y+dy, z), (x+dx, y+dy, top), (x-dx, y-dy, top)]
        need(len(p['ends']) == 2, 'SEAM_COUNT', k)
        for side in p['ends']:
            origin = [integer(v) for v in self.data['sublevels'][side['sublevel']]['origin_m']]
            local = [side['local_mm'], *side['section_local_mm']]
            actual = [tuple(o+r for o, r in zip(origin, row)) for row in local]
            need(actual == face and all(type(z) is int for row in local for z in row), 'SEAM_MM', (k, actual))
        return face, samples


# 平面物理构件的世界位姿只生成一次。墙段、单扇门、屋盖和摆件均有可追索 ID。
@dataclass
class Part:
    row: dict
    kind: str
    center: tuple
    z: float
    l: float
    w: float
    h: float
    poly: list
    box: tuple
    group: str

    @property
    def id(self):
        return self.row['id']


@dataclass
class Opening:
    name: str
    tag: str
    side: str
    p: tuple
    width: float
    high: float
    depth: float
    motion: str
    sign: int
    thick: float
    inset: float = 0.0
    leaves: list = field(default_factory=list)
    recess: float = 0.0

    def shift(self, along, normal=0):
        a, b = (along, normal) if self.side in 'NS' else (normal, along)
        return self.p[0]+a, self.p[1]+b

    @property
    def raw(self):
        return self.width+2*self.thick if self.motion == 'swing' else self.width

    def leaf_pts(self, side, a):
        # 一对内开门，转轴在门枢厚度中心。90°实净宽已扣叶厚。
        span = (self.width+self.thick)/2
        return self.shift(side*span*(1-cos(a)), self.sign*(self.inset+span*sin(a)))


@dataclass
class Room:
    name: str
    tag: str
    box: tuple
    side: str
    door: Opening
    clear: float
    ridge: float
    tint: str
    eave: float
    cols: list
    axes: tuple


@dataclass
class Label:
    text: str
    pos: tuple
    area: tuple | None = None
    size: float = 5.4
    color: str = INK
    weight: int = 600


class Project:
    def __init__(self):
        self.c = Control()
        self.sites, self.rows = {}, []
        self.seq = Counter()
        self.tests, self.walks, self.sweeps = [], {}, []
        self.faces, self.edges, self.drawn = {}, {}, set()
        self.cells, self.ward_info, self.shops = [], {}, {}
        self.stations = {}

    def site(self, key, sheet, block=None, base=None, limits=None):
        tag = block or key
        need(tag not in self.sites, 'DUP_SITE', tag)
        s = Site(self, key, sheet, tag, base, limits)
        self.sites[tag] = s
        return s

    def reject(self, name, code, func, *args):
        try:
            func(*args)
        except Rejected as e:
            need(e.code == code, 'WRONG_REJECTION', (name, e))
            self.tests.append((name, code))
        else:
            raise AssertionError(f'漏检 {name} / {code}')


class Site:
    def __init__(self, project, key, sheet, block, base, limits):
        self.job, self.c = project, project.c
        self.k, self.sheet, self.block = key, f'TG-C-{sheet:03}', block
        self.base = base or self.c.rect(key)[:2]
        self.z0 = self.c.point(key)[2]
        self.l, self.w, self.h = limits or self.c.land[key]['size_m']
        self.parts, self.rooms, self.doors, self.labels = [], [], [], []
        self.routes, self.zones, self.marks, self.stars = [], [], [], []
        self.outline = corners((0, 0, self.l, self.w))
        self.cuts = []
        self.axes = ([0, self.l], [0, self.w])

    def world(self, local):
        return tuple(round(a+b, 6) for a, b in zip(self.base, local))

    def local(self, world):
        return tuple(round(b-a, 6) for a, b in zip(self.base, world))

    def label(self, text, x, y, area=None, size=5.4, col=INK, weight=600):
        self.labels.append(Label(text, (x, y), area, size, col, weight))

    def part(self, name, p, dims, tag, kind='wood', z=0, yaw=0, mat='榆木·髹褐',
             cam='Cutout', note='落地榫座，保留实体碰撞', layer='01', role='PROPS'):
        lm = self.c.land[self.k]
        seq = self.block.removeprefix('C_')
        self.job.seq[seq] += 1
        uid = f'TG-C-{seq}-{self.job.seq[seq]:04}'
        sizes = [mm(v) for v in dims]
        wx = [mm(self.base[i]+p[i]) for i in (0, 1)]+[mm(self.z0+z)]
        local = [measured(v-integer(o, 10), 1000) for v, o in zip(wx, lm['world_cm'])]
        yaw = round(yaw % 360, 6) % 360
        row = dict(id=uid, name=name, zone=ZONE, sheet=self.sheet, sublevel=self.c.level, building=self.k,
                   world_cm=[measured(v, 10) for v in wx], local_m=local, size_mm=sizes, yaw_deg=yaw,
                   fade_group=f"{lm['fade_group']}_{layer}_{tag}_{role}", camera_rule=cam,
                   material_group=mat, arch_style=lm['arch_style'], note=note)
        pos = self.local([v/1000 for v in wx])
        a, b, h = (v/1000 for v in sizes)
        poly = oriented(pos, a, b, radians(yaw))
        item = Part(row, kind, pos, round(wx[2]/1000-self.z0, 3), a, b, h, poly, bounds(poly), tag)
        self.parts.append(item)
        self.job.rows.append(row)
        return item

    def wall(self, a, b, tag, name='夯土包砖墙', t=.4, h=4.8, z=0, kind='wall'):
        ln = dist(a, b)
        need(ln > .004, 'WALL_LENGTH', (self.block, tag, a, b))
        return self.part(name, lerp(a, b, .5), (ln, t, h), tag, kind, z,
                         degrees(atan2(b[1]-a[1], b[0]-a[0])), '青砖·夯土' if kind == 'wall' else '灰石·包铁',
                         'Solid' if kind == 'outer' else 'Cutout',
                         f'轴端 {csv(a,"/")} 至 {csv(b,"/")} m，顶封实芯', role='WALL')

    def gate(self, pos, side, width, high, tag, name, t=.4, motion='slide', reverse=False, iron=False, inset=0):
        sign = (1 if side in 'NW' else -1)*(-1 if reverse else 1)
        thick = .12 if width >= 4 or iron else .08
        d = Opening(name, tag, side, pos, width, high, t, motion, sign, thick, inset)
        self.doors.append(d)
        if motion == 'pass':
            return d
        swing = motion == 'swing'
        for i in (-1, 1):
            half = (width+thick)/2 if swing else width/2
            point = d.shift(i*half/2, sign*inset if swing else sign*(t/2+thick/2+.02))
            side_name = ('西' if i < 0 else '东') if side in 'NS' else ('北' if i < 0 else '南')
            how = '转至90°' if swing else f'沿墙移 {mm(half)} mm'
            dest = ('南' if sign == 1 else '北') if side in 'NS' else ('东' if sign == 1 else '西')
            desc = f'闭位，{dest}侧{how}，全开净 {mm(width)}×{mm(high)} mm'
            d.leaves.append(self.part(name+'·'+side_name+'扇', point, (half, thick, high), tag,
                                      'bars' if motion == 'bar' else 'leaf', 0,
                                      0 if side in 'NS' else 90,
                                      '熟铁·穿栅' if motion == 'bar' else ('包铁·栎木' if iron else '朱漆·榆木'),
                                      'VisionBlocker', desc, role='GATE'))
        return d

    def band(self, a, b, tag, holes=(), t=.4, h=4.8, name='砖墙', kind='wall'):
        k = 0 if a[1] == b[1] else 1
        need(a[1-k] == b[1-k], 'ORTHO', (a, b))
        a, b = sorted((a, b))
        start = a
        for d in sorted(holes, key=lambda q: q.p[k]):
            left, right = d.shift(-d.raw/2), d.shift(d.raw/2)
            need(abs(d.p[1-k]-a[1-k]) < EPS and start[k] <= left[k]+EPS and right[k] <= b[k]+EPS,
                 'DOOR_EDGE', (tag, d.name, a, b, d.p))
            if dist(start, left) > .005:
                self.wall(start, left, tag, name, t, h, kind=kind)
            if h-d.high > .005:
                loc = d.sign*d.recess/2
                self.wall(d.shift(-d.raw/2, loc), d.shift(d.raw/2, loc), tag, d.name+'·门楣',
                          t-d.recess, h-d.high, d.high, 'lintel')
            start = right
        if dist(start, b) > .005:
            self.wall(start, b, tag, name, t, h, kind=kind)

    def enclosure(self, box, tag, holes, t=.4, h=4.8, name='院墙', kind='wall', omit=''):
        for side, (a, b) in zip(SIDES, ring(corners(box))):
            if side not in omit:
                self.band(a, b, tag, [d for d in holes if d.side == side], t, h, name, kind)

    def fence(self, holes, t, h, name, tag):
        # 地标界面不向街心扩出。门槛在原线，门枢及墙心向内收半墙厚。
        gs = []
        for d in holes:
            item = deepcopy(d)
            item.p = d.shift(0, d.sign*d.inset)
            gs.append(item)
        self.enclosure((t/2, t/2, self.l-t/2, self.w-t/2), tag, gs, t, h, name, 'outer')

    def column(self, p, tag, height=4.8, dia=.42, name='檐柱', z=0, layer='01', yaw=0):
        self.part(name+'·柱础', p, (dia+.22, dia+.22, .2), tag, 'base', z, yaw,
                  mat='青石·覆盆', cam='Solid', note='柱心同轴，顶面承木柱', layer=layer, role='BASE')
        return self.part(name, p, (dia, dia, height-.2), tag, 'col', z+.2, yaw, mat='丹漆·圆柱',
                         note='径按 L，梁下截断，实心封顶', layer=layer, role='POST')

    def roof(self, name, box, tag, start, ridge, layer='01'):
        return self.part(name+'·瓦顶', center(box), (box[2]-box[0], box[3]-box[1], ridge-start),
                         tag, 'roof', start, mat='筒瓦·灰陶', cam='RoofShadow',
                         note=f'底为梁下，檐口随切，脊 +{num(self.z0+ridge)} m，留投影代理', layer=layer, role='ROOF')

    def room(self, name, tag, box, side='S', width=3.2, at=None, high=3.8, clear=4.8,
             ridge=8, eave=.6, tint=TAN, piers=False, motion='slide', t=.36, iron=False,
             label=None, yoff=0, bays=None, covered=True):
        x, y, u, v = box
        cx, cy = center(box)
        pos = {'N': (cx, y), 'S': (cx, v), 'E': (u, cy), 'W': (x, cy)}[side]
        if at is not None:
            pos = (at, pos[1]) if side in 'NS' else (pos[0], at)
        d = self.gate(pos, side, width, high, tag,
                      name+('·铁栅栏' if motion == 'bar' else ('·包铁重门' if iron else '·门')), t, motion, iron=iron)
        self.enclosure(box, tag, [d], t, clear, name+'·墙')
        cols = []
        axes = ([x, u], [y, v])
        if piers:
            xs = bays or [x+.7, cx-2.4, cx+2.4, u-.7]
            ys = [y+.75, v-.75]
            axes = (xs, ys)
            for px in xs:
                for py in ys:
                    cols.append(self.column((px, py), tag, clear, .44, name+'·檐柱'))
            # 槛窗实装在外墙表面，窗棂与背板合成一件，保留视线阻挡。立面共用柱距。
            along = int(side in 'EW')
            for j, (aa, bb) in enumerate(pairs(axes[along]), 1):
                lo, hi = aa+.45, bb-.45
                if hi-lo < 1 or not (hi < pos[along]-d.raw/2 or lo > pos[along]+d.raw/2):
                    continue
                xy = d.shift((aa+bb)/2-pos[along], -d.sign*(t/2+.04))
                self.part(f'{name}·第{j}间槛窗', xy, (hi-lo, .08, 2.8), tag, 'window', .95,
                          90*along, '榆木·青绢', 'Cutout', '槛高 950，八格木棂，实背板不通行', role='WALL')
        if covered:
            self.roof(name, pad(box, eave), tag, clear, ridge)
        r = Room(name, tag, box, side, d, clear, ridge, tint, eave, cols, axes)
        self.rooms.append(r)
        if label != '':
            self.label(label or name, cx, cy+yoff, pad(box, -.35), 7.65 if u-x > 9 else 5.65)
        return r

    def trace(self, name, pts, color=SEA, w=.15):
        self.routes.append((name, pts, color, w))


# 天市。楼名取两垣，坊墙、坊门、井街按城网原值裁切。
def ward_key(c, name):
    for side, ch in [('西', 'W'), ('东', 'E')]:
        names = c.city['tower_order'][side]
        if name in names:
            return f'C_{ch}{names.index(name)+1}'
    raise KeyError(name)


def ward_skeleton(s, name, spec):
    gs = [s.gate(s.local(q), side, 6, 5, 'WARD', name+'坊'+CN[side]+'门',
                 .66, 'swing', inset=.33) for side, q in spec['gates'].items()]
    s.fence(gs, .66, 5.65, name+'坊墙', 'WARD')
    s.job.ward_info[name] = s, gs
    return gs


def city_sites(p):
    c = p.c
    for name, spec in c.wards.items():
        key = ward_key(c, name)
        t = p.site(key, 1)
        # 东海楼坐标与东侧公共纵巷相距 6 m。只向东收台脚，楼心、屋盖均不移。
        recess = 2.2 if key == 'C_E4' else 0
        t.part(c.land[key]['name']+'·夯土楼台', (5+recess/2, 5), (9.4-recess, 9.4, 3.6), 'TOWER',
               'plinth', cam='Solid', mat='灰砖·夯土', note='巡垣登楼，留内侧马道接头', role='BASE')
        t.roof(c.land[key]['name'], (.05, .05, 9.95, 9.95), 'TOWER', 8.4, 12.8)
        for a, b in [(1.6, 1.6), (8.4, 1.6), (1.6, 8.4), (8.4, 8.4)]:
            t.column((a+(1.7 if recess and a < 5 else 0), b), 'TOWER', 4.8, .46, c.land[key]['name']+'·望柱', 3.6)
        if name == '梁':
            continue
        x, y, u, v = spec['rect_m']
        # 未另立地标的坊只借同名城楼作换算原点。施工界仍是实际坊界。
        w = p.site(key, 1, 'FANG_'+key[2:], (x, y), (u-x, v-y, 10))
        ward_skeleton(w, name, spec)
        ax = spec['gates'].get('N', ((x+u)/2,))[0]-x
        ay = spec['gates'].get('W', spec['gates'].get('E'))[1]-y
        left = set(spec['gates']) == set('NSE')
        cx = ax/2 if left else (ax+w.l)/2
        w.room(spec['hall'], 'HALL', (cx-10, 6, cx+10, 18), 'S', 3.6, ridge=9, piers=True)
        w.part(name+'坊议价案', (cx, 10), (3.2, .94, .86), 'HALL', note='同名会馆，面向坊内街巷')
        w.part(name+'坊契柜', (cx-7, 8), (2.4, .64, 2.1), 'HALL', 'case')
        # 留出中轴和通巷，区分二门排宅和丁街整院。
        w.hall_x, w.ax, w.ay = cx, ax, ay

    for k, side, route in [('C_NG', 'N', 'CITY_AXIS'), ('C_SG', 'S', 'CITY_GATE'), ('C_WG', 'W', 'MARKET')]:
        s = p.site(k, 1)
        wd, ht = (c.routes[route][i] for i in ('width_m', 'clear_m'))
        g = s.gate((s.l/2, s.w/2), side, wd, ht, 'ARCH', c.land[k]['name'], 1.2, 'swing', iron=True)
        # 门墩深 9 m，开扇沿内壁。门洞实净取路宽，门楼不另占街心。
        across = s.w if side == 'W' else s.l
        a, b = [g.shift(i*(across/2-.4)) for i in (-1, 1)]
        s.band(a, b, 'ARCH', [g], 9, ht+.75, c.land[k]['name']+'门墩', 'outer')
        s.roof(c.land[k]['name'], (0, 0, s.l, s.w), 'ARCH', ht+.75, s.h)
    s = p.site('C_PIER', 1)
    s.part('北埠条石驳岸台身', (s.l/2, s.w/2), (s.l, s.w, 2.22), 'QUAY', 'foundation', -2.70,
           cam='Solid', mat='条石·灰浆', note='顶 −0.480，基底 −2.700，紧承铺面', role='FLOOR')
    s.part('驳岸石台面', (s.l/2, s.w/2), (s.l, s.w, .48), 'QUAY', 'paving', -.48,
           cam='Solid', mat='条石·粗斫', note='平台顶 ±0.000，岸线止于 I12 南接缝内侧', role='FLOOR')
    for x in [3, 16, 29, 36, 56, 63, 76, 89]:
        s.part('北埠系缆石', (x, 1.3), (.8, .8, .95), 'QUAY', 'bollard', mat='青石·铁箍',
               note='埋榫，收缆离开栈桥中带')
    for x in (10, 25, 67, 82):
        s.part('分货垫木台', (x, 12), (8, 3.2, .24), 'QUAY', 'plinth',
               cam='Solid', note='船货分批待转，沿河路面不堆货')
    s.part('船税检契长案', (34, 10), (3.6, .92, .86), 'TAX', note='船税归市署，桌边卸卷')
    s.part('税印匣', (34.9, 10), (.36, .26, .25), 'TAX', 'case', .86, note='坐案，滑盖')
    s.part('北埠汛位对照牌', (5, .42), (.96, .28, 1.62), 'QUAY', 'stone',
           mat='刻纹·青石', note='岸上对照牌，水位以北埠航口 W1 观测为准')
    # 栈桥在 I12 截止，本层管 3 m 顺接板。独立窄段不占 92 × 18 m 岸台外廓。
    mx, my, mz = c.point('I12')
    width, length = c.ports['I12']['width_m'], s.base[1]-my
    connector = p.site('C_PIER', 1, 'PIER_NECK', (mx-width/2, my), (width, length, s.h))
    connector.part('北埠栈桥南顺接板', (width/2, length/2), (width, length, .48),
                   'LINK', 'paving', -.48, cam='Solid', mat='条石·防滑横纹',
                   note='接 I12 南界，顶齐岸台与栈桥，护角不入通道', role='FLOOR')
    for k, m in c.markets.items():
        s = p.site(k, 2)
        gs = []
        for side in SIDES:
            for j, value in enumerate(m['axes_x_m'] if side in 'NS' else m['axes_y_m'], 1):
                pt = ((value-s.base[0], 0 if side == 'N' else s.w) if side in 'NS' else
                      (s.l if side == 'E' else 0, value-s.base[1]))
                gs.append(s.gate(pt, side, m['street_width_m'], 5.2, 'MKT',
                                 c.land[k]['name']+CN[side]+str(j)+'门', .8, 'swing', iron=True, inset=.4))
        s.fence(gs, .8, 5.8, c.land[k]['name']+'市墙', 'MKT')
        for i, dx in enumerate([-56, 0, 56]):
            for j, dy in enumerate([-56, 0, 56]):
                xy = (s.l/2+dx, s.w/2+dy)
                if any(within(s.world(xy), c.rect(shop)) for shop in m['shop_access']):
                    continue
                for f in (-1, 1):
                    s.part('市廛独立货棚', (xy[0], xy[1]+f*9), (36, 10, 6.9), f'STALL{i}{j}{f+1}',
                           'stall', mat='松木·灰瓦', cam='RoofShadow',
                           note='敞棚，檐柱梁下 4800，长边对巷，棚心无墙', role='ROOF')
    p.stations['money'] = c.point('CAI_IN')


def finance(p):
    s = p.site('C_CAI', 2)
    s.axes = ([0, 2, 16, 24, 30, 36, 42, 48, 56, 70, 72], [0, 6, 13, 16, 26, 29, 33, 40, 42])
    x, y = s.local(s.c.xy('CAI_IN'))
    g = s.gate((x, y), 'N', s.c.routes['MONEY']['width_m'], s.c.routes['MONEY']['clear_m'],
               'ENTRY', '玄坛正署北正门', .72, 'swing', iron=True, inset=.36)
    g.recess = .16
    s.fence([g], .72, 5.8, '玄坛外垣', 'YARD')
    s.roof('北正门', (29, 0, 43, 3.8), 'ENTRY', 5.8, 8.6)
    for a in [30.7, 41.3]:
        s.column((a, 2.8), 'ENTRY', 5.8, .48, '门庑丹柱')
    s.part('玄坛正署额匾', (36, .08), (4.5, .16, .68), 'ENTRY', 'sign', 5.06,
           mat='青金·墨漆', cam='RoofShadow', note='外面齐署界，楣面退入 160 mm，门上随门屋切换', role='ROOF')
    s.part('折枝纹照壁', (36, 6), (9, .58, 3.4), 'YARD', 'screen', mat='灰砖·陶饰',
           cam='Solid', note='壁端分东西两路，遮断街心直视公案')
    s.part('粮契交割坪', (21, 7), (8, 10, .12), 'CONTRACT', 'paving', -.12,
           mat='青石·横铺', cam='Solid', note='顶平，包件不上公堂', role='FLOOR')
    s.part('粮契交割案', (19.4, 6.4), (3.6, 1.15, .92), 'CONTRACT', yaw=90, note='面朝东侧卸契')
    for j in range(3):
        s.part('封缄粮契筒', (19.4, 5.5+j*.9), (.32, .32, .68), 'CONTRACT', 'jar', .92,
               mat='竹·朱封', note='置交割案，逐筒分置')
    s.part('黑虎石伏台', (51, 6.4), (4.2, 2.6, .46), 'TIGER', 'tiger',
           mat='乌石·凿面', cam='Solid', note='黑虎休伏位，四角倒圆，不占正门与行价通道')
    s.part('黑虎饮水槽', (51, 8.7), (2.4, .8, .56), 'TIGER', 'basin',
           mat='青石·凿槽', note='人工换水，独立收桶')
    s.main = r = s.room('玄坛正堂', 'HALL', (24, 13, 48, 26), 'N', 5, high=4.4, piers=True,
                         bays=[24.7, 28.8, 33, 39, 43.2, 47.3], ridge=12.8, eave=1.25,
                         motion='swing', tint=CORAL, yoff=-.8)
    s.part('赵公明公案', (36, 22), (4.6, 1.24, .94), 'HALL', yaw=180, note='北向受契，案后留座')
    s.part('玄坛真君坐榻', (36, 23.94), (2.2, 1.02, 1.45), 'HALL', 'bed', yaw=180, note='置公案南侧，面北向堂门')
    s.part('金鞭仪仗架', (28, 22.6), (2.2, .82, 2.48), 'HALL', 'rack',
           mat='紫檀·铜包角', note='立架空槽，人物持物另计')
    s.part('三界行价总牌', (43.4, 22.65), (4.2, .48, 3.18), 'HALL', 'screen', yaw=180,
           mat='墨漆·铜签', note='三列换签，北面可读')
    for a in [26.6, 45.4]:
        s.part('值事矮案', (a, 18.1), (2.8, .84, .78), 'HALL', yaw=90)
    for a in (29.2, 42.8):
        s.part('檐下方灯', (a, 12.3), (.64, .64, .52), 'HALL', 'lamp', 4.6,
               mat='铜·绢', cam='RoofShadow', note='灯底 +4.600，离开门扇', role='ROOF')
    s.officers = []
    for i, (person, title, goods) in enumerate([
            ('萧升', '招宝天尊', '验宝盘'), ('曹宝', '纳珍天尊', '纳珍匣'),
            ('陈九公', '招财使者', '折算筹盘'), ('姚少司', '利市仙官', '市契签匣')]):
        west = i < 2
        x0, y0 = (2 if west else 56), (2 if i % 2 == 0 else 16)
        tag = 'OFF'+str(i+1)
        nm = title+person
        rm = s.room(nm+'司房', tag, (x0, y0, x0+14, y0+11), 'E' if west else 'W', 3.2,
                    ridge=8.4, eave=.75, tint=PALE, label=nm, yoff=-1.9)
        s.officers.append(rm)
        a, b = (x0+3.7 if west else x0+10.3), y0+6.2
        s.part(person+'职司案', (a, b), (3, 1.05, .88), tag, yaw=90 if west else 270, note=title+'独立受理')
        s.part(person+goods, (a, b), (.68, .48, .16), tag, 'case', .88, yaw=90,
               mat='漆木·铜饰', note='置职司案')
        s.part(person+'册柜', (x0+7.2, y0+9.9), (3.6, .8, 2.45), tag, 'case', note='分司收册，靠南壁')
        s.part(person+'坐椅', (a+(-1.56 if west else 1.56), b), (.95, .85, 1.32), tag, 'chair')
    gates = [s.gate((a, 29), 'N', 3.6, 4, 'REAR', '后院'+lab+'夹门', .5, 'slide', iron=True)
             for a, lab in [(20, '西'), (52, '东')]]
    s.band((.72, 29), (71.28, 29), 'REAR', gates, .5, 5.2, '库院隔墙')
    for i, (a, u, name) in enumerate([(3, 22, '香火折银房'), (25, 47, '粮契金库'), (50, 69, '银锭库')]):
        tag = 'VAULT'+str(i+1)
        s.room(name, tag, (a, 33, u, 40), 'N', 3.4, high=4.1, t=.54, tint=MAUVE, iron=True)
        for j in range(3):
            s.part(name+'厚账柜', ((a+u)/2+(j-1)*4.8, 38.64), (3.45, 1.04, 2.68), tag, 'case',
                   mat='榆木·包铁', note='底钉锚地，柜门朝北')
        for xx in [a+1.6, u-1.6]:
            s.part(name+'交割箱', (xx, 35.45), (1.72, .92, 1.02), tag, 'case', yaw=90, note='开盖留空')
    s.cuts = [('A', 'v', 36, 9, 28), ('B', 'h', 19.5, 21.8, 50.2)]
    s.label('北正门', 36, 2.3, (33, .75, 39, 3.5), 5, BRICK)
    s.label('照壁', 36, 7.25, size=4.8, col=BRICK)
    s.label('粮契交割坪', 21.1, 10.45, size=5.2, col=BRONZE)
    s.label('黑虎石伏台', 51, 3.6, size=5, col=BRONZE)
    s.label('后院', 36, 30.9, size=5.5, col=BRICK)
    s.trace('交契', [(36, .2), (36, 4.4), (28.4, 4.4), (28.4, 10.6), (36, 10.6), (36, 20)], SEA, .13)
    s.trace('归库', [(21.5, 8), (21.5, 27.2), (20, 27.2), (20, 31), (36, 31), (36, 35.8)], BRICK, .13)


def market_sites(p):
    c = p.c
    s = p.site('C_BUREAU', 2)
    s.axes = ([0, 5, 9, 13, 19, 23, 27, 32], [0, 5, 10, 15, 20, 26, 32])
    s.main = s.room('市令公堂', 'HALL', (5, 5, 27, 20), width=4.8, high=4.2, piers=True,
                    bays=[5.7, 9, 13, 19, 23, 26.3], covered=False, ridge=13.8, tint=CORAL, motion='swing')
    s.part('市令公案', (16, 9), (4.2, 1.16, .9), 'HALL', note='面南，市楼正对外城南门')
    s.part('市署落锁官印', (17.4, 9), (.28, .24, .26), 'HALL', 'case', .9, mat='青铜·印匣', note='置案')
    s.part('市令座', (16, 7.35), (1.45, .92, 1.38), 'HALL', 'chair')
    for i, nm in enumerate(['船税柜', '市籍柜', '斗斛校量柜', '封签柜']):
        s.part(nm, (7.6 if i < 2 else 24.4, 10+i%2*5.5), (3, .7, 2.2), 'HALL', 'case', yaw=90)
    s.part('开闭市禁令牌', (10.2, 24.8), (3.5, .42, 2.4), 'YARD', 'screen', mat='黑漆·朱字')
    s.part('市鼓楼承板', (16, 12.5), (22.8, 15.8, .6), 'DRUM', 'deck', 4.8,
           mat='栎木·叠梁', cam='FloorMask', layer='02', note='板顶 +5.400，东侧在楼外登阶', role='FLOOR')
    s.part('鼓楼登临平台', (29.06, 8.5), (3.32, 3, .6), 'DRUM', 'deck', 4.8,
           cam='FloorMask', layer='02', note='顶 +5.400，接楼板东缘', role='FLOOR')
    # 梯下砌成逐级实座。柱、平台与栏杆单列，二层东侧仅在平台留 3 m 开口。
    for j in range(1, 30):
        s.part('梯基'+str(j+1), (29.12, 18.85-.30*j), (3.2, .30, .18*j), 'STAIR', 'riser',
               cam='Solid', mat='条石·灰砖', note='实砌承踏步，梯下封实', role='STAIR')
    for pos in [(27.86, 7.43), (30.14, 7.43), (27.86, 9.57), (30.14, 9.57)]:
        s.column(pos, 'STAIR', 4.8, .38, '登临台柱')
    for i in range(30):
        s.part('东梯踏步'+str(i+1), (29.12, 18.85-.30*i), (3.2, .30, .18), 'STAIR',
               'stair', i*.18, cam='Solid', mat='榉木·防滑', note='由南向北上，禁透视', role='STAIR')
    for idx, a in enumerate((27.46, 30.78)):
        s.part(('西' if not idx else '东')+'梯栏', (a, 14.5), (9, .10, 6.32), 'STAIR', 'rail',
               .18, 90, '杏木·丹漆', 'Solid', '斜栏含立柱，扶手沿踏鼻向北升，顶高出踏面 1100', role='STAIR')
    for name, x, y, lng, yaw in [('北栏', 16, 4.65, 22.8, 0), ('南栏', 16, 20.35, 22.8, 0),
                                ('西栏', 4.65, 12.5, 15.6, 90), ('东北栏', 27.35, 5.85, 2.3, 90),
                                ('东南栏', 27.35, 15.15, 10.3, 90), ('平台北栏', 29.06, 7.05, 3.32, 0),
                                ('平台东栏', 30.67, 8.55, 2.9, 90)]:
        s.part('鼓台'+name, (x, y), (lng, .10, 1.10), 'DRUM', 'rail', 5.4, yaw,
               '丹漆·榆木', 'Cutout', '扶手与望柱连作一段，隐去时仍留碰撞', '02', 'WALL')
    for x in [5.7, 10.6, 21.4, 26.3]:
        for y in (5.75, 19.25):
            s.column((x, y), 'DRUM', 4.8, .42, '鼓楼檐柱', 5.4, '02')
    s.roof('开闭市鼓楼', (4, 4, 28, 21), 'DRUM', 10.2, 13.8, '02')
    s.part('开闭市鼓架', (16, 16), (3.2, 1.55, .9), 'DRUM', 'rack', 5.4, layer='02',
           note='榫孔限鼓身，南面朝天市南门')
    s.part('卯申开闭市鼓', (16, 16), (2.26, 1.45, 2.26), 'DRUM', 'drum', 6.3,
           mat='朱漆·蒙革', layer='02', note='置架，鼓面朝南，卯开申闭')
    s.part('槌架', (19.5, 15), (.74, .52, 1.4), 'DRUM', 'rack', 5.4, layer='02')
    s.label('外梯上', 28.8, 21.4, size=4.5, col=BRICK)
    s.label('市署前坪', 16, 27)
    s.cuts = [('C', 'v', 16, 2, 23)]
    s.trace('登堂', [(16, 31), (16, 15.8)])
    for k, tool, cap in [('C_DOU', '斗', 1.1), ('C_HU', '斛', 1.55)]:
        s = p.site(k, 2)
        s.axes = ([0, 6, 12, 20, 26, 32], [0, 6, 12, 20, 26, 32])
        s.zones.append(((1, 1, 31, 31), TAN))
        s.part(tool+'校量场·平准台', (16, 12), (8, 4, .46), 'CAL', 'plinth',
               mat='白石·磨平', cam='Solid', note='台面 +0.460，台缘留出刮平操作面')
        s.part('标准天'+tool, (16, 12), (cap, cap, cap*.6), 'CAL', 'jar', .46,
               mat='青铜·刻线', note='存于校量台，制作外廓不推算古容积')
        s.part('天'+tool+'刮平尺', (18.5, 12), (2, .16, .08), 'CAL', 'rack', .46, note='平放台上')
        for x in (6, 26):
            s.part('待校'+tool+'样器案', (x, 17), (4.5, 1.35, .86), 'CHECK', yaw=90)
            for y in (15.8, 17, 18.2):
                s.part('行商送校'+tool, (x, y), (.86, .86, .6), 'CHECK', 'jar', .86, mat='桐木·竹箍', note='台案上待校')
        s.part('校量小吏记数案', (16, 24), (3.2, .9, .86), 'RECORD')
        s.part('校量榜', (16, 4), (5, .46, 3.25), 'CAL', 'screen')
        s.label('标准天'+tool, 16, 8, size=5.2, col=BRONZE)
        s.label(tool+'校量坪', 16, 18.2, size=6.4)
        s.label('记数', 16, 26.7, size=4.6)
        # 4 m 场坪内不造净高不足的屋。亭落在场东与市街之间，由南市接管。
        a = p.sites['C_SOUTH']
        tx, ty = a.local(s.world((36.5, 16)))
        tag = 'SCALE'+k[2:]
        a.roof(tool+'场官秤亭', (tx-3.3, ty-6, tx+3.3, ty+6), tag, 4.8, 7.45)
        for i, j in itertools.product((-2.65, 2.65), (-5, 0, 5)):
            a.column((tx+i, ty+j), tag, name=tool+'场秤亭柱')
        a.part(tool+'场官秤架', (tx, ty-2.2), (3.8, .72, 2.76), tag, 'rack',
               mat='栎木·铜', note='官秤横梁支座，避开东侧市街')
        a.part(tool+'场官秤盘', (tx+1.14, ty-2.2), (1.14, 1.14, .18), tag, 'jar', .72,
               mat='铸铜', note='吊盘悬于秤架内，随架内活动')
        a.part(tool+'场砝码箱', (tx, ty+3.45), (2, .82, .82), tag, 'case', mat='硬木·包铁')
        s.pavilion = tag
    for k in ['C_LIE', 'C_CAR', 'C_SILK', 'C_BUTCHER']:
        s = p.site(k, 2)
        u, v, mid = s.l, s.w, s.l/2
        s.axes = ([0, 3, 10, mid, u-10, u-3, u], [0, 3, 11, 17, 25, v])
        if k == 'C_LIE':
            s.main = s.room('金玉珠宝铺', 'SHOP', (3, 3, 33, 20), 'S', 4, piers=True,
                            bays=[3.7, 9, 15.4, 20.6, 27, 32.3], eave=1.1, ridge=9.2)
            for j, x in enumerate([7, 14, 22, 29]):
                s.part('珠宝锁柜', (x, 6), (5, .88, 2.2), 'SHOP', 'case', mat='髹漆·铜锁')
                s.part('验玉台', (x, 14.8), (4.25, 1.16, .96), 'SHOP', 'plinth', mat='青石·绢衬')
                s.part('玉盘', (x, 14.8), (1.1, .6, .14), 'SHOP', 'case', .96, note='铺内验玉台上')
            s.label('列肆外坪', mid, 27)
        elif k == 'C_CAR':
            s.main = s.room('百货转运库', 'STORE', (3, 3, 35, 12), 'S', 5.6, high=4.2, ridge=8.8)
            for a in (7, 13, 25, 31):
                s.part('百货包件架', (a, 5), (4.5, 1.4, 2.4), 'STORE', 'rack')
            for x in (6, 32):
                s.part('卸货木栈', (x, 21), (10, 4.8, .62), 'UNLOAD', 'plinth', yaw=90,
                       cam='Solid', note='从南口顺进，垫台边解绳，不占直进车道')
                for y in (18, 21, 24):
                    s.part('百货箧', (x, y), (2.12, 1.48, 1.24), 'UNLOAD', 'case', .62, note='置卸货木栈')
            s.label('车肆卸货坪', 15, 21, size=5.5)
            s.trace('进车', [(19, 31), (19, 14)])
        elif k == 'C_SILK':
            s.main = s.room('帛度量布厅', 'SHOP', (3, 3, 35, 26), 'S', 4.6, piers=True,
                            bays=[3.7, 9, 16, 22, 29, 34.3], tint=PALE, ridge=9.5)
            for i in range(4):
                s.part('帛匹架', (7+i*8, 6), (6, 1.16, 2.42), 'SHOP', 'rack')
            for y in (11, 20):
                s.part('量布长台', (19, y), (15, 1.64, .88), 'SHOP', note='长边展匹，右端收卷')
                s.part('铜刻度尺', (19, y+.55), (12, .12, .045), 'SHOP', 'rack', .88,
                       mat='黄铜·刻度', note='嵌于长台南缘')
            s.label('市街接布', 19, 29, size=4.6)
        else:
            s.main = s.room('前铺售肉', 'FRONT', (4, 19, 30, 29), 'S', 4, tint=TAN, ridge=8.4)
            s.room('后宰院作坊', 'BACK', (4, 3, 27, 12), 'S', 3.6, tint=CORAL, ridge=8.4)
            d = s.gate((32, 15), 'N', 3.2, 3.6, 'DIV', '分院交接门', .5, iron=True)
            s.band((1, 15), (37, 15), 'DIV', [d], .5, 5, '前后院隔墙')
            for x in [1, 37]:
                s.wall((x, 1), (x, 30), 'DIV', '屠肆侧墙', .5, 5)
            s.wall((1, 1), (37, 1), 'DIV', '后院北墙', .5, 5)
            for x in [9, 22]:
                s.part('后宰厚案', (x, 7), (3.8, 1.45, .94), 'BACK', mat='榉木·端面')
                s.part('前铺售案', (x, 23), (4.2, 1.2, .9), 'FRONT', mat='磨石·榆木')
            s.part('清洗槽', (30, 5), (2.5, 1.28, .82), 'REAR', 'basin', mat='灰石·明槽')
            s.part('密闭收污瓮', (34, 5), (1.6, 1.6, 1.8), 'REAR', 'jar', mat='釉陶·扣盖', note='封收外运，无河道接口')
            s.label('后院', 32, 9.5, size=5)
            s.label('交接', 32, 17, size=4.5)
            s.trace('周转', [(17, 13.5), (32, 13.5), (32, 17.5), (34, 17.5), (34, 30)], BRICK)
            s.cuts = [('D', 'v', 17, 1, 30)]
    for k, m in c.markets.items():
        a = p.sites[k]
        for shop in m['shop_access']:
            s = p.sites[shop]
            # 由最近一条井街垂直入场，位置与开市路网验证共用。
            # 侧墙封闭的屠肆从南边市街直达前铺，其余取最近的沿街坪。
            x, y = c.xy(shop)
            h = min([(abs(x-i), (i, y)) for i in m['axes_x_m']] +
                    [(abs(y-i), (x, i)) for i in m['axes_y_m']], key=lambda z: z[0])[1]
            if shop == 'C_BUTCHER':
                h = (x, min(m['axes_y_m']))
            b = c.rect(shop)
            e = tuple(max(b[j], min(b[j+2], h[j])) for j in (0, 1))
            p.shops[shop] = (h, e)


def tree(s, x, y, name='庭树', dia=2.4, tag='GARDEN'):
    s.part(name, (x, y), (dia, dia, 6.5), tag, 'tree', mat='活木·冠幅', note='冠幅取 L，树穴直径 900 mm，冠可局部透视')


def liang(p):
    c = p.c
    spec = c.wards['梁']
    x, y, u, v = spec['rect_m']
    s = p.site('C_LIANG', 3, base=(x, y), limits=(u-x, v-y, 10))
    s.hall_box = tuple(a-b for a, b in zip(c.rect(s.k), (x, y, x, y)))
    need(s.hall_box == (48.5, 4.5, 75.5, 31.5) and (s.l, s.w) == (80, 80), 'HALL_FIT', s.hall_box)
    ward_skeleton(s, '梁', spec)
    s.axes = ([0, 2, 11, 24, 34.7, 40, 45.3, 48.5, 58.5, 65.5, 75.5, 80],
              [0, 4.5, 15, 18.5, 31.5, 34.7, 40, 45.3, 58.4, 62, 72, 78, 80])
    # 西北六宅、西南五宅。横巷和曲巷真实留空，后排宅门不直接跨坊墙。
    houses = [(2, 2, 15, 15, 'S', 8.6), (15, 2, 25, 15, 'S', 20.4), (25, 2, 34.7, 15, 'S', 30),
              (2, 18.5, 11.6, 34.7, 'S', 6.8), (11.6, 18.5, 20.8, 34.7, 'S', 16.2),
              (24, 18.5, 34.7, 34.7, 'S', 29.3),
              (2, 45.3, 16.2, 58.4, 'S', 9.15), (16.2, 45.3, 34.7, 58.4, 'S', 25.4),
              (2, 62, 11, 78, 'E', 75.2), (14.4, 62, 24.5, 78, 'W', 75.2),
              (24.5, 62, 34.7, 78, 'E', 75.2)]
    s.homes = []
    for i, (a, b, e, f, side, offset) in enumerate(houses, 1):
        box = a, b, e, f
        tag, nm = f'HOME{i:02}', '宅'+str(i).zfill(2)
        mx = (a+e)/2
        pos = (offset, f) if side == 'S' else (e if side == 'E' else a, offset)
        d = s.gate(pos, side, 2.4, 3.25, tag, nm+'院门', .28, 'swing')
        s.enclosure(box, tag, [d], .28, 3.5, nm+'院墙', omit='W' if i in (2, 3, 5, 8, 11) else '')
        s.zones.append((box, GREEN))
        s.homes.append(d)
        s.room(nm+'北屋', tag, (a+1, b+1, e-1, b+4.95), width=2.2, high=3.1, t=.26,
               eave=.38, tint='#f5f5e6', ridge=6.8, label='')
        s.part(nm+'木榻', (a+2.22, b+3.04), (2.16, 1.16, .52), tag, 'bed', yaw=90, note='宅内北屋，床背靠西')
        s.part(nm+'条案', (e-2.56, b+2.01), (2.1, .7, .75), tag)
        for j in ([0, 1] if i in (1, 6, 7, 8, 11) else [0]):
            xx = e-2.0 if j == 1 else a+2.0
            s.part(nm+('西' if not j else '东')+'厢架', (xx, b+7.9), (3.6, 1.72, 4.85),
                   tag+'W'+str(j), 'stall', yaw=90, mat='木架·瓦棚', cam='RoofShadow',
                   note='靠墙敞廊，梁下 4600，支承留在两端', role='ROOF')
        if i != 6:
            tree(s, mx+(.5 if i % 2 else -.3), b+8.25, nm+'庭树', 1.86, tag)
        else:
            s.part('西北宅院水井', (28.1, 29.8), (1.92, 1.92, .92), tag, 'well',
                   mat='青石·圆井栏', cam='Solid', note='井栏内径 1280，井口与雨沟分离')
            s.part('汲水桶', (26.5, 30.6), (.56, .56, .65), tag, 'jar', mat='榆木·铁箍')
        s.label(nm, mx, f-3.15, (a+.4, b+5.6, e-.4, f-.4), 4.65, SEA)
    s.label('横巷', 17.4, 16.75, size=5)
    s.label('支巷', 22.4, 24.1, size=4.5)
    s.label('曲巷', 19.1, 60.2, size=5)
    s.label('井', 30.0, 29.5, size=4.7, col=BLUE)
    # 东北会馆。用地按 C_LIANG 27 × 27 定位，墙前留出跨沟的门外坪。
    gate = s.gate((57, 31.5), 'S', 3.6, 3.7, 'LIANG', '梁会馆正门', .4, 'swing')
    s.enclosure(s.hall_box, 'LIANG', [gate], .4, 4.3, '会馆院墙')
    s.zones.append((s.hall_box, CORAL))
    e = s.gate((65.5, 27.8), 'W', 3.0, 3.4, 'LIANG', '侧院门', .34)
    s.band((65.5, 4.7), (65.5, 31.3), 'LIANG', [e], .34, 4.1, '侧院隔墙')
    s.main = s.room('议价厅', 'BARGAIN', (51.6, 17.4, 62.4, 22.6), width=3.4,
                    piers=True, ridge=8.8, eave=.55, tint=TAN, yoff=.7, high=3.9)
    s.room('账房', 'ACCOUNTS', (50, 5.7, 64, 10.4), width=3.2, ridge=7.6, eave=.55, yoff=.65)
    s.part('梁掌柜议价长案', (57, 18.82), (3.6, .95, .88), 'BARGAIN', note='面南议价，东山墙外通后院')
    s.part('二十二坊客商引荐帖匣', (57.9, 18.82), (.62, .44, .18), 'BARGAIN', 'case', .88, note='置厅案')
    for a in [53.5, 60.5]:
        s.part('议价坐榻', (a, 20), (2.4, .88, .46), 'BARGAIN', 'bed', yaw=90)
    s.part('账房书案', (57, 6.86), (3.6, .9, .86), 'ACCOUNTS')
    s.part('梁会馆商契总簿', (57, 6.86), (.56, .38, .12), 'ACCOUNTS', 'case', .86,
           mat='竹纸·线装', note='置账案')
    for a in (51.4, 62.6):
        s.part('账房契柜', (a, 8.1), (2.8, .78, 2.32), 'ACCOUNTS', 'case', yaw=90)
    for i, b in enumerate([5.7, 14.4], 1):
        tag = 'GUEST'+str(i)
        end = 74.2 if i == 1 else 72.15
        s.room('东客舍'+str(i), tag, (66.8, b, end, b+4.8), width=2.4,
               t=.28, ridge=7.2, eave=.48, tint=PALE, yoff=.5)
        s.part('客舍床榻', (67.9, b+2.3), (2.2, 1.16, .54), tag, 'bed', yaw=90)
        s.part('客舍行箧', (end-1, b+1.42), (1.4, .8, .86), tag, 'case', yaw=90)
        s.part('客舍灯台', (end-1, b+3.62), (.44, .44, 1.2), tag, 'lamp', mat='陶座·铜灯')
    for xx, yy in [(68.3, 22.1), (72.8, 23.2), (72.6, 28.9), (68.25, 29.3), (70.6, 21.55)]:
        tree(s, xx, yy, '会馆侧院庭树', 1.95)
    for xx in [50.05, 63.95]:
        for yy in [13.9, 26.9]:
            if xx > 60 and yy > 20:
                s.part('会馆东廊凳', (61.6, 30.25), (3.25, .8, .5), 'LIANG', 'bed', note='沿南墙横置，侧院门前留空')
            else:
                s.part('会馆廊凳', (xx, yy), (3.25, .8, .5), 'LIANG', 'bed', yaw=90)
    s.label('梁会馆 · 前院', 54.05, 26.3, (50.7, 24.5, 56.7, 28.5), size=5.8, col=BRICK)
    s.label('后院', 57, 13.95)
    s.label('侧院', 70.5, 26, size=5)
    s.trace('议价去账房', [(57, 35.8), (57, 24), (64, 24), (64, 16.4), (57, 16.4), (57, 11.2)])
    s.cuts = [('A', 'v', 57, 4.5, 31.5), ('B', 'h', 20, 49, 65)]
    # 东南邸店与货院相隔 3.4 m 側巷。卸货门扇在院内平移。
    for a, e, tag, name, side in [(45.3, 59.2, 'INN', '邸店', 'E'), (62.6, 78, 'CARGO', '货院', 'W')]:
        off = (a+e)/2
        south = s.gate((off, 78), 'S', 3.2, 3.6, tag, name+'南门', .35, 'swing')
        across = s.gate((e if side == 'E' else a, 70), side, 3.6, 3.6, tag, name+'装卸口', .35)
        s.enclosure((a, 45.3, e, 78), tag, [south, across], .35, 4.2, name+'外墙')
        s.zones.append(((a, 45.3, e, 78), TAN if tag == 'INN' else '#f5ecd9'))
        for xx in [a+1.6, e-1.6]:
            s.part(name+'侧栈', (xx, 64.8), (4.4, 1.58, .58), tag, 'plinth', yaw=90, cam='Solid')
            s.part(name+'寄存箱', (xx, 64.8), (2, 1.02, .86), tag, 'case', .58, yaw=90, note='搁置于侧栈')
        if tag == 'INN':
            s.room('邸店后院客舍', 'INNROOM', (46.5, 46.5, 58, 51.2), width=2.8,
                   ridge=7.6, tint=PALE, eave=.5, label='客舍')
            for a0 in (48, 56.5):
                s.part('邸店客床', (a0, 48.8), (2.25, 1.2, .52), 'INNROOM', 'bed', yaw=90)
            s.room('邸店柜房', 'COUNTER', (46.5, 56, 55.1, 60.8), width=2.6, ridge=7.2,
                   eave=.45, label='柜房', yoff=.45)
            s.part('邸店柜台', (50.8, 57.05), (5.2, .82, 1.06), 'COUNTER')
            s.label('邸店前院', off, 67.8, size=5.5)
            s.label('后院', off, 53.6, size=4.5)
        else:
            for j, y0 in enumerate([46.15, 51.4, 56.65]):
                tag0 = 'STORE'+str(j+1)
                s.room('货院北库'+str(j+1), tag0, (63.95, y0, 73.4, y0+3.4),
                       'S', 3.2, ridge=7.8, eave=.4, iron=True, label='北库'+str(j+1), yoff=.26)
                s.part('北库货架', (68.7, y0+.69), (7.2, .86, 2.65), tag0, 'rack')
                for xx in [65.1, 72.2]:
                    s.part('北库封箱', (xx, y0+2.17), (1.35, 1.05, 1.3), tag0, 'case', yaw=90)
            s.label('货院', off, 67.6, size=5.5)
            s.label('装卸口', 66.25, 72, size=4.5, col=BRICK)
    s.trace('隔巷卸货', [(52, 70), (70, 70), (70, 61), (75.6, 61), (75.6, 50.475), (68.7, 50.475)], BRICK)
    s.label('侧巷', 60.9, 61, size=4.6)
    # 纵横沟的交叉点按同一高程式定底，十字口为盖沟，末端用沉砂井截收。
    s.channels, s.bridges = [], []
    for axis in (0, 1):
        for lane in (36.6, 43.4):
            point = lambda q: (q, lane) if not axis else (lane, q)
            for a, b, closed in [(.8, 36, False), (36, 44, True), (44, 78.3, False)]:
                r, q = point(a), point(b)
                za, zb = drain_z(r), drain_z(q)
                piece = s.part(('暗' if closed else '明')+'沟·'+('纵' if axis else '横'),
                               point((a+b)/2), (b-a, .6, -zb), 'DRAIN', 'drain', zb, 90*axis,
                               '青石·砌槽', 'Solid', f'沟底 {mm(za)} 至 {mm(zb)} mm，顺正轴降 3‰，清口 600', role='DRAIN')
                s.channels.append((piece, r, q, za, zb))
            s.part('沟尾沉砂井', point(78.85), (1.1, 1.1, 1.12), 'DRAIN', 'sump', -1.12,
                   mat='青石·铸铁箅', cam='Solid', note='顶齐路面，满井清掏，不接井水或天河', role='DRAIN')
    seats = [(q, 36.6, 0) for q in (6.8, 16.2, 29.3, 57)]
    seats += [(36.6, q, 90) for q in (16.75, 60.2, 75.2)]
    seats += [(34.6, 43.4, 0), (45.4, 43.4, 0), (60.9, 43.4, 0)]
    for i, (a, b, yaw) in enumerate(seats, 1):
        s.bridges.append(s.part(f'跨沟木板桥{i:02}', (a, b), (2.8, 1.2, .12), 'PLANK', 'plank',
                                -.12, yaw, '栗木·防滑横纹', 'Solid', '净跨 600，两端各搭 300，顶齐街，禁抠洞', role='FLOOR'))
    s.label('坊内横街', 25, 40, size=6.2, col=BRONZE)
    s.label('纵街', 40, 19.5, size=6.2, col=BRONZE)
    for a, b, label in [(40, 5, '北门'), (40, 74.7, '南门'), (5, 40, '西门'), (74.7, 40, '东门')]:
        s.label(label, a, b, size=5.7, col=BRICK)


def drain_z(xy):
    return -(280+round(3*sum(xy)))/1000


def x_at(a, b, y):
    return a[0]+(y-a[1])*(b[0]-a[0])/(b[1]-a[1])


def y_at(a, b, x):
    return a[1]+(x-a[0])*(b[1]-a[1])/(b[0]-a[0])


def prison(p):
    s = p.site('C_PRISON', 4)
    # 北口东返一段直墙后接斜墙。九个控制位分布在围垣上，墙角不一律点星。
    s.stars = [(.8, 54), (20, 25), (58, 11), (128, .85), (129, 44.5),
               (116, 82), (84, 92.2), (58, 89.5), (27, 84.5)]
    s.outline = s.stars[:3]+[(72, 11)]+s.stars[3:]
    s.axes = ([0, 17, 36, 43, 52, 65, 78, 85, 96, 108.5, 116, 130],
              [0, 11, 25, 37.5, 46.5, 52, 60.5, 64.5, 72, 78.3, 84, 93])
    entry = s.gate((65, 11), 'N', 6.4, 5.3, 'PRIM', '北牢户', 1.1, 'swing', iron=True)
    for i, (a, b) in enumerate(ring(s.outline)):
        if i == 2:
            s.band(a, b, 'PERIM', [entry], 1.1, 8, '狱垣北墙', 'outer')
        else:
            s.wall(a, b, 'PERIM', '贯索锁灵狱垣', 1.1, 8, kind='outer')
    s.roof('北牢户门楼', (59, 8.8, 71, 14.9), 'PRIM', 8, 11.5)
    for i, a in enumerate(s.stars, 1):
        s.part(f'贯索第{i}垣符', a, (1.3, 1.3, .86), 'LOCK', 'seal', 8,
               mat='嵌铜·玄石', cam='Open', note='垣顶沿周界定位，非出入口')
    p.stations['prison'] = (*s.world(entry.p), s.z0)
    s.room('狱吏房', 'OFFICE', (34, 22.8, 56, 31.2), ridge=9, piers=True, tint=PALE)
    s.room('席具库', 'MATS', (21.8, 26.8, 31.4, 33.5), 'E', 2.8, ridge=7.1)
    s.room('收押房', 'INTAKE', (75, 20.5, 98, 29.5), ridge=9, piers=True, tint=PALE)
    s.room('药房', 'PHARM', (101, 25.4, 113, 33), 'W', 2.8, ridge=8.2)
    for nm, a, b, tag in [('典狱官公案', 45, 25, 'OFFICE'), ('收押登记案', 86.5, 23, 'INTAKE')]:
        s.part(nm, (a, b), (4.4, 1.06, .9), tag)
        s.part(nm+'座椅', (a, b-1.25), (.88, .8, 1.2), tag, 'chair')
        for da in (-8, 8):
            s.part(nm+'案柜', (a+da, b+2.1), (3, .76, 2.2), tag, 'case', yaw=90)
    for i, nm in enumerate(['男监点名簿', '女监点名簿']):
        s.part(nm, (44+i*2, 25), (.54, .38, .12), 'OFFICE', 'case', .9, mat='纸·皮封', note='置案')
    s.part('收押房锁灵链架', (93, 24.5), (3.5, .7, 2.15), 'INTAKE', 'rack', mat='锻铁·栎木', yaw=90)
    for i in range(3):
        s.part('席具架', (23.2+i*3.12, 28.1), (2.02, .8, 2.12), 'MATS', 'rack')
        s.part('药屉柜', (111.6, 26.6+i*2.4), (1.85, .78, 2.15), 'PHARM', 'case', yaw=90)
    s.part('药房医案', (107.1, 31.6), (3.2, .92, .88), 'PHARM')
    s.part('外院水井', (115.3, 19.8), (2.4, 2.4, 1.02), 'WELL', 'well',
           mat='青石·八角栏', cam='Solid', note='药房东北，井口不作通道')
    s.part('汲水桶', (113.3, 20.3), (.64, .64, .72), 'WELL', 'jar', mat='箍木·麻绳')
    a, b, _, _, e, f, j, k, l = s.stars
    # 西、东两门从外院各自进入。两道后院门错位，纵墙连续无孔。
    gs = [s.gate((x, 37.5), 'N', 4.4, 4.2, 'DIV', side+'院门', .7, 'swing', iron=True)
          for x, side in [(43, '西'), (85, '东')]]
    s.band((x_at(a, b, 37.5), 37.5), (x_at(s.stars[3], e, 37.5), 37.5),
           'DIV', gs, .7, 6, '外院南隔墙')
    s.wall((65, 37.5), (65, y_at(j, k, 65)), 'DIV', '中隔纵墙', .8, 6.8, kind='outer')
    mg = s.gate((43, 64.5), 'N', 3.8, 4.2, 'MALE', '男监后院门', .64, 'swing', iron=True)
    fg = s.gate((91, 60.5), 'N', 3.8, 4.2, 'FEMALE', '女监后院门', .64, 'swing', iron=True)
    s.band((x_at(a, l, 64.5), 64.5), (65, 64.5), 'MALE', [mg], .64, 5.4, '男监前后隔墙')
    s.band((65, 60.5), (x_at(e, f, 60.5), 60.5), 'FEMALE', [fg], .64, 5.4, '女监前后隔墙')
    s.divisions = gs+[mg, fg]
    s.label('北牢户', 65, 6.9, size=6.5, col=BRICK)
    s.label('水井', 118.6, 19.8, size=5.2, col=BLUE)
    s.label('外院', 65, 22, size=8.4, col=INK)
    for xx, yy, txt in [(43, 35.6, '西院门'), (85, 35.6, '东院门'), (43, 62.6, '男监后院门'),
                        (91, 58.7, '女监后院门')]:
        s.label(txt, xx+1.9, yy, size=5.5, col=BRICK)
    for xx, yy, txt in [(43, 49, '男监前院'), (87, 48, '女监前院'), (45, 72, '西后院'), (88, 73, '东后院')]:
        s.label(txt, xx, yy, size=7.2, col=INK)
    for a, b, e, f, name, side, tag in [
        (10.5, 46, 15.2, 51.8, '男浴房', 'S', 'MB'), (10.5, 55, 15.2, 60, '男前圊厕', 'N', 'MF'),
        (54, 67.5, 61, 72.5, '男后圊厕', 'W', 'MR'), (111, 42, 118, 48, '女浴房', 'W', 'FB'),
        (111, 51, 118, 56.5, '女前圊厕', 'W', 'FF'), (70, 83, 78, 87.5, '女后圊厕', 'N', 'FR')]:
        bath = '浴' in name
        s.room(name, tag, (a, b, e, f), side, 1.8, high=3.1, t=.3, eave=.36, ridge=6.8,
               tint=WATER if bath else TAN, label='浴房' if bath else '圊厕')
        s.part(name+('浴槽' if bath else '便槽'), (e-1.15, (b+f)/2), (2.1, 1.06, .62), tag, 'basin', yaw=90,
               mat='釉陶·石座', note='独立收桶，封收清运，禁穿狱垣')

    def cell(sex, yard, typ, b, side):
        n = 1+sum(a[0] == sex for a in p.cells)
        tag = ('M' if sex == '男' else 'F')+str(n).zfill(2)
        x, y, u, v = b
        a, q = center(b)
        kind, tint, door = {'大': ('大通牢', CORAL, 2.2), '普': ('普通牢', GREEN, 1.6),
                            '病': ('病囚室', WATER, 2), '单': ('单人牢', MAUVE, 1.45)}[typ]
        nm = f'{tag} {sex}监{yard}院{kind}'
        label = tag+(' '+kind if typ in '大病' else '')
        room = s.room(nm, tag, b, side, door, high=3.2, t=.32, eave=.16, ridge=7.1,
                      tint=tint, motion='bar', iron=True, label=label)
        p.cells.append((sex, yard, typ, room))
        # 牢门沿墙错位收扇，栏叶独列。各榻分别落位，大通牢长边分双列。
        if typ == '大':
            if side == 'E':
                beds = [(x+2+i*(u-x-4)/5, z, 90) for i in range(6) for z in (y+1.72, v-1.72)]
            else:
                beds = [(z, y+1.7+i*(v-y-3.4)/5, 0) for i in range(6) for z in (x+1.85, u-1.85)]
        elif typ == '病':
            beds = [(a+off, y+1.7, 90) for off in (-3, 0, 3)]
        elif typ == '普':
            beds = [(x+1.8 if side == 'E' else u-1.8, q+offset, 0) for offset in (-.92, .92)]
        else:
            beds = [(a, v-1.75, 90)] if side == 'N' else [(u-1.75, q, 0)]
        for j, (xx, yy, yaw) in enumerate(beds, 1):
            s.part(nm+f'石榻{j:02}', (xx, yy), (2.18, 1.1, .48), tag, 'bed', yaw=yaw,
                   cam='Solid', mat='整石·磨面', note='独立卧榻，图示床数不设定在押人数')
        if side == 'N':
            hook = (x+.45, v-.36)
        else:
            hook = (x+.38 if side == 'E' else u-.38, y+.4)
        s.part(nm+'锁灵链环', hook, (.33, .23, .36), tag, 'ring', .82, mat='乌铁·锚固',
               note='墙脚锚入，链环中心离地 1000，保留实墙')
        if typ == '病':
            s.part(nm+'医案', (a, v-1.06), (2.64, .86, .88), tag, note='看诊处，入口避开案角')
            s.part(nm+'药盘', (a, v-1.06), (.66, .42, .12), tag, 'case', .88, mat='漆木', note='医案台面')
        return room

    for y in [40, 52]:
        cell('男', '前', '大', (17, y, 36, y+10), 'E')
    for i in range(3):
        cell('男', '前', '普', (52, 47.2+i*5.1, 61.5, 51.98+i*5.1), 'W')
    cell('男', '前', '病', (50, 39.5, 61.5, 46.5), 'W')
    for i in range(2):
        cell('男', '后', '普', (26.5, 66.2+i*5.4, 36, 71.28+i*5.4), 'E')
    for i in range(7):
        cell('男', '后', '单', (33+4.2*i, 78.3, 36.88+4.2*i, 84), 'N')
    cell('女', '前', '大', (96, 39.5, 108.5, 57.8), 'W')
    for i in range(2):
        cell('女', '前', '普', (68, 47.2+i*5.65, 77.5, 52.53+i*5.65), 'E')
    cell('女', '前', '病', (68, 39.5, 79, 46.5), 'E')
    for i in range(4):
        cell('女', '后', '普', (68, 62.5+4.6*i, 78, 66.78+4.6*i), 'E')
    for i in range(5):
        cell('女', '后', '单', (99, 62.5+4*i, 106, 66.18+4*i), 'W')
    s.cuts = [('A', 'v', 65, 7, 18), ('B', 'h', 45, 16, 37), ('C', 'v', 43.34, 77, 85)]
    s.trace('男监收押', [(65, 8), (65, 33.5), (43, 33.5), (43, 43.8), (40, 43.8),
                           (40, 60), (43, 60), (43, 69)], BRICK)
    s.trace('女监收押', [(65, 33.5), (85, 33.5), (85, 42.8), (82.8, 42.8),
                           (82.8, 56.5), (91, 56.5), (91, 67.5)], SEA)


def court(p):
    s = p.site('C_COURT', 4)
    s.outline = [(.5, 26), (28, 26), (28, 18), (75, 18), (107, .6), (153.5, .6),
                 (153.5, 51), (107, 51), (86, 56), (86, 81.5), (28, 81.5), (28, 66), (.5, 66)]
    s.axes = ([0, 14, 28, 41, 49, 57, 65, 73, 86, 107, 122.5, 128, 141, 154],
              [0, 11, 18, 26, 33, 43.5, 50, 56, 63, 72, 82])
    west = s.gate((.5, 50), 'W', 6.4, 5.2, 'WEST', '天纪西门', .95, 'swing', iron=True)
    south = s.gate((57, 81.5), 'S', 5.6, 4.6, 'FRONT', '天纪南署门', .95, 'swing')
    p.stations['trial'] = (*s.world(west.p), s.z0)
    p.stations['suit'] = (*s.world(south.p), s.z0)
    for i, (a, b) in enumerate(ring(s.outline)):
        d = {9: south, 12: west}.get(i)
        if d:
            s.band(a, b, d.tag, [d], .95, 6.1, '官署门墙', 'outer')
        else:
            s.wall(a, b, 'YARD', '天纪署墙', .95, 6.1, kind='outer')
    s.roof('南署门', (49.5, 76.8, 64.5, 81.9), 'FRONT', 6.1, 9.6)
    s.roof('西提审门', (.05, 43, 5, 57), 'WEST', 6.1, 9.2)
    dw = s.gate((28, 43.5), 'W', 4, 4.2, 'WEST', '西院便门', .56, 'swing')
    s.band((28, 26), (28, 66), 'WEST', [dw], .56, 5.6, '西院隔墙')
    mid = s.gate((57, 56), 'S', 4.6, 4.2, 'INNER', '前院内门', .56, 'swing')
    s.band((28, 56), (86, 56), 'INNER', [mid], .56, 5.6, '正院南墙')
    s.room('西舍候讯房', 'WAIT', (4.5, 30.5, 23.5, 38.5), width=3.6, eave=.85,
           tint=PALE, ridge=8.4, piers=True)
    for a in [9, 19]:
        s.part('候讯长凳', (a, 33.15), (3.6, .65, .48), 'WAIT', 'bed')
    s.part('提审交接案', (7.45, 36.6), (2.8, .85, .86), 'WAIT')
    s.part('提审调令匣', (7.45, 36.6), (.48, .35, .25), 'WAIT', 'case', .86, note='置交接案')
    tree(s, 22.2, 55.8, '西院庭树', 4)
    s.main = s.room('法厅', 'LAW', (41, 21, 73, 33), 'S', 5.2, high=4.4, ridge=12.4,
                    eave=1.35, piers=True, bays=[41.7, 46, 50, 53.7, 60.3, 64, 68, 72.3],
                    tint=CORAL, motion='swing', yoff=1.2)
    s.part('法曹主审公案', (57, 24.95), (5.2, 1.26, .94), 'LAW')
    s.part('法厅惊堂木', (55.65, 25), (.36, .13, .09), 'LAW', 'case', .94, mat='乌木', note='置公案')
    s.part('天纪官印', (58.35, 25), (.3, .27, .27), 'LAW', 'case', .94, mat='铜钮·印石', note='置公案')
    s.part('主审座', (57, 23.18), (1.68, .94, 1.68), 'LAW', 'chair')
    for a in [46.4, 67.6]:
        s.part('法厅书记案', (a, 27), (3.8, 1.1, .86), 'LAW', yaw=90)
    for nm, box, side, tag, xx in [('西庑', (31, 26, 38.7, 39.5), 'E', 'WINGW', 32.6),
                                     ('东庑', (75.2, 23.8, 83.1, 36.8), 'W', 'WINGE', 81.6)]:
        s.room(nm, tag, box, side, 3.2, ridge=8.4)
        s.part(nm+'值案', (xx, center(box)[1]), (3, .84, .85), tag, yaw=90)
        for yy in [46.8, 50, 53.2]:
            s.column((xx+(.8 if side == 'E' else -.8), yy), tag, name=nm+'廊柱')
        x = xx+(.8 if side == 'E' else -.8)
        s.roof(nm+'前廊', (x-1.65, 45.5, x+1.65, 54.4), tag+'S', 4.8, 6.9)
    for a, b in [(43, 49.5), (67.8, 42.8), (70.8, 49.8)]:
        tree(s, a, b, '法厅前槐', 5.1)
    s.room('西前廊', 'PORCH', (33, 63, 50, 72), 'S', 9.6, high=4.5, ridge=7.8,
           motion='pass', eave=.9)
    for xx in [34.8, 48.2]:
        s.part('西前廊候坐长凳', (xx, 67.5), (4.8, .84, .48), 'PORCH', 'bed', yaw=90)
    s.room('辞曹受诉堂', 'SUIT', (64, 63, 81, 72), 'S', 3.6, piers=True, tint=PALE, ridge=8.5, yoff=.6)
    s.part('辞曹受诉案', (72.5, 65.45), (4.25, .98, .88), 'SUIT')
    s.part('受诉状匣', (73.8, 65.45), (.65, .48, .27), 'SUIT', 'case', .88, note='置案收状')
    s.part('诉状录副柜', (79, 67.6), (3.2, .76, 2.14), 'SUIT', 'case', yaw=90)
    # 东庑北偏东。廊轴与东院高程一致，走廊由梁架覆盖，留出斜入有效净宽。
    gate1 = s.gate((86, 26), 'E', 5.6, 4.4, 'LINK', '连廊西口', .54, 'pass')
    gate2 = s.gate((107, 14.5), 'W', 5.6, 4.4, 'LINK', '连廊东口', .54, 'pass')
    s.band((86, y_at(s.outline[3], s.outline[4], 86)), (86, 56), 'LINK', [gate1], .54, 5.4, '正院东墙')
    s.band((107, .6), (107, 51), 'LINK', [gate2], .54, 5.4, '东院西墙')
    length = dist(gate1.p, gate2.p)
    ang = atan2(-11.5, 21)
    s.part('东北连廊顶', (96.5, 20.25), (length+1, 6.1, 2.45), 'LINK', 'roof', 4.8, degrees(ang),
           '筒瓦·灰陶', 'RoofShadow', '按两端门心定斜轴，檐随廊顶淡出', role='ROOF')
    for i in range(5):
        x, y = lerp(gate1.p, gate2.p, (i+.5)/5)
        for a in (-2.351, 2.351):
            s.column((x-sin(ang)*a, y+cos(ang)*a), 'LINK', dia=.38, name='东北连廊檐柱', yaw=degrees(ang))
    s.room('录事厅', 'CLERK', (110.5, 19, 122.5, 35), 'S', 3.6, piers=True, ridge=9.2, tint=PALE)
    s.part('录事参军长案', (116.5, 23.4), (4, 1.1, .9), 'CLERK')
    for x in [112.1, 120.9]:
        s.part('录事抄案', (x, 28.4), (4.6, .92, .8), 'CLERK', yaw=90)
    for y in (8.7, 40):
        for x in (110, 112.4, 120, 122.4):
            s.part('录事厅'+('后' if y < 19 else '前')+'竹丛', (x, y), (1.8, 1.8, 6.3),
                   'GARDEN', 'bamboo', mat='翠竹·丛植', note='留出南北通路')
    s.room('东北案牍库', 'ARCHIVE', (131, 3, 151, 11), 'S', 3.6, iron=True, ridge=8.2,
           tint=PALE, yoff=1.1)
    for i in range(4):
        s.part('案牍密柜', (133.65+4.85*i, 4.67), (3.36, .86, 2.48), 'ARCHIVE', 'case',
               mat='楠木·铜锁', note='档案分格，南向开启')
    fmt = s.gate((128, 39), 'W', 3.4, 3.9, 'FORM', '格式院西门', .54, iron=True)
    s.band((128, 27), (128, 51), 'FORM', [fmt], .54, 5.5, '格式院西隔墙')
    s.wall((128, 27), (153.5, 27), 'FORM', '格式院北隔墙', .54, 5.5)
    s.room('格式院', 'CODES', (133, 32, 150, 43), 'W', 3.2, at=39, iron=True, ridge=8.2, tint=TAN)
    s.part('天条正本柜', (147.7, 37.5), (6.8, .98, 2.75), 'CODES', 'case',
           yaw=90, mat='榆木·包铁', note='辟独院封存，柜面向西')
    s.part('格式勘合案', (140, 34.5), (4, 1.12, .86), 'CODES')
    tree(s, 144, 47.2, '格式院庭树', 3.4)
    for name, x, y in [('南署门', 57, 79), ('西门', 3.3, 48.2), ('便门', 25.9, 41.2),
                       ('内门', 61.7, 57.9), ('西开', 129.9, 36.2)]:
        s.label(name, x, y, size=5.3, col=BRICK)
    for name, x, y in [('西院', 16, 60), ('前院', 47.5, 76.6), ('正院', 51, 47),
                       ('东院', 117, 46), ('东北连廊', 96.5, 13.4), ('槐', 43, 53.8),
                       ('竹', 116, 8.8), ('竹', 116, 40)]:
        s.label(name, x, y, size=6.4, col=SEA)
    s.trace('西门提审', [(.5, 50), (14, 50), (14, 39.1), (14, 43.5), (46, 43.5),
                           (46, 37.2), (55.6, 37.2), (55.6, 34.2)], BRICK)
    s.trace('受诉入庭', [(57, 81.5), (57, 75.3), (72.5, 75.3), (72.5, 72)], SEA)
    s.trace('南门入庭', [(57, 75.3), (57, 38.6), (58.5, 38.6), (58.5, 34.2)], SEA)
    s.trace('录事送卷', [(71, 38.5), (84.6, 38.5), (84.6, 26.8), (86, 26), (107, 14.5),
                          (141, 14.5), (141, 11.3)], BLUE)
    s.trace('勘合', [(125.4, 14.5), (125.4, 39), (133, 39)], BLUE)
    s.cuts = [('D', 'v', 57, 19, 35), ('E', 'h', 27, 40, 74)]
    return s


def design():
    p = Project()
    city_sites(p)
    ramparts(p)
    finance(p)
    market_sites(p)
    liang(p)
    prison(p)
    court(p)
    return p


def ramparts(p):
    c = p.c
    # 门墩和楼台与墙段咬合。东北和东南不能在相邻塔心间拉直线切掉坊巷。
    a = c.data['sublevels'][c.level]['bounds_m'][0]
    b = c.data['sublevels'][c.level]['bounds_m'][1]
    s = p.site('C_NG', 1, 'RAMPART', a[:2], (b[0]-a[0], b[1]-a[1], 13))
    aisle_w, aisle_e = c.city['public_aisles'][0], c.city['public_aisles'][6]
    elbows = {('C_W8', 'C_W9'): (aisle_w[0][0]-9, aisle_w[0][1]),
              ('C_E3', 'C_E4'): (aisle_e[1][0]+8, aisle_e[1][1]+6),
              ('C_E9', 'C_E10'): (aisle_e[0][0]+10, c.xy('C_E10')[1])}
    p.curtains = []
    for side in 'WE':
        chain = ['C_SG']+[f'C_{side}{i}' for i in range(1, 12)]+['C_NG']
        if side == 'W':
            chain.insert(chain.index('C_W7'), 'C_WG')
        for left, right in pairs(chain):
            path = [c.xy(left), c.xy(right)]
            if (left, right) in elbows:
                path.insert(1, elbows[left, right])
            for index, key, to in [(0, left, 1), (-1, right, -2)]:
                target = pad(c.rect(key), -.85)
                path[index] = lerp(path[index], path[to], cut(path[index], path[to], target)[1])
            for u, v in pairs(path):
                part = s.wall(s.local(u), s.local(v), 'WALL', f'{left} 至 {right} 垣墙', 1, 6.4, kind='outer')
                p.curtains.append((u, v, part))


def check_rows(p, rows):
    c = p.c
    sch = c.data['object_schema']
    ids = set()
    for row in rows:
        need(set(row) == set(sch['required']) == set(sch['properties']), 'SCHEMA', row)
        for k, spec in sch['properties'].items():
            val = row[k]
            if 'enum' in spec:
                need(val in spec['enum'], 'ENUM', (k, val))
            if spec.get('type') == 'string':
                need(isinstance(val, str) and len(val.strip()) >= spec.get('minLength', 1)
                     and re.fullmatch(spec.get('pattern', r'.+'), val), 'STR', (k, val))
            if spec.get('type') == 'number':
                need(type(val) in (int, float) and math.isfinite(val)
                     and spec['minimum'] <= val < spec['exclusiveMaximum'], 'NUMBER', val)
            if spec.get('type') == 'array':
                need(isinstance(val, list) and spec['minItems'] <= len(val) <= spec['maxItems']
                     and all(type(v) in (float, int) and math.isfinite(v) for v in val), 'VEC', val)
                for a in val:
                    t = spec['items']
                    if t['type'] == 'integer':
                        need(type(a) is int and a >= t['minimum'], 'INTEGER', a)
                    else:
                        need(Decimal(str(a)) % Decimal(str(t['multipleOf'])) == 0, 'PRECISION', a)
        uid = row['id']
        need(uid not in ids and uid.startswith(ZONE+'-'), 'REPEAT', uid)
        ids.add(uid)
        need(row['building'] in c.land, 'PARENT', uid)
        m = c.land[row['building']]
        need(row['zone'] == ZONE and row['arch_style'] == 'CIV' and row['sublevel'] == c.level and
             row['sheet'] in {f'TG-C-00{i}' for i in range(1, 5)} and
             re.fullmatch(m['fade_group']+r'_(01|02)_[A-Z0-9_]+', row['fade_group']), 'FG', uid)
        for a, b, d in zip(row['world_cm'], m['world_cm'], row['local_m']):
            need(integer(a, 10) == integer(b, 10)+integer(d), 'OBJECT_MM', uid)
        if row['fade_group'].endswith('_ROOF'):
            need(row['camera_rule'] == 'RoofShadow', 'CAMERA', uid)
        if row['fade_group'].endswith(('_STAIR', '_FLOOR', '_DRAIN')):
            need(row['camera_rule'] in ('Solid', 'FloorMask'), 'CAMERA', uid)


def check_finance(p, box):
    c = p.c
    r = c.routes['INNER']
    gap = min(line_gap(u, v, box) for u, v in pairs(c.route('INNER'))) - r['width_m']/2
    need(gap >= c.data['new_sites']['C_CAI']['keepout_m'], 'ENCROACH', gap)
    s = p.sites['C_CAI']
    need(s.world(s.doors[0].p) == c.xy('CAI_IN') and
         c.point('CAI_IN') == tuple(c.data['new_sites']['C_CAI']['reception_m']) and
         box[1] == c.point('CAI_IN')[1] and box == c.rect('C_CAI'), 'FRONTAGE', box)
    need(not c.land['C_CAI']['star_marker'] and 'C_CAI' in c.data['no_star'] and not s.stars and
         len(s.officers) == len({r.door.p for r in s.officers}) == 4 and all(
             sum(person in r.name for r in s.officers) == 1 for person in c.land['C_CAI']['people'][1:]),
         'NO_STAR', '玄坛正署/四使')
    return gap


def check_cells(cells):
    counts = Counter((sex, area, typ) for sex, area, typ, _ in cells)
    need(counts == {('男', '前', '大'): 2, ('男', '前', '普'): 3, ('男', '前', '病'): 1,
                    ('男', '后', '普'): 2, ('男', '后', '单'): 7, ('女', '前', '大'): 1,
                    ('女', '前', '普'): 2, ('女', '前', '病'): 1, ('女', '后', '普'): 4,
                    ('女', '后', '单'): 5}, 'CELL_COUNT', counts)
    need(len({room.tag for *_, room in cells}) == 28, 'CELL_ID', '囚室重号')


def check_shell(s, doors):
    # 按垣线逐段核查实体，不能仅数名称。将建筑端头投到原围垣，核缺口并集。
    exterior = [d for d in doors if min(dist(d.p, near(d.p, a, b)) for a, b in ring(s.outline)) < .55]
    need(len(exterior) == 1 and exterior[0].name == '北牢户' and exterior[0].side == 'N',
         'PRISON_GATE', [d.name for d in exterior])
    gate = exterior[0]
    need(len(s.stars) == 9 and len(set(s.stars)) == 9 and all(v in s.outline for v in s.stars),
         'PRISON_STARS', len(s.stars))
    for a, b in ring(s.outline):
        spans = []
        for part in s.parts:
            if part.group != 'PERIM' or part.kind != 'outer':
                continue
            axis = radians(part.row['yaw_deg'])
            ends = [(part.center[0]+i*cos(axis)*part.l/2, part.center[1]+i*sin(axis)*part.l/2) for i in (-1, 1)]
            if all(dist(v, near(v, a, b)) < .002 for v in ends):
                spans.append(sorted(dist(v, a) for v in ends))
        if dist(gate.p, near(gate.p, a, b)) < .001:
            spans.append([dist(a, gate.p)-gate.raw/2, dist(a, gate.p)+gate.raw/2])
        prev = 0.
        for left, right in sorted(spans):
            need(abs(prev-left) < .002, 'PRISON_GAP', (a, b, left, prev))
            prev = right
        need(abs(dist(a, b)-prev) < .002, 'PRISON_GAP', (a, b))


def plumbing(channels, outlets):
    need(set(outlets) == {'沟尾沉砂井'} and len(outlets) == 4, 'CROSS_WATER', outlets)
    need(all(za > zb and abs(za-zb-.003*dist(a, b)) < .0011
             for _, a, b, za, zb in channels), 'INVERT', '排水倒坡')
    for axis in [0, 1]:
        for location in [36.6, 43.4]:
            chain = [item for item in channels if item[1][axis] == item[2][axis] == location]
            need(len(chain) == 3 and all(a[2] == b[1] and a[4] == b[3] for a, b in pairs(chain)),
                 'DRAIN_GAP', (axis, location))
    for x, y in itertools.product([36.6, 43.4], repeat=2):
        zs = [lerp([z], [t], dist((x, y), a)/dist(a, b))[0] for _, a, b, z, t in channels
              if dist((x, y), near((x, y), a, b)) < EPS]
        need(len(zs) == 2 and abs(zs[0]-zs[1]) <= .001, 'CROSS_Z', zs)


def door_box(d):
    # 两扇闭合至全开的整个扇形由下列 AABB 保守包住，平移门含叠扇范围。
    if d.motion == 'swing':
        pts = [d.leaf_pts(i, angle) for angle in (0, pi/2) for i in (-1, 1)]
        return pad(bounds(pts), d.thick/2)
    off = d.sign*(d.depth/2+d.thick/2+.02)
    return pad(bounds([d.shift(i*d.width, off) for i in (-1, 1)]), d.thick/2)


def compare_originals(p):
    # 旧稿只复核拓扑和图示的个数。坐标、截面和用地仍只认一期 JSON，不量旧图像素。
    maps = p.c.targets['manual'].parent
    attr = '{http://www.w3.org/1999/xlink}href'
    original = ET.parse(maps/'贯索监院图.svg')
    original_beds = Counter((g.get('data-type'), sum(x.get(attr) == '#mat' for x in g.iter(NS+'use')))
                            for g in original.iter(NS+'g') if g.get('data-type'))
    beds = Counter(r.group for r in p.sites['C_PRISON'].parts if r.kind == 'bed')
    actual = Counter(({'单':'单人牢', '病':'病囚室', '大':'大通牢', '普':'普通牢'}[k], beds[r.tag])
                     for _, _, k, r in p.cells)
    need(original_beds == actual, 'LEGACY_BEDS', (original_beds, actual))
    old = ET.parse(maps/'梁坊街巷图.svg')
    streets = next(g for g in old.iter(NS+'g') if g.get('id') == 'roads')
    counts = Counter(int(re.search(r'rotate\((\d+)\)', g.get('transform'))[1])
                     for g in streets.iter(NS+'use') if g.get(attr) == '#plank')
    ls = p.sites['C_LIANG']
    need(counts == Counter(r.row['yaw_deg'] for r in ls.bridges) and
         Counter('西' if t.row['yaw_deg'] else ('北' if t.center[1] < 40 else '南')
                 for t in ls.bridges) == {'北': 4, '南': 3, '西': 3}, 'LEGACY_PLANK', counts)
    need(len([r for r in ls.rooms if r.tag.startswith('STORE')]) == 3, 'LIANG_STORE', '北库')


def check_buildings(p):
    c = p.c
    need(set(r['building'] for r in p.rows) == set(c.land) and len(p.rows) >= 110, 'COVERAGE', len(p.rows))
    check_rows(p, p.rows)
    p.setback = check_finance(p, c.rect('C_CAI'))
    port = p.sites['PIER_NECK']
    pier = p.sites['C_PIER']
    slab, = port.parts
    boundary = c.point('I12')
    need(port.world((slab.center[0], 0)) == boundary[:2] and slab.l == c.ports['I12']['width_m'] and
         port.world((slab.center[0], slab.w)) == (boundary[0], pier.base[1]) and
         abs(slab.z+slab.h+port.z0-boundary[2]) < EPS and c.route('BERTH')[-1] == boundary and
         abs(pier.base[1]+pier.w-c.xy('ROUTE_W')[1]+c.routes['NORTH_C']['width_m']/2) < EPS,
         'BERTH_JOIN', slab.id)
    for q in pier.parts:
        if q.z+q.h > 0:
            need(abs(pier.world(q.center)[0]-boundary[0])-q.l*.5 >= slab.l/2, 'BERTH_LANE', q.id)
    check_cells(p.cells)
    prison_site = p.sites['C_PRISON']
    check_shell(prison_site, prison_site.doors)
    need(prison_site.divisions[2].p[1] > prison_site.divisions[3].p[1], 'REAR_OFFSET', '后院两门')
    for sex, yard, typ, room in p.cells:
        fixtures = [pr for pr in prison_site.parts if pr.group == room.tag]
        counts = Counter(pr.kind for pr in fixtures)
        need(counts['bars'] == 2 and counts['ring'] == 1 and counts['bed'] ==
             {'单': 1, '病': 3, '普': 2, '大': 12}[typ] and
             any('医案' in x.row['name'] for x in fixtures) == (typ == '病'), 'CELL_FIT', room.name)
        a, b = center(room.box)
        need((a < 65) == (sex == '男') and (b < (64.5 if sex == '男' else 60.5)) == (yard == '前'),
             'CELL_WING', room.name)
    ls = p.sites['C_LIANG']
    compare_originals(p)
    verify_bridges(ls)
    p.cargo_path, p.cargo_worst = carry_clear(ls)
    plumbing(ls.channels, [part.row['name'] for part in ls.parts if part.kind == 'sump'])
    need(len(ls.bridges) == 10 and all(q.l >= 2.8 and (q.w-.6)/2 >= .3-EPS
         and abs(q.z+q.h) < EPS for q in ls.bridges), 'PLANK', '木板搭接')
    for k, s in p.sites.items():
        for item in s.parts:
            need(all(within(a, (0, 0, s.l, s.w), .001) and any(within(s.world(a), tile, .001)
                     for tile in c.tiles) for a in item.poly) and item.z+item.h <= s.h+EPS,
                 'OUTLINE', (k, item.id, item.box, item.z+item.h))
            if k == 'C_LIANG' and item.group in ('ACCOUNTS', 'GUEST1', 'GUEST2', 'BARGAIN'):
                need(all(within(a, s.hall_box) for a in item.poly), 'LIANG_BOUND', item.id)
            if k in ('C_COURT', 'C_PRISON') and item.kind not in ('outer', 'roof', 'wall', 'seal', 'leaf', 'lintel'):
                need(all(inside(q, s.outline) for q in item.poly), 'POLYGON', item.id)
        for r in s.rooms:
            mn, mx = c.data['architecture']['CIV']['clear_m']
            need(mn <= r.clear <= mx and r.clear >= r.door.high and r.ridge > r.clear and
                 r.clear == c.land[s.k].get('clear_m', r.clear), 'BEAM', r.name)
            if r.cols:
                need(all(abs(a.z+a.h-r.clear) < EPS for a in r.cols), 'POST', r.name)
        for a, b in itertools.combinations(s.rooms, 2):
            need(not intersect(pad(a.box, a.eave), pad(b.box, b.eave), EPS), 'EAVES', (a.name, b.name))
        # 推拉和旋转都按最不利包络，叠放时按 Z 再判。盖沟、踏面只在顶面以下。
        blockers = [a for a in s.parts if a.z+a.h > EPS and a.kind not in ('leaf', 'bars', 'lintel', 'roof')]
        motions = []
        for d in s.doors:
            if d.motion == 'pass':
                continue
            area = door_box(d)
            need(len(d.leaves) == 2 and abs(d.leaves[0].l*2-(d.thick if d.motion == 'swing' else 0)-d.width)
                 <= .001, 'LEAF_SIZE', d.name)
            for r in blockers:
                if r.z >= d.high or not intersect(area, r.box, .001):
                    continue
                if r.row['yaw_deg'] % 90 and not any(cut(a, b, area) for a, b in ring(r.poly)):
                    continue
                raise Rejected('DOOR_CLASH', (d.name, r.id, area, r.box))
            need(not any(intersect(area, old, .001) for old in motions), 'DOUBLE_DOOR', d.name)
            motions.append(area)
        for a, b in itertools.combinations(blockers, 2):
            if (a.z >= b.z+b.h-EPS or b.z >= a.z+a.h-EPS or not intersect(a.box, b.box, .002)
                    or a.kind in ('wall', 'outer') and b.kind in ('wall', 'outer')):
                continue
            if (a.row['yaw_deg'] % 90 or b.row['yaw_deg'] % 90) and not any(
                    inside(q, b.poly) for q in a.poly) and not any(inside(q, a.poly) for q in b.poly):
                continue
            # 官秤盘悬于开敞秤架内部，不与立柱相交。
            if a.row['name'].endswith('官秤架') and b.row['name'].endswith('官秤盘'):
                need(b.box[2] < a.box[2]-.12 and b.z+b.h < a.z+a.h-.2, 'SCALE_PAN', b.id)
                continue
            raise Rejected('PROP_CLASH', (a.id, a.row['name'], b.id, b.row['name']))
    verify_link_and_stairs(p)
    treads = [a for a in p.sites['C_BUREAU'].parts if a.kind == 'stair']
    need(len(treads) == 30 and all(abs(a.z+a.h-b.z) < EPS and abs(a.box[1]-b.box[3]) < EPS
         for a, b in pairs(treads)) and abs(treads[-1].z+treads[-1].h-5.4) < EPS, 'STAIR', '登鼓楼')


def carry_clear(s, extra=()):
    """抱箱人用 1.2 m 正方形包络。各段正交，直接取连续扫掠矩形（含两个端点）。"""
    points = next(t for name, t, *_ in s.routes if name == '隔巷卸货')
    blocks = [(r.id, r.box) for r in s.parts if r.z < 2.1 and r.z+r.h > .025
              and r.kind not in ('leaf', 'bars', 'stair')]
    blocks += [(d.name, b) for d in s.doors for b in open_leaves(d)]
    blocks.extend(extra)
    swept, worst = [], (math.inf, None, None)
    for j, (a, q) in enumerate(pairs(points)):
        need(a[0] == q[0] or a[1] == q[1], 'BOX_AXIS', (a, q))
        box = pad(bounds([a, q]), .6)
        swept.append(box)
        for ident, ob in blocks:
            gap = max(box[0]-ob[2], ob[0]-box[2], box[1]-ob[3], ob[1]-box[3])
            if gap < worst[0]:
                worst = (gap, ident, j)
    need(worst[0] >= .1-EPS, 'CARGO_CLEAR', worst)
    return swept, worst


def verify_bridges(site):
    for plank in site.bridges:
        k = int(plank.row['yaw_deg'] == 90)
        beams = [r for r, a, b, *_ in site.channels if '明沟' in r.row['name']
                 and abs(a[1-k]-plank.center[1-k]) < EPS and
                 a[k]-EPS <= plank.box[k] and b[k]+EPS >= plank.box[k+2]]
        need(len(beams) == 1 and abs(beams[0].w-.6) < EPS and
             abs(beams[0].box[1-k]-plank.box[1-k]-.3) < EPS and
             abs(plank.box[3-k]-beams[0].box[3-k]-.3) < EPS, 'BEARING', plank.id)


def verify_link_and_stairs(p):
    # 连廊取所有实际柱础的内侧支撑线，不用图上柱心距替代斜向净宽。
    s = p.sites['C_COURT']
    a, b = [d.p for d in s.doors if d.tag == 'LINK']
    dx, dy = b[0]-a[0], b[1]-a[1]
    def across(pt):
        return (dx*(pt[1]-a[1])-dy*(pt[0]-a[0]))/hypot(dx, dy)
    bases = [r for r in s.parts if r.kind == 'base' and r.group == 'LINK']
    edges = [max(across(pt) for pt in i.poly) if across(i.center) < 0 else
             min(across(pt) for pt in i.poly) for i in bases]
    p.link_clear = min(t for t in edges if t > 0)-max(t for t in edges if t < 0)
    need(len(edges) == 10 and p.link_clear >= 4.10, 'LINK_CLEAR', p.link_clear)
    panel = p.sites['C_CAI']
    plaque = next(t for t in panel.parts if t.row['name'] == '玄坛正署额匾')
    lintel = next(t for t in panel.parts if t.row['name'] == '玄坛正署北正门·门楣')
    need(abs(plaque.box[1]) < EPS and abs(plaque.box[3]-lintel.box[1]) < EPS and
         plaque.z >= lintel.z and plaque.z+plaque.h <= lintel.z+lintel.h, 'PLAQUE', plaque.id)
    s = p.sites['C_BUREAU']
    steps = [r for r in s.parts if r.kind == 'stair']
    landing, floorplate = sorted((r for r in s.parts if r.kind == 'deck'), key=lambda r: r.l)
    need(abs(landing.box[0]-floorplate.box[2]) < EPS and abs(landing.box[3]-steps[-1].box[1]) < EPS
         and all(abs(v.z+v.h-5.4) < EPS for v in (floorplate, landing))
         and all(abs(v.l-3.2) < EPS and abs(v.w-.3) < EPS and abs(v.h-.18) < EPS for v in steps),
         'LANDING', landing.id)
    risers = [r for r in s.parts if r.kind == 'riser']
    need(len(risers) == 29 and all(abs(a.h-b.z) < EPS and a.box == b.box for a, b in zip(risers, steps[1:])),
         'RISERS', len(risers))
    # 登梯、平台转西、入鼓架北侧。人形底面 ±400 mm，脚下取各级实高，并验上方净空。
    nodes = [(29.12, 19.8, 0)]+[(*r.center, r.z+r.h) for r in steps]+[
        (29.12, 8.5, 5.4), (16, 8.5, 5.4), (16, 14.4, 5.4)]
    p.stair_count = 0
    for u, v in pairs(nodes):
        n = ceil(dist(u[:2], v[:2])/.05)
        for i in range(n+1):
            x, y, z = lerp(u, v, i/n)
            box = (x-.425, y-.425, x+.425, y+.425)
            for r in s.parts:
                # 平台前缘与末级相接，人形脚尖允许跨越一级踢高；头顶按较高踏面验。
                if r is landing and r.z+r.h <= z+.18+EPS:
                    continue
                if r.kind in ('stair', 'riser') or r.z+r.h <= z+EPS or r.z >= min(z+.18, 5.4)+2.1 or not intersect(box, r.box, EPS):
                    continue
                raise Rejected('STAIR_HEAD', (r.id, (x, y, z)))
            p.stair_count += 1


# 只在同高轴线的真实交点连边。市门短接和市内道路一起随开闭状态撤销。
def network(segments, start, blocks=()):
    cuts = [set(line) for line in segments]
    for i, (a, b) in enumerate(segments):
        need(a[0] == b[0] or a[1] == b[1], 'CARDINAL', (a, b))
        for j in range(i):
            u, v = segments[j]
            if a[0] == b[0] and u[1] == v[1]:
                check = [(a[0], u[1])]
            elif a[1] == b[1] and u[0] == v[0]:
                check = [(u[0], a[1])]
            else:
                check = [a, b, u, v]
            for q in check:
                if within(q, bounds((a, b))) and within(q, bounds((u, v))):
                    cuts[i].add(q)
                    cuts[j].add(q)
    adj = defaultdict(dict)
    for marks in cuts:
        for a, b in pairs(sorted(marks)):
            if not any(cut(a, b, box) for box in blocks):
                adj[a][b] = adj[b][a] = dist(a, b)
    todo = [(0, start)]
    costs, previous = {start: 0}, {}
    while todo:
        length, a = heapq.heappop(todo)
        if length > costs[a]:
            continue
        for b, step in adj[a].items():
            if length+step < costs.get(b, math.inf):
                costs[b] = length+step
                heapq.heappush(todo, (length+step, b))
                previous[b] = a
    return costs, previous


def street_map(p):
    c = p.c
    names = c.city['tower_order']
    need(set(names['西']+names['东']) == set(c.wards) == set(p.ward_info) and len(c.wards) == 22,
         'WARDS', '坊名及垣楼')
    need(Counter(len(w['gates']) for w in c.wards.values()) == {4: 10, 2: 8, 3: 4}, 'WARD_TYPE', '坊数')
    need(c.xy('C_SG')[0] == c.xy('C_BUREAU')[0] < c.xy('C_NG')[0], 'SOUTH_AXIS', '市楼与南门')
    for side, seq in names.items():
        ids = [ward_key(c, name) for name in seq]
        need(len(ids) == 11 and all(c.land[k]['name'] == side+'垣'+n+'楼' for k, n in zip(ids, seq))
             and all(c.xy(k)[1] > c.xy(j)[1] for k, j in pairs(ids)), 'TOWER_ORDER', side)
    public = [(tuple(a), tuple(b)) for a, b in c.city['public_aisles']]
    p.aisles = public[:]
    rs = {n: v['rect_m'] for n, v in c.wards.items()}
    rs.update({n: c.rect(n) for n in [*c.markets, 'C_CAI']})
    p.lanes, p.streets = {}, []
    for a, b in public:
        half = c.city['aisle_min_m']/2
        need(all(line_gap(a, b, g) >= half-EPS for g in rs.values()), 'PUBLIC_WIDTH', (a, b))
        for u, v, part in p.curtains:
            need(line_gap(u, v, bounds([a, b])) >= half+part.w/2, 'RAMPART', (a, b, u, v))
        for name in c.wards:
            s = p.sites[ward_key(c, name)]
            base = s.parts[0].box
            need(line_gap(a, b, (*s.world(base[:2]), *s.world(base[2:]))) >= half-EPS, 'TOWER', name)
    for a, b, part in p.curtains:
        need(all(line_gap(a, b, r) >= part.w/2 for r in rs.values()), 'WALL_CUT', (a, b))
    def link(name, s, d, reach):
        a = s.world(d.p)
        b = min((near(a, u, v) for u, v in p.aisles), key=lambda q: dist(q, a))
        dx, dy = FACE[d.side]
        need(0 < dist(a, b) <= reach and (b[0]-a[0])*dx+(b[1]-a[1])*dy == dist(a, b) and
             all(line_gap(a, b, box) >= d.width/2 for n, box in rs.items() if name != n), 'ACCESS', (name, a, b))
        return a, b
    for name, (s, gates) in p.ward_info.items():
        for d in gates:
            segment = link(name, s, d, 20)
            need(segment[0] == tuple(c.wards[name]['gates'][d.side]), 'WARD_STAKE', name)
            public.append(segment)
            p.lanes[name, d.side] = segment
    for key in ('MONEY', 'CITY_GATE', 'CITY_AXIS'):
        public.extend(pairs([v[:2] for v in c.route(key)]))
    public.append((c.xy('C_WG'), c.xy('WEST_AISLE')))
    for name, m in c.markets.items():
        x, y, u, v = c.rect(name)
        s = p.sites[name]
        lines = [((a, y), (a, v)) for a in m['axes_x_m']]+[((x, b), (u, b)) for b in m['axes_y_m']]
        need(Counter(d.side for d in s.doors) == dict.fromkeys(SIDES, 2) and
             set(a for line in lines for a in line) == {s.world(d.p) for d in s.doors}, 'MARKET8', name)
        for a, b in lines:
            need(all(line_gap(a, b, c.rect(k)) >= m['street_width_m']/2 for k in m['shop_access']),
                 'SHOP_CLEAR', name)
            for part in s.parts:
                if part.group.startswith('SCALE') or part.kind == 'stall':
                    need(line_gap(a, b, (*s.world(part.box[:2]), *s.world(part.box[2:]))) >= m['street_width_m']/2,
                         'PAVILION', part.id)
        p.streets += lines
        p.streets += [link(name, s, d, 16) for d in s.doors]
    p.public = public
    p.streets.extend(p.shops.values())


def closed_market(p, blocks=()):
    c = p.c
    start = c.xy('CAI_IN')
    closed, prev = network(p.public, start, blocks)
    need(len(p.lanes) == 68 and all(a in closed for a, _ in p.lanes.values())
         and all(c.xy(k) in closed for k in ('I12', 'C_NG', 'C_WG', 'C_SG', 'I46'))
         and all(s.world(d.p) not in closed for k in c.markets for s in [p.sites[k]] for d in s.doors),
         'CLOSED', '市门全闭，坊门或北埠断路')
    return closed, prev


def route_checks(p):
    c = p.c
    for k in PORTS:
        p.faces[k] = c.valid_face(k, c.ports[k])
    street_map(p)
    p.closed, p.prev = closed_market(p)
    p.best_gate = {n: min((p.closed[a], d) for (name, d), (a, _) in p.lanes.items() if name == n)
                   for n in c.wards}
    p.opened, _ = network(p.public+p.streets, c.xy('CAI_IN'))
    need(len(p.shops) == 7 and all(b in p.opened and b not in p.closed for _, b in p.shops.values()),
         'OPENED', p.shops)
    need(all(s.world(d.p) in p.opened for k in c.markets for s in [p.sites[k]] for d in s.doors),
         'MARKET_OPEN', '开市门外短接')
    # 西渡、胃仓、天津和南门市道按路线折点逐段回到总控，不把层外延伸段铺两遍。
    p.profiles = {}
    for name in ('NORTH_C', 'MARKET', 'GRAIN', 'CITY_AXIS', 'CITY_GATE', 'INNER', 'CITY_PASS', 'MONEY'):
        path = c.route(name)
        slopes = []
        for u, v in pairs(path):
            if any(within(lerp(u, v, .5), box) for box in c.tiles):
                need(abs(tilt(u, v)) <= c.routes[name]['grade_max_pct']+EPS, 'GRADE', name)
                slopes.append((u, v, tilt(u, v)))
        p.profiles[name] = slopes


def open_leaves(d):
    if d.motion == 'pass':
        return []
    if d.motion == 'swing':
        step = (d.width+d.thick)/2
        return [bounds([d.shift(i*step+z*d.thick/2, d.sign*(d.inset+w*step))
                        for z, w in [(-1, 0), (1, 1)]]) for i in (-1, 1)]
    return [pad(bounds([d.shift(i*q, d.sign*(d.depth/2+d.thick/2+.02))
                        for q in [d.width/2, d.width]]), d.thick/2) for i in (-1, 1)]


class Walker:
    """离散构形空间。每格按闭方块膨胀，角色轴平行 0.8 m 方包络，四邻接不穿角。"""
    step = .20
    half = .40

    def __init__(self, s, start, shut=()):
        step = self.step
        self.site = s
        self.nx, self.ny = nx, ny = ceil(s.l/step)+1, ceil(s.w/step)+1
        self.seen = occ = bytearray(nx*ny)
        self.prev = {}
        margin = self.half+step/2-.000001

        def paint(poly):
            x, y, u, v = bounds(poly)
            for iy in range(max(0, ceil((y-margin)/step)), min(ny, floor((v+margin)/step)+1)):
                lo, hi = iy*step-margin, iy*step+margin
                xs = [a for a, b in poly if lo <= b <= hi]
                for a, b in ring(poly):
                    for line in [lo, hi]:
                        if min(a[1], b[1]) < line < max(a[1], b[1]):
                            xs.append(x_at(a, b, line))
                if xs:
                    aa, bb = max(0, ceil((min(xs)-margin)/step)), min(nx, floor((max(xs)+margin)/step)+1)
                    occ[iy*nx+aa:iy*nx+bb] = b'\1'*(bb-aa)
        for r in s.parts:
            if r.z >= 2.1 or r.z+r.h < .08 or r.kind in ('bars', 'leaf', 'stair', 'drain'):
                continue
            if r.kind in ('bamboo', 'tree'):
                paint(corners(pad((*r.center, *r.center), .45)))
            else:
                paint(r.poly)
        if hasattr(s, 'channels'):
            for piece, a, b, za, zb in s.channels:
                if '暗' in piece.row['name']:
                    continue
                k = int(a[0] == b[0])
                first = a[k]
                for board in sorted(s.bridges, key=lambda q: q.center[k]):
                    if abs(board.center[1-k]-a[1-k]) < EPS and a[k] < board.center[k] < b[k]:
                        r = list(piece.box)
                        r[k], r[k+2] = first, board.box[k]
                        paint(corners(r))
                        first = board.box[k+2]
                r = list(piece.box)
                r[k] = first
                paint(corners(r))
        for d in s.doors:
            if d.name in shut:
                for r in d.leaves:
                    paint(r.poly)
            else:
                for r in open_leaves(d):
                    paint(corners(r))
        seed = self.idx(start)
        need(occ[seed] == 0, 'WALK_SEED', (s.k, start))
        todo = deque([seed])
        occ[seed] = 2
        while todo:
            i = todo.popleft()
            for j in (i-1, i+1, i-nx, i+nx):
                if 0 <= j < len(occ) and (abs(j-i) != 1 or i//nx == j//nx) and not occ[j]:
                    occ[j] = 2
                    todo.append(j)
        self.free = occ.count(2)

    def idx(self, pt):
        need(within(pt, (0, 0, self.site.l, self.site.w)), 'GRID_LIMIT', (self.site.k, pt))
        return round(pt[1]/self.step)*self.nx+round(pt[0]/self.step)

    def has(self, point):
        return self.seen[self.idx(point)] == 2

    def passed(self, d):
        return any(self.has(d.shift(a, b*d.sign)) for b in [.8, 1.0, 1.2, 1.4]
                   for a in [-.1, 0, .1])

    def trace(self, name, points):
        for a, b in pairs(points):
            divisions = max(1, ceil(dist(a, b)/.05))
            for j in range(divisions+1):
                pt = lerp(a, b, j/divisions)
                need(self.has(pt), 'WALK_TRACE', (self.site.k, name, pt))

    def verify(self, rooms, extras=()):
        missing = [r.name for r in rooms if not self.passed(r.door)]
        missing += [str(a) for a in extras if not self.has(a)]
        need(not missing, 'WALK', (self.site.k, missing))


def pedestrian_checks(p):
    s = p.sites['C_PRISON']
    all_m = [r for a, *_, r in p.cells if a == '男']
    all_f = [r for a, *_, r in p.cells if a == '女']
    walk = Walker(s, (65, 5))
    walk.verify(s.rooms)
    for name, pts, *_ in s.routes:
        walk.trace(name, pts)
    p.walks[s.k] = walk.free
    for d, blocked, allowed in [(s.divisions[0], all_m, all_f), (s.divisions[1], all_f, all_m),
                                (s.divisions[2], all_m[6:], all_m[:6]), (s.divisions[3], all_f[4:], all_f[:4])]:
        sealed = Walker(s, (65, 5), [d.name])
        need(not any(sealed.passed(r.door) for r in blocked) and all(sealed.passed(r.door) for r in allowed),
             'LEAK', d.name)
    sealed = Walker(s, (65, 5), ['北牢户'])
    need(not any(sealed.passed(r.door) for r in s.rooms), 'LEAK', '北牢户')
    s = p.sites['C_COURT']
    suit = Walker(s, (57, 80.8), ['西院便门', '天纪西门'])
    suit.verify([r for r in s.rooms if r.tag != 'WAIT'])
    trial = Walker(s, (1.6, 50), ['前院内门', '天纪南署门'])
    trial.verify([r for r in s.rooms if r.tag in ('WAIT', 'LAW')])
    need(not suit.has((14, 50)) and not trial.has((57, 74)), 'LEAK', '受诉/提审')
    for name, pts, *_ in s.routes:
        (trial if '提审' in name else suit).trace(name, pts)
    p.walks[s.k] = suit.free
    for k, start, checks in [('C_CAI', (36, .8), [(21, 8.3), (28, 5), (44, 5), (36, 20), (36, 31)]),
                             ('C_LIANG', (40, 1), [(40, 79), (1, 40), (79, 40), (57, 26), (57, 14),
                                                  (52, 70), (61, 70), (70, 70), (75.6, 50.475), (29.8, 30)]),
                             ('C_BUREAU', (16, 30), [(29, 20.2)]), ('C_LIE', (18, 31), []),
                             ('C_CAR', (19, 30), []), ('C_SILK', (19, 31), []), ('C_BUTCHER', (17, 31), []),
                             ('C_DOU', (16, 17), [(16, 15), (16, 23)]),
                             ('C_HU', (16, 17), [(16, 15), (16, 23)])]:
        s = p.sites[k]
        trial = Walker(s, start)
        trial.verify(s.rooms, checks)
        if k in p.shops:
            need(trial.has(s.local(p.shops[k][1])), 'MARKET_JOIN', k)
        for name, pts, *_ in s.routes:
            trial.trace(name, pts)
        p.walks[k] = trial.free
        if k == 'C_LIANG':
            need(all(trial.has(r.center) for r in s.bridges), 'PLANK_ACCESS', '过沟板不可达')
        if k == 'C_CAI':
            for label in ['后院西夹门', '后院东夹门']:
                alt = Walker(s, start, [label])
                alt.verify(s.rooms)
            p.reject('两道夹门均锁，不能把墙外邻近算作已到金库', 'WALK',
                     Walker(s, start, ['后院西夹门', '后院东夹门']).verify,
                     [r for r in s.rooms if r.tag.startswith('VAULT')])


# 两种天市用车均把前导、车辕和装载物计入外廓。不是一期御驾的替身。
@dataclass(frozen=True)
class Vehicle:
    name: str
    front: float
    rear: float
    width: float
    high: float
    radius: float

    def reach(self):
        return hypot(max(self.front, self.rear), self.width/2)

    def envelope(self, pose):
        x, y, a = pose[:3]
        mid = (self.front-self.rear)/2
        return oriented((x+mid*cos(a), y+mid*sin(a)), self.front+self.rear, self.width, a)

    def offset(self):
        return hypot(self.radius+self.width/2, max(self.rear, self.front))-self.radius


FREIGHT = Vehicle('货车', 4.6, 2.6, 2.6, 3.65, 12)
VAN = Vehicle('囚车', 3.7, 2.1, 2.4, 3.45, 8)


@dataclass
class Run:
    name: str
    vehicle: Vehicle
    path: list
    half: float
    head: float
    gates: list
    poses: list = field(default_factory=list)
    results: list = field(default_factory=list)
    lengths: list = field(default_factory=list)


def curves(seq, radius, step):
    """直线与相切圆弧，返回 x、y、航向、弧标记、累计平距。圆弧限速界使用真弧长。"""
    pts = [seq[0]]
    for a, b, c in zip(seq, seq[1:], seq[2:]):
        if abs((b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0])) > EPS:
            pts.append(b)
    pts.append(seq[-1])
    last = pts[0]
    length = 0.

    def straight(a, b, heading):
        nonlocal length
        ln = dist(a, b)
        need((b[0]-a[0])*cos(heading)+(b[1]-a[1])*sin(heading) >= -EPS, 'BEND_SPACE', (a, b))
        count = max(1, ceil(ln/step))
        for i in range(count):
            yield (*lerp(a, b, i/count), heading, False, length+ln*i/count)
        length += ln

    for i, (u, v) in enumerate(pairs(pts)):
        h = atan2(v[1]-u[1], v[0]-u[0])
        if i == len(pts)-2:
            yield from straight(last, v, h)
            yield (*v, h, False, length)
            break
        w = pts[i+2]
        b = atan2(w[1]-v[1], w[0]-v[0])
        theta = (b-h+pi) % (2*pi)-pi
        r = radius if theta > 0 else -radius
        take = radius*math.tan(abs(theta)/2)
        entry = (v[0]-take*cos(h), v[1]-take*sin(h))
        yield from straight(last, entry, h)
        cx, cy = entry[0]-r*sin(h), entry[1]+r*cos(h)
        arc = radius*abs(theta)
        n = ceil(arc/step)
        for j in range(n):
            t = h+theta*j/n
            yield (cx+r*sin(t), cy-r*cos(t), t, True, length+arc*j/n)
        length += arc
        last = (cx+r*sin(b), cy-r*cos(b))


def local_roads(p):
    c = p.c
    px, py, pz = p.stations['prison']
    tx, ty, tz = p.stations['trial']
    sx, sy, sz = p.stations['suit']
    # 局部接道先向下游汇入 I11 之后的平直段。北界留 2 m 不越过 B 区。
    ax, ay = c.xy('I11')
    rx, ry = c.xy('ROUTE_W')
    bend_x = next(q[0] for q in c.route('NORTH_C') if rx < q[0] < sx)
    lane_y = ay+5
    p.jailspur = [(px, py+9, pz), (px, py, pz), (px, lane_y, pz), (px+13, lane_y, pz),
                  (ax-25, lane_y, 0), (ax, lane_y, 0), (ax, ry, 0)]
    p.lawspur = [(bend_x, ry, 0), (bend_x, ry+13, 0), (bend_x, ty-12, tz),
                 (bend_x, ty, tz), (tx, ty, tz), (tx+8, ty, tz)]
    p.suitspur = [(rx, sy+5.5, 0), (rx+20, sy+5.5, 0), (rx+55, sy+5.5, sz),
                  (sx, sy+5.5, sz), (sx, sy, sz)]
    p.ramps = [(a, b) for chain in [p.jailspur, p.lawspur, p.suitspur] for a, b in pairs(chain) if a[2] != b[2]]
    need(max(abs(tilt(a, b)) for a, b in p.ramps) <= 5 and lane_y-3 >= ay and
         dist(c.xy('C_NG'), p.suitspur[0][:2]) >= 7, 'INCLINE', p.ramps)
    axis = [c.xy('I14'), c.xy('C_SG'), (c.xy('C_SG')[0], c.xy('I46')[1]),
            c.xy('I46'), c.xy('C_NG'), c.xy('ROUTE_W')]
    origin = [c.xy('I52'), c.xy('S_CORNER')]
    jail = [v[:2] for v in p.jailspur]
    court_legs = [v[:2] for v in p.lawspur]
    trunk = ['C_SG', 'C_NG']
    p.sweeps = [
        Run('市道至北埠', FREIGHT, origin+axis+[c.xy('I12')], 4, c.ports['I46']['clear_m'], trunk),
        Run('入城折东至天津界', FREIGHT, origin+axis+[c.xy('I13')], 3, c.ports['I46']['clear_m'], trunk),
        Run('入城折西收押', VAN, origin+axis+jail[::-1], 3, c.ports['I46']['clear_m'], trunk+['C_PRISON']),
        Run('北牢户过埠至西舍', VAN, jail+court_legs, 3, c.routes['NORTH_C']['clear_m'], ['C_PRISON', 'C_COURT'])]
    # 附加同线复尺。总控车按原 R12 只进出 8 m 轴道，不借此批准狭窄支线。
    spec = c.data['vehicle']
    p.gauge = Vehicle('总控车', *(spec[k] for k in ('front_m', 'rear_m', 'width_m', 'height_m', 'turn_radius_m')))
    source = p.sweeps[0]
    p.sweeps.append(Run('总控车直达北埠', p.gauge, source.path, source.half, source.head, source.gates))
    # 受诉自北门以北折东，只到南门界面。核支路的 4 m 有效通廊及终点。
    for a, b in pairs(p.suitspur[:-1]):
        need(all(line_gap(a, b, c.rect(k)) >= 2 for k in ('C_COURT', 'C_NG', 'C_E11')),
             'SUIT_CLEAR', (a, b))
        need(all(line_gap(u, v, bounds([a[:2], b[:2]])) >= 2.5 for u, v, _ in p.curtains),
             'SUIT_WALL', (a, b))
    need(p.suitspur[-1] != p.lawspur[-2] and p.suitspur[-1] == p.stations['suit'] and
         p.lawspur[-2] == p.stations['trial'], 'SEPARATE', '两门分接')


def traffic_obstacles(p):
    """只收地面相交实物。凸四边形先分桶，狱垣斜段仍按有向矩形判。"""
    result = []
    def add(label, pos, length, width, yaw=0):
        a = radians(yaw)
        result.append((label, pos[0], pos[1], length/2, width/2, cos(a), sin(a)))
    def box(label, b):
        add(label, center(b), b[2]-b[0], b[3]-b[1])
    for name, w in p.c.wards.items():
        box(name+'坊', w['rect_m'])
    for key in ('C_SOUTH', 'C_NORTH', 'C_CAI'):
        box(p.c.land[key]['name'], p.c.rect(key))
    for s in p.sites.values():
        if s.sheet != 'TG-C-001' and s.k not in ('C_PRISON', 'C_COURT'):
            continue
        if s.block.startswith('FANG_'):
            continue
        for d in s.doors:
            for b in open_leaves(d):
                box(d.name+'·开扇', (*s.world(b[:2]), *s.world(b[2:])))
        for r in s.parts:
            if r.z+r.h <= EPS or r.z >= 4.1 or r.kind in ('leaf', 'bars', 'lintel', 'roof', 'paving'):
                continue
            add(r.row['name'], s.world(r.center), r.l, r.w, r.row['yaw_deg'])
    bins = defaultdict(list)
    for entry in result:
        name, x, y, a, b, u, v = entry
        dx, dy = abs(u)*a+abs(v)*b+10, abs(u)*b+abs(v)*a+10
        for i in range(floor((x-dx)/12), floor((x+dx)/12)+1):
            for j in range(floor((y-dy)/12), floor((y+dy)/12)+1):
                bins[i, j].append(entry)
    return bins


def clearance(x, y, c, s, l, w, ob):
    """两矩形四条分离轴投影的最大有符号间隔，是欧氏实距的安全下界。"""
    _, ox, oy, a, b, u, v = ob
    dx, dy = ox-x, oy-y
    uv, vu = abs(c*u+s*v), abs(s*u-c*v)
    return max(abs(dx*c+dy*s)-l-a*uv-b*vu, abs(dy*c-dx*s)-w-b*uv-a*vu,
               abs(dx*u+dy*v)-a-l*uv-w*vu, abs(dy*u-dx*v)-b-w*uv-l*vu)


def check_aperture(model, width, height, reserve, eps):
    lateral = (width-model.width)/2-eps
    vertical = height-model.high-reserve['pitch_allowance_m']
    need(lateral >= reserve['margin_m'], 'GATE_WIDTH', (model.name, width, lateral))
    need(vertical >= reserve['headroom_m'], 'HEADROOM', (model.name, height, vertical))
    return lateral, vertical


def bend_margin(car, half, drive):
    error = .5*min(drive['step_m'], .05)*(1+car.reach()/car.radius)
    margin = half-car.offset()-error
    need(margin >= drive['margin_m'], 'SWEEP_ROAD', (car.name, margin))
    return margin, error


def traffic(p):
    local_roads(p)
    drive = p.c.data['vehicle']
    step = min(.05, drive['step_m'])
    obs = traffic_obstacles(p)
    for run in p.sweeps:
        car = run.vehicle
        # 整段铺面按相切轴的等距带施工。曲率 <= 1/R。取角点纵距 f，对应弧长
        # R atan(f/(R+w/2))。切向投影至少 R sinθ，横偏至多 R(1-cosθ)，
        # 故外角距轴不超过 hypot(R+w/2,f)-R，反弯、直弯交点也适用。
        surface, err = bend_margin(car, run.half, drive)
        run.poses = list(curves(run.path, car.radius, step))
        run.lengths = [v[4] for v in run.poses]
        need(all(0 <= b-a <= step+EPS for a, b in pairs(run.lengths)), 'STEP', run.name)
        height = run.head-car.high-drive['pitch_allowance_m']
        run.limits = []
        for key in run.gates:
            s = p.sites[key]
            d = s.doors[0]
            lat, sky = check_aperture(car, d.width, d.high, drive, err)
            run.limits.append((d.name, lat, sky))
            height = min(height, sky)
            need(min(dist(s.world(d.p), q[:2]) for q in run.poses) <= step/2+EPS, 'GATE_AXIS', d.name)
        need(height >= drive['headroom_m'], 'HEADROOM', run.name)
        for direction in (1, -1):
            best = math.inf
            tight = None
            for j, pose in enumerate(run.poses):
                x, y, ang = pose[:3]
                c, s = cos(ang)*direction, sin(ang)*direction
                mid = (car.front-car.rear)/2
                for ob in obs.get((floor(x/12), floor(y/12)), ()):
                    gap = clearance(x+mid*c, y+mid*s, c, s, (car.front+car.rear)/2, car.width/2, ob)
                    if gap < best:
                        best, tight = gap, (ob[0], j)
            need(best-err >= drive['margin_m'], 'SWEEP_HIT',
                 (run.name, direction, best-err, tight, run.poses[tight[1]]))
            run.results.append(dict(direction=direction, lateral=best-err, top=height, error=err,
                                    surface=surface, item=tight[0], at=tight[1]))


def negative_checks(p):
    c = p.c
    seam = deepcopy(c.ports['I11'])
    seam['ends'][1]['section_local_mm'][2][0] += 1
    p.reject('I11 右上角沿 X 错 1 mm', 'SEAM_MM', c.valid_face, 'I11', seam)
    seam = deepcopy(c.ports['I12'])
    seam['ends'][1]['local_mm'][1] += 1
    p.reject('I12 中心沿 Y 错 1 mm', 'SEAM_MM', c.valid_face, 'I12', seam)
    x, y = c.xy('C_NG')
    p.reject('闭市再横封北门外主街，去北埠中断', 'CLOSED', closed_market, p,
             [(x-5, y-15, x+5, y-14)])
    for car, name, width in [(FREIGHT, '天市南门', 3.4), (VAN, '天市北门', 3.2), (VAN, '北牢户', 3)]:
        p.reject(f'{car.name}前将{name}缩到 {num(width)} m', 'GATE_WIDTH', check_aperture,
                 car, width, 6.5, c.data['vehicle'], .025)
    p.reject('未经展宽的 6 m 等宽转弯按 R12 放行总控车', 'SWEEP_ROAD', bend_margin,
             p.gauge, c.routes['NORTH_C']['width_m']/2, c.data['vehicle'])
    p.reject('西门楣压至 4.2 m', 'HEADROOM', check_aperture, VAN, 6.4, 4.2, c.data['vehicle'], .025)
    s = p.sites['C_PRISON']
    breach = deepcopy(s.doors[0])
    breach.name, breach.side, breach.p = '南侧外门', 'S', lerp(s.stars[6], s.stars[7], .5)
    p.reject('贯索南墙再开外门', 'PRISON_GATE', check_shell, s, s.doors+[breach])
    broken = copy(s)
    broken.parts = s.parts[:]
    broken.parts.remove(next(r for r in s.parts if r.group == 'PERIM' and r.kind == 'outer'))
    p.reject('只拆垣段不登记门', 'PRISON_GAP', check_shell, broken, broken.doors)
    p.reject('男监少一间', 'CELL_COUNT', check_cells, p.cells[1:])
    p.reject('女监增一间', 'CELL_COUNT', check_cells, p.cells+[p.cells[-1]])
    box = list(c.rect('C_CAI'))
    box[1] = c.xy('CAI_ST')[1]+c.routes['INNER']['width_m']/2-.001
    p.reject('玄坛署界越街缘 1 mm', 'ENCROACH', check_finance, p, box)
    altered = copy(p)
    altered.sites = dict(p.sites)
    altered.sites['C_CAI'] = copy(p.sites['C_CAI'])
    altered.sites['C_CAI'].stars = [(36, 21)]
    p.reject('为玄坛正署添虚构星位', 'NO_STAR', check_finance, altered, c.rect('C_CAI'))
    altered.c = copy(c)
    altered.c.wards = dict(c.wards, **{'增坊': c.wards['梁']})
    p.reject('将独立署地计为第二十三坊', 'WARDS', street_map, altered)
    altered.sites['C_COURT'] = copy(p.sites['C_COURT'])
    parts = altered.sites['C_COURT'].parts = list(p.sites['C_COURT'].parts)
    idx = next(i for i, q in enumerate(parts) if q.group == 'LINK' and q.kind == 'base')
    base = parts[idx] = copy(parts[idx])
    base.poly = oriented(base.center, base.l, base.w, 0)
    p.reject('斜廊一处方柱础漏转偏航', 'LINK_CLEAR', verify_link_and_stairs, altered)
    r = deepcopy(next(row for row in p.rows if row['name'] == '赵公明公案'))
    r['world_cm'][0] += .1
    p.reject('公案世界 X 与父锚相差 1 mm', 'OBJECT_MM', check_rows, p, [r])
    r = deepcopy(p.rows[-1])
    r['fade_group'] = c.land['C_NG']['fade_group']+'_01_TEST_PROPS'
    p.reject('本署物件错误跟随北门切顶', 'FG', check_rows, p, [r])
    p.reject('装卸口正中堆箱，隔巷搬运扫掠被截断', 'CARGO_CLEAR', carry_clear,
             p.sites['C_LIANG'], [('堵巷货箱', (60.1, 69.2, 61.7, 70.8))])
    p.reject('梁坊雨沟误接天河 W1', 'CROSS_WATER', plumbing, p.sites['C_LIANG'].channels,
             ['沟尾沉砂井']*3+['W1'])


def verify(p):
    check_buildings(p)
    route_checks(p)
    pedestrian_checks(p)
    traffic(p)
    negative_checks(p)
    print(f'PASS {p.c.level} | {len(p.c.land)} 地标 / {len(p.faces)} 接面，中心及四角两端残差 0 mm')
    print(f'PASS 闭两市 16 门 | {len(p.best_gate)} 坊 {len(p.lanes)} 门 | 北埠 {p.closed[p.c.xy("I12")]:.0f} m '
          f'| 玄坛退街 {num(p.setback)} m | 开市 {len(p.shops)} 处铺场')
    print(f'PASS 贯索北户唯一，男 15 女 13 | {len(p.walks)} 处步行栅格 | 门洞 {sum(len(s.doors) for s in p.sites.values())} 口')
    for r in p.sweeps:
        v = r.results[0]
        print(f'PASS {r.name} | 双向各 {len(r.poses)} 姿 | 缘 ≥ {down(v["surface"])} m | '
              f'障碍 ≥ {down(min(a["lateral"] for a in r.results))} m | 顶 ≥ {down(v["top"])} m')
    print(f'PASS {len(p.tests)} 反例逐项拒绝 | {len(p.rows)} 件毫米放样 | {p.c.sha[:12]}')


def down(x):
    return f'{floor((x+1e-10)*1000)/1000:.3f}'


# ----------------------------------- 制图 -----------------------------------
# viewBox 的一单位就是一毫米纸面。几何和文字共用页面坐标，不靠屏幕缩放调比例。
def fmt(x):
    return num(x, 4)


def colwidth(text):
    return sum(1.02 if ord(ch) > 255 else (.36 if ch in ' \'.:,|ijl' else
               .92 if ch in 'MW@' else .68 if ch.isdigit() else .76) for ch in text)


def arc(cx, cy, r, start=0, stop=2*pi, steps=32):
    return [(cx+r*cos(start+i*(stop-start)/steps), cy+r*sin(start+i*(stop-start)/steps))
            for i in range(steps+1)]


class Sheet:
    def __init__(self, p, no, title, desc, width, height):
        self.project, self.no, self.w, self.h = p, no, width, height
        self.code = f'TG-C-{no:03}'
        self.panels = []
        self.elements = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}mm" height="{height}mm" '
            f'viewBox="0 0 {width} {height}" lang="zh-CN" role="img" aria-labelledby="title desc">',
            f'<title id="title">{self.code}　{title}</title><desc id="desc">{desc}</desc>',
            '<style>text{font-family:"Microsoft YaHei","Noto Sans CJK SC",sans-serif;dominant-baseline:central}'
            'polyline,polygon,rect{stroke-linecap:round;stroke-linejoin:round}</style>',
            f'<rect width="{width}" height="{height}" fill="#f0f2ec"/>']
        g = Panel(self, 'mast', (0, 0, width, 62))
        g.rect((0, 0, width, 62), INK)
        g.rect((0, 0, 9, 62), BRICK)
        g.rect((24, 11, 64, 51), 'none', GOLD, .9)
        g.rect((26, 13, 62, 49), 'none', GOLD, .36)
        g.t(44, 31, ['市', '署', '梁', '狱'][no-1], 24, GOLD, 700)
        g.t(80, 22.5, title, 17.6, PAPER, 700, 'start')
        g.t(81, 46, desc, 6.2, '#cededa', 400, 'start')
        x = width-538
        g.line([(x, 11), (x, 51)], '#71888a', .5)
        g.t(x+16, 20, 'K8   /   钟山天庭    天市垣', 8, GOLD, 700, 'start')
        g.t(x+16, 42, 'CIV   ·   L_TG_TianShi   /   阶段 2', 5.8, PAPER, 400, 'start')
        g.t(width-304, 20, f'{width} × {height} mm', 7.2, PAPER, 600)
        g.t(width-304, 42, '北为 −Y　东为 +X　高为 +Z', 5.5, PAPER)
        g.poly([(width-205, 42), (width-196, 11), (width-187, 42), (width-196, 34)], GOLD)
        g.t(width-175, 32, '北', 7, PAPER, 700)
        g.rect((width-145, 9, width-16, 53), '#254650', GOLD, .58)
        g.t(width-80.5, 26, self.code, 11.5, GOLD, 700)
        g.t(width-80.5, 43, '建筑施工图　/　' + str(no).zfill(2)+' · 04', 5.3, PAPER)
        g.close()
        g = Panel(self, 'sign', (0, height-24, width, height))
        g.rect((0, height-24, width, height), INK)
        g.t(18, height-12, 'K8  /  TG-C     施工定位以放样表、尺寸链及物件底心为准。平面尺寸 mm，标高与总图 m。原幅 100% 输出。', 5.65, PAPER, 500, 'start')
        g.t(width-18, height-12, f'{p.c.data["contract_version"]}   ·   {p.c.sha[:12]}      /      {self.code}     单件索引见同名手册', 5.65, GOLD, 600, 'end')
        g.close()

    def panel(self, no, rect, name, info=''):
        return Panel(self, str(no).zfill(2), rect, name, info)

    def finish(self):
        need(all(g.closed for g in self.panels), 'PANEL', self.code)
        for a, b in itertools.combinations(self.panels, 2):
            need(not intersect(a.box, b.box), 'FRAME', (a.name, b.name))
        svg = '\n'.join(self.elements+['</svg>', ''])
        root = ET.fromstring(svg)
        ids = {g.get('data-id') for g in root.iter() if 'data-id' in g.attrib}
        intended = {v['id'] for v in self.project.rows if v['sheet'] == self.code}
        need(ids == intended, 'PART_NOT_DRAWN', (self.code, len(intended-ids), sorted(intended-ids)[:25], list(ids-intended)[:3]))
        self.project.drawn.update(ids)
        return svg


class Panel:
    def __init__(self, sheet, name, box, title=None, info=''):
        self.sheet, self.box, self.name = sheet, box, name
        self.x, self.y, self.u, self.v = x, y, u, v = box
        self.w, self.h = u-x, v-y
        self.out, self.closed = sheet.elements, False
        self.out.append(f'<g data-panel="{csv(box, " ")}" id="P{name}">')
        self.index, self.taken = defaultdict(list), []
        self.lo, self.hi = [], []
        sheet.panels.append(self)
        if title:
            self.rect(box, PAPER, '#96aeaa', .52, 'frame')
            self.rect((x+.4, y+.4, u-.4, y+24), '#f8f7f0')
            self.rect((x+5, y+4, x+22, y+20), SEA)
            self.t(x+13.5, y+12, name, 6.7, PAPER, 700)
            self.t(x+29, y+12, title, 8.15, INK, 700, 'start')
            if info:
                self.t(u-8, y+12, info, 5.3, BRONZE, 600, 'end')
            self.line([(x, y+24), (u, y+24)], RULE, .44, role='frame')
            self.rect((x+1, y+23.45, x+52, y+24.55), SEA)

    def close(self):
        need(not self.closed, 'PANEL_CLOSED', self.name)
        self.closed = True
        self.out.append('</g>')

    def group(self, item):
        attr = 'data-id' if item.row['sheet'] == self.sheet.code else 'data-ref'
        self.out.append(f'<g {attr}="{item.id}"><title>{item.id} · {html.escape(item.row["name"])} · '
                        f'{csv(item.row["size_mm"],"×")} mm</title>')

    def end(self):
        self.out.append('</g>')

    def bins(self, b):
        return itertools.product(range(floor(b[0]/20), floor(b[2]/20)+1),
                                 range(floor(b[1]/20), floor(b[3]/20)+1))

    def _remember(self, path, sw):
        for a, b in pairs(path):
            box = pad(bounds([a, b]), sw/2)
            for key in self.bins(box):
                self.index[key].append((a, b, sw/2, box))

    def block(self, box):
        for key in self.bins(box):
            self.index[key].append((None, None, 0, box))

    def _shape(self, tag, spec, points, fill, stroke, sw, role, dash=None, extra=''):
        sty = f'fill="{fill}"'
        if stroke and stroke != 'none':
            self._remember(points, sw)
            sty += f' stroke="{stroke}" stroke-width="{fmt(sw)}" data-check="{role}"'
            if dash:
                sty += f' stroke-dasharray="{dash}"'
        self.out.append(f'<{tag} {spec} {sty}{extra}/>')

    def rect(self, box, fill='none', stroke=None, sw=.38, role='building', dash=None):
        x, y, u, v = box
        need(u >= x and v >= y, 'DRAW_RECT', (self.name, box))
        spec = f'x="{fmt(x)}" y="{fmt(y)}" width="{fmt(u-x)}" height="{fmt(v-y)}"'
        self._shape('rect', spec, corners(box)+[(x, y)], fill, stroke, sw, role, dash)

    def poly(self, pts, fill='none', stroke=None, sw=.38, role='building', dash=None, extra=''):
        xy = ' '.join(f'{fmt(a)},{fmt(b)}' for a, b in pts)
        self._shape('polygon', f'points="{xy}"', pts+[pts[0]], fill, stroke, sw, role, dash, extra)

    def line(self, pts, color=INK, sw=.38, dash=None, role='outline'):
        xy = ' '.join(f'{fmt(a)},{fmt(b)}' for a, b in pts)
        self._shape('polyline', f'points="{xy}"', pts, 'none', color, sw, role, dash)

    def dot(self, x, y, r, fill, stroke=None, sw=.4, role='building'):
        self.poly(arc(x, y, r, steps=20)[:-1], fill, stroke, sw, role)

    def arrow(self, a, b, col, w=.65, head=3.2, role='flow'):
        self.line([a, b], col, w, role=role)
        angle = atan2(b[1]-a[1], b[0]-a[0])
        self.poly([b]+[(b[0]-head*cos(angle+j), b[1]-head*sin(angle+j)) for j in (.46, -.46)],
                  col, col, .12, role)

    @staticmethod
    def text_box(x, y, value, size, anchor):
        wide = colwidth(value)*size
        a = x-{'middle': .5, 'end': 1, 'start': 0}[anchor]*wide
        return a-.35, y-size*.79-.28, a+wide+.35, y+size*.79+.28

    def t(self, x, y, value, size=5.4, col=INK, weight=400, anchor='middle', fit=None):
        value = str(value)
        if fit:
            size = min(size, fit/colwidth(value))
        need(size >= 2.85 and value.strip(), 'TEXT_SIZE', (self.name, value, size))
        box = self.text_box(x, y, value, size, anchor)
        self.taken.append(box)
        self.block(box)
        self.out.append(f'<text x="{fmt(x)}" y="{fmt(y)}" text-anchor="{anchor}" '
                        f'font-size="{fmt(size)}" font-weight="{weight}" fill="{col}">{html.escape(value)}</text>')

    def free(self, b):
        if not (within(b[:2], self.box) and within(b[2:], self.box)):
            return False
        for key in self.bins(b):
            for a, c, w, r in self.index[key]:
                if intersect(b, r) and (a is None or cut(a, c, pad(b, w))):
                    return False
        return True

    def place(self, x, y, label, size=5, col=INK, weight=600, area=None, radius=16, minsize=3.25):
        """保留同房间语义，择取无遮挡的空白。失败直接退回出图，绝不静默跳字。"""
        a, b, u, v = area or (x-radius, y-radius, x+radius, y+radius)
        for fs in dict.fromkeys(max(minsize, size*f) for f in (1, .9, .8, .71, .62, 0)):
            half = colwidth(label)*fs/2+.4
            high = fs*.79+.3
            if a+half > u-half or b+high > v-high:
                continue
            t, q = min(u-half, max(a+half, x)), min(v-high, max(b+high, y))
            if self.free(self.text_box(t, q, label, fs, 'middle')):
                return self.t(t, q, label, fs, col, weight)
            step = max(1, .34*fs)
            # 先试轴向，再按距离搜索邻近格。超大图不把字挪出目标地块。
            for n in range(1, min(94, ceil(max(u-a, v-b)/step))+1):
                for i in range(n+1):
                    for dx, dy in [(i, n-i), (-i, n-i), (i, i-n), (-i, i-n)]:
                        px, py = t+dx*step, q+dy*step
                        if a+half <= px <= u-half and b+high <= py <= v-high:
                            if self.free(self.text_box(px, py, label, fs, 'middle')):
                                return self.t(px, py, label, fs, col, weight)
        raise Rejected('LABEL', (self.sheet.code, self.name, label, x, y, (a, b, u, v)))

    def note(self, x, y, lines, size=5.25, gap=10.5, col=MUTED, wide=None):
        for i, row in enumerate(lines):
            self.t(x, y+gap*i, row, size, col, 400, 'start', wide)

    def table(self, x, y, widths, headers, rows, dy=13, size=5.35, align=None):
        for i, row in enumerate([headers]+rows):
            top = y+dy*i
            self.rect((x, top, x+sum(widths), top+dy), SEA if not i else (FAINT if i % 2 else PAPER))
            u = x
            for j, (value, width) in enumerate(zip(row, widths)):
                anchor = (align[j] if align else 'start')
                xx = u+{'middle': width/2, 'start': 3, 'end': width-3}[anchor]
                self.t(xx, top+dy/2, value, size, PAPER if not i else (INK if j == 0 else MUTED),
                       600 if not i or not j else 400, anchor, width-5)
                u += width

    def scale(self, x, y, ratio, length, tone=INK):
        s = length*1000/ratio
        for i in range(4):
            self.rect((x+s*i/4, y, x+s*(i+1)/4, y+2.4), tone if not i % 2 else PAPER, tone, .28, 'scale')
        self.t(x-2, y+1.2, '0', 4.2, tone, 500, 'end')
        self.t(x+s+2, y+1.2, num(length)+' m', 4.2, tone, 500, 'start')


class Plan:
    def __init__(self, panel, x, y, ratio, origin=(0, 0)):
        self.g, self.ratio, self.s = panel, ratio, 1000/ratio
        self.x, self.y = x-origin[0]*self.s, y-origin[1]*self.s

    def X(self, x):
        return self.x+x*self.s

    def Y(self, y):
        return self.y+y*self.s

    def at(self, p):
        return self.X(p[0]), self.Y(p[1])

    def box(self, b):
        return (*self.at(b[:2]), *self.at(b[2:]))

    def rect(self, b, *args, **kwargs):
        self.g.rect(self.box(b), *args, **kwargs)

    def line(self, pts, *args, **kwargs):
        self.g.line([self.at(q) for q in pts], *args, **kwargs)

    def poly(self, pts, *args, **kwargs):
        self.g.poly([self.at(q) for q in pts], *args, **kwargs)

    def dot(self, pt, r, fill, stroke=INK, sw=.42):
        self.g.dot(*self.at(pt), r*self.s, fill, stroke, sw)

    def put(self, pt, label, size=5.4, col=INK, area=None, radius=18, minsize=3.25):
        self.g.place(*self.at(pt), label, size, col, 600, self.box(area) if area else None, radius, minsize)

    def chain(self, xs, ys, outer=True, total=True, meters=False):
        """实轴外引、两级尺寸。尺寸数字始终正读，纵标独立排在左侧。"""
        g = self.g
        for k, seq in enumerate((xs, ys)):
            coord = self.Y if k else self.X
            off = self.X(xs[0]) if k else self.Y(ys[0])
            extent = self.X(xs[-1]) if k else self.Y(ys[-1])

            def pos(val, perpendicular):
                return (perpendicular, coord(val)) if k else (coord(val), perpendicular)

            def ticks(val, at):
                x, y = pos(val, at)
                g.line([(x-1.28, y+1.28), (x+1.28, y-1.28)], BRONZE, .58, role='dimension')

            def dim(u, v, at):
                length = num(v-u)+' m' if meters else str(mm(v-u))
                a, b = pos((u+v)/2, at)
                if k:
                    g.t(a-2.2, b, length, 4.6, BRONZE, 500, 'end')
                else:
                    g.t(a, b-4.4, length, 4.65, BRONZE, 500, fit=(v-u)*self.s-1.05)

            sd = 23 if k else 14
            for i, val in enumerate(seq):
                end = total and i in (0, len(seq)-1)
                g.line([pos(val, off-2), pos(val, off-11-(sd if end else 0))], RULE, .26, role='dimension')
                ticks(val, off-9)
                if end:
                    ticks(val, off-9-sd)
                if outer:
                    g.line([pos(val, extent+1), pos(val, extent+10)], '#8ea8a4', .35, '2 1', 'axis')
                    x, y = pos(val, extent+15.6)
                    g.dot(x, y, 5.45, PAPER, SEA, .52, 'axis')
                    g.t(x, y, chr(65+i) if k else i+1, 4.4, SEA, 600)
            g.line([pos(seq[0], off-9), pos(seq[-1], off-9)], BRONZE, .32, role='dimension')
            for a, b in pairs(seq):
                dim(a, b, off-9)
            if total:
                g.line([pos(seq[0], off-9-sd), pos(seq[-1], off-9-sd)], BRONZE, .36, role='dimension')
                dim(seq[0], seq[-1], off-9-sd)

    def cutmarks(self, cuts):
        for letter, side, q, a, b in cuts:
            for i, value in enumerate([a, b]):
                x, y = self.at((q, value) if side == 'v' else (value, q))
                h = -1 if i else 1
                vec = (0, h) if side == 'v' else (h, 0)
                g = self.g
                g.line([(x-vec[0]*3, y-vec[1]*3), (x+vec[0]*4, y+vec[1]*4)],
                       BRICK, .86, role='cut')
                g.arrow((x, y), (x+abs(vec[1])*4, y+abs(vec[0])*4), BRICK, .65, 2.25, 'cut')
                g.place(x-vec[0]*7, y-vec[1]*7, letter, 4.8, BRICK, 700, radius=12)


def stamp(g, x, y, a, b, color=BRICK):
    g.rect((x, y, x+37, y+13), color)
    g.t(x+18.5, y+6.5, a, 5.6, PAPER, 700, fit=33)
    g.t(x+42, y+6.5, b, 6.3, INK, 600, 'start')


def part_shape(plan, r, shift=(0, 0), compact=False):
    g, z = plan.g, plan.s
    q = [(x+shift[0], y+shift[1]) for x, y in r.poly]
    b = bounds(q)
    x, y, u, v = plan.box(b)
    cx, cy = (x+u)/2, (y+v)/2
    l, w = u-x, v-y
    sm = min(l, w)
    typ = r.kind
    g.group(r)
    if typ in ('wall', 'outer'):
        plan.poly(q, WALL if typ == 'outer' else STONE, INK, .5 if not compact else .22)
        if not compact and sm > 3 and not r.row['yaw_deg'] % 90:
            if l > w:
                g.line([(x+.4, cy), (u-.4, cy)], '#92a7a0', .24, role='section')
            else:
                g.line([(cx, y+.4), (cx, v-.4)], '#92a7a0', .24, role='section')
    elif typ == 'window':
        plan.poly(q, GOLD, '#70492b', .35 if not compact else .21, 'joinery')
        if not compact:
            for j in range(1, 8):
                g.line([(x+l*j/8, y), (x+l*j/8, v)] if l > w else [(x, y+w*j/8), (u, y+w*j/8)],
                       '#70492b', .36, role='joinery')
    elif typ == 'lintel':
        plan.poly(q, 'none', BRONZE, .34 if not compact else .2, 'overhead', '2 1')
    elif typ == 'roof':
        plan.poly(q, 'none', '#79948f', .42 if not compact else .22, 'overhead', '3 1.6')
    elif typ == 'foundation':
        plan.poly(q, 'none', STONE, .62, 'section', '3 1.5')
    elif typ == 'paving':
        plan.poly(q, '#e9e6d9', RULE, .4, 'paving')
    elif typ == 'deck':
        plan.poly(q, '#f4e2c0', BRONZE, .62, 'paving')
    elif typ in ('base', 'col'):
        if typ == 'base':
            plan.poly(q, '#fff6df', INK, .45 if not compact else .25)
        else:
            sm = r.l*plan.s
            g.dot(cx, cy, sm*.5, BRICK, '#6b3528', .42 if not compact else .2)
            if not compact and sm > 4:
                g.dot(cx, cy, sm*.28, GOLD)
    elif typ in ('tree', 'bamboo'):
        for j in range(5):
            a = 2*pi*j/5+.48
            g.dot(cx+sm*.233*cos(a), cy+sm*.233*sin(a), sm*.255, '#cddfbd', '#47765c', .36, 'plant')
        g.dot(cx, cy, sm*.252, '#a7c596', '#547a53', .32, 'plant')
        for j in range(4):
            a = j*pi/2+.44
            g.line([(cx, cy), (cx+sm*.18*cos(a), cy+sm*.18*sin(a))], '#50704a', .4, role='plant')
        g.dot(cx, cy, sm*.062, '#43684b')
    elif typ == 'drain':
        if '暗' in r.row['name']:
            plan.poly(q, '#e3e7df', BLUE, .42, 'water', '1.8 1.2')
        else:
            plan.poly(q, WATER, BLUE, .5, 'water')
            g.line([(x, cy), (u, cy)] if l > w else [(cx, y), (cx, v)], '#5e9fb5', .44, role='water')
    elif typ in ('rail', 'riser'):
        plan.poly(q, '#ae693f' if typ == 'rail' else '#cfb594', '#693621', .38, 'joinery')
    elif typ in ('plank', 'stair', 'sump'):
        plan.poly(q, '#dadfd9' if typ == 'sump' else '#e8c590', BRONZE, .52, 'paving')
        if typ != 'stair':
            for i in range(1, 8):
                g.line([(x+l*i/8, y), (x+l*i/8, v)] if l >= w else [(x, y+w*i/8), (u, y+w*i/8)],
                       BRONZE, .36, role='paving')
    elif typ in ('well', 'ring', 'bollard', 'seal', 'jar', 'lamp', 'drum'):
        colors = dict(well=WATER, ring=PAPER, bollard=STONE, seal=GOLD, jar='#dcab68', lamp='#f9d987', drum=BRICK)
        g.dot(cx, cy, sm*.5, '#eee1bf', INK, .5, 'object')
        g.dot(cx, cy, sm*.36, colors[typ], BRONZE if typ == 'seal' else INK, .4, 'object')
        if typ in ('seal', 'drum', 'lamp') and sm > 3:
            g.dot(cx, cy, sm*.11, BRICK if typ == 'seal' else PAPER)
        if typ == 'well':
            for j in range(8):
                t = j*pi/4
                g.line([(cx+sm*a*cos(t), cy+sm*a*sin(t)) for a in [.37, .5]], INK, .37, role='object')
    else:
        fill = {'wood': '#e6ba82', 'bed': '#fef4d8', 'plinth': '#d7d6c9', 'chair': '#cc9263',
                'case': '#c79d72', 'basin': WATER, 'rack': '#e3d4b7', 'screen': BRICK, 'sign': GOLD,
                'stall': '#cfb088', 'tiger': '#7a8b8e'}.get(typ, '#e2c8a2')
        col = '#77482b' if typ in ('case', 'wood', 'chair', 'rack', 'bed') else INK
        plan.poly(q, fill, col, .48 if not compact else .28, 'object')
        if not compact and sm > 4:
            g.rect(pad((x, y, u, v), -min(1.4, sm*.17)), 'none', col, .3, 'object')
            if typ in ('bed', 'case', 'rack', 'stall'):
                for t in {'bed': [.23], 'case': [.5], 'rack': [.25, .5, .75], 'stall': [.5]}[typ]:
                    g.line([(x+l*t, y), (x+l*t, v)] if l > w else [(x, y+w*t), (u, y+w*t)],
                           col, .44, role='object')
            if typ == 'tiger':
                # 石台上浅刻爪印，黑虎本体随人，不烘进石台。
                for xx in (cx-l*.19, cx+l*.19):
                    g.dot(xx, cy+w*.07, w*.122, '#304950')
                    for i in [-1.5, -.5, .5, 1.5]:
                        g.dot(xx+w*.108*i, cy-w*(.21-abs(i)*.055), w*.045, '#304950')
        elif typ == 'stall' and sm > 2:
            g.line([(x+sm*.3, cy), (u-sm*.3, cy)], BRONZE, .3, role='object')
    if typ not in ('paving', 'deck', 'roof', 'lintel', 'drain', 'foundation'):
        if (r.row['yaw_deg'] % 90 == 0 and typ not in ('tree', 'bamboo')) or sm < 8:
            g.block((x, y, u, v))
    g.end()


def draw_door(plan, d, compact=False):
    g = plan.g
    if d.motion == 'pass':
        return
    for i, r, b in zip((-1, 1), d.leaves, open_leaves(d)):
        g.group(r)
        if d.motion == 'swing':
            if not compact:
                plan.line([d.leaf_pts(i, k*pi/36) for k in range(19)], BRICK, .44, '1.4 1', 'opening')
            plan.rect(b, BRICK, '#752f23', .38 if not compact else .24, 'opening')
        else:
            iron = d.motion == 'bar'
            plan.rect(b, '#355263' if iron else BRICK, INK, .38 if not compact else .22, 'opening')
            if not compact:
                # 虚线为闭位，实线为全开停扇，逐片铁栅有横闩。
                plan.poly(r.poly, 'none', INK if iron else BRICK, .35, 'opening', '1.25 .8')
                if iron:
                    for j in (.12, .38, .62, .88):
                        z = (d.width/2)*i*j
                        plan.line([d.shift(z, d.sign*t) for t in [0, .46]], INK, .46, role='opening')
                else:
                    a = d.shift(.08*i, d.sign*.35)
                    e = d.shift(.42*d.width*i, d.sign*.35)
                    g.arrow(plan.at(a), plan.at(e), BRICK, .4, 1.45, 'opening')
        g.end()


def trace(plan, points, color, width=.68, dash='4 2'):
    pts = [plan.at(a) for a in points]
    plan.g.line(pts, color, width, dash, 'flow')
    for a, b in pairs(pts):
        if dist(a, b) >= 18:
            plan.g.arrow(lerp(a, b, .56), lerp(a, b, .6), color, width, min(4, 4.6*width))


def draw_site(plan, s, zoom=None, labels=True, grid=True, paths=True, cuts=True, upper=False):
    g = plan.g
    if grid:
        plan.chain(*s.axes)
    if not zoom:
        plan.poly(s.outline, '#fbf6e9', '#94a8a2', .44, 'boundary')
    def in_scope(box):
        return not zoom or all(within(pt, zoom, .05) for pt in corners(box))
    for b, col in s.zones:
        if in_scope(b):
            plan.rect(b, col)
    if s.k == 'C_LIANG' and not zoom:
        for b in [(37, .6, 43, 79.4), (.6, 37, 79.4, 43)]:
            plan.rect(b, ROAD)
        for b in [(2, 15.2, 36.3, 18.32), (2, 58.6, 36.3, 61.82), (11.2, 61, 14.23, 77.8),
                  (21, 18, 23.82, 36.3), (59.4, 43.6, 62.4, 77.8)]:
            plan.rect(b, '#f7e8c7')
    if s.k == 'C_PRISON':
        plan.poly([(11.4, 37.5), (65, 37.5), (65, 90.15), (58, 89.5), (27, 84.5), (.8, 54)], '#f5f2e7')
        plan.poly([(65, 37.5), (128.5, 37.5), (129, 44.5), (116, 82), (84, 92.2), (65, 90.1)], '#f4f6ed')
    if s.k == 'C_COURT':
        plan.rect((28, 56, 86, 81.5), '#f7ecd9')
        plan.rect((.5, 26, 28, 66), '#e8efea')
        plan.rect((128, 27, 153.5, 51), '#f3e6d2')
        plan.poly([(86, 23.8), (107, 12.3), (107, 16.7), (86, 28.2)], '#ebdfbf')
    if not upper:
        for r in s.rooms:
            if in_scope(r.box):
                plan.rect(r.box, r.tint)
    special = ('leaf', 'bars')
    def order(r):
        return {'paving': 0, 'deck': 0, 'drain': 1, 'plank': 2, 'sump': 2, 'wall': 3,
                'outer': 3, 'base': 4, 'col': 5, 'lintel': 6, 'roof': 7}.get(r.kind, 8)
    for r in sorted(s.parts, key=order):
        if r.kind in special or not in_scope(r.box):
            continue
        if s.k == 'C_BUREAU' and upper != (r.group == 'DRUM') and not (r.group == 'STAIR' and r.kind in ('stair', 'rail')):
            continue
        part_shape(plan, r)
    if upper:
        plan.put((16, 11), '鼓楼上层　+5.400', 6)
        plan.put((16, 18.25), '开闭市鼓', 4.85, BRICK)
        return
    for d in s.doors:
        if not zoom or within(d.p, zoom):
            draw_door(plan, d)
    if paths:
        for _, pts, col, w in s.routes:
            if all(not zoom or within(a, zoom) for a in pts):
                trace(plan, pts, col, min(1.15, plan.s*w*.58))
    if cuts:
        plan.cutmarks([v for v in s.cuts if not zoom or v[0] in ('A', 'B')])
    if labels:
        for label in s.labels:
            if zoom and not within(label.pos, zoom):
                continue
            if not label.area:
                radius = 17 if plan.s < 15 else 22
                plan.put(label.pos, label.text, label.size, label.color, radius=radius)
            else:
                plan.put(label.pos, label.text, label.size, label.color, label.area, minsize=3.15)


def market_diagram(plan, s):
    c, g = s.c, plan.g
    m = c.markets[s.k]
    plan.rect((0, 0, s.l, s.w), TAN)
    for a in m['axes_x_m']:
        x = a-s.base[0]
        plan.rect((x-3, 0, x+3, s.w), PAPER)
    for a in m['axes_y_m']:
        y = a-s.base[1]
        plan.rect((0, y-3, s.l, y+3), PAPER)
    for item in s.parts:
        if item.kind not in ('leaf', 'bars'):
            part_shape(plan, item, compact=True)
    for d in s.doors:
        draw_door(plan, d, True)
    labels = {'C_BUREAU': '市楼', 'C_DOU': '斗', 'C_HU': '斛', 'C_LIE': '列肆',
              'C_CAR': '车肆', 'C_SILK': '帛度', 'C_BUTCHER': '屠肆'}
    for k in m['shop_access']:
        b = c.rect(k)
        box = (*s.local(b[:2]), *s.local(b[2:]))
        plan.rect(box, PAPER, BRICK, .6)
        plan.put(center(box), labels[k], 6, BRICK, box)
        a, b = s.job.shops[k]
        plan.line([s.local(a), s.local(b)], SEA, .55, '1 .9', 'flow')


# 立剖。墙体、门窗、各开间轴心、底面、梁底与屋脊均与房间对象共用数值。
def level(g, x, y, text, flip=False, size=4.8):
    sign = -1 if flip else 1
    g.line([(x, y), (x+sign*7, y)], BLUE, .42, role='level')
    g.poly([(x+sign*3.4, y), (x+sign*1.2, y-3.6), (x+sign*5.6, y-3.6)], BLUE)
    g.t(x+sign*9, y-1.1, text, size, BLUE, 600, 'end' if flip else 'start')


def hdim(g, a, b, y, txt, fs=4.65, below=False):
    g.line([(a, y), (b, y)], BRONZE, .34, role='dimension')
    for xx in (a, b):
        g.line([(xx, y-2), (xx, y+2)], BRONZE, .28, role='dimension')
        g.line([(xx-1, y+1), (xx+1, y-1)], BRONZE, .54, role='dimension')
    g.t((a+b)/2, y+(4.75 if below else -4.75), txt, fs, BRONZE, 600, fit=b-a-1.5)


def hatch(g, box, spacing=3, bg='#e5d6b9', ink=BRONZE):
    g.rect(box, bg, ink, .55, 'section')
    x, y, u, v = box
    t = x+spacing
    while t < u+v-y:
        g.line([(max(x, t-(v-y)), y+max(0, v-y-(t-x))), (min(u, t), v-max(0, t-u))],
               ink, .23, role='hatch')
        t += spacing


def facade_roof(g, left, right, y, ridge_y, scale, external, overhang=.8, hip=True):
    # 檐椽起翘线。剖面画梁架，外立面画瓦垄，不用屋顶剪影代剖。
    lo, hi = left-overhang*scale, right+overhang*scale
    top = ridge_y+.18*scale
    beam = y-.36*scale
    eave = y-.86*scale
    mid = (left+right)/2
    wing = min((right-left)/4, 3.2*scale)
    r1, r2 = (lo+wing, hi-wing) if hip else (mid, mid)
    g.rect((left-.12*scale, beam, right+.12*scale, y), '#985132', INK, .56, 'section')
    if external:
        g.rect((lo, eave, hi, beam), '#2c595a', INK, .58, 'building')
        n = max(6, int((hi-lo)/(.42*scale)))
        for j in range(n):
            x = lo+(hi-lo)*(j+.5)/n
            g.dot(x, beam-.18*scale, min(.08*scale, 1.1), GOLD)
        skew = .3*scale
        def roof_line(f):
            return lerp((lo, eave-skew), (hi, eave-skew), f)[0], eave-skew*(2*f-1)**6
        g.poly([roof_line(i/36) for i in range(37)]+[(r2, top), (r1, top)], '#3c6269', INK, .68)
        for i in range(1, n):
            f = i/n
            tx = r1+(r2-r1)*f
            xx, yy = roof_line(f)
            g.line([(tx, top+.24), ((tx+xx)/2, top+.58*(yy-top)), (xx, yy-.1)],
                   '#809c9a', .33, role='tile')
        for t in (0, 1):
            x0 = r1 if t == 0 else r2
            sign = 1 if t == 0 else -1
            g.line([(x0, top), (x0+sign*.65*scale, top-.08*scale), (x0+sign*.52*scale, top+.18*scale)],
                   '#bb8248', 1.1, role='tile')
        g.line([(r1, top), (r2, top)], INK, .13*scale, role='tile')
    else:
        a, q = (lo, eave-.12*scale), (hi, eave-.12*scale)
        profile = [a, ((lo+r1)/2, eave-.38*(eave-top)), (r1, top), (r2, top),
                   ((r2+hi)/2, eave-.38*(eave-top)), q]
        g.poly(profile+[(x, h+.21*scale) for x, h in reversed(profile)], '#58777a', INK, .58, 'section')
        g.line([(lo, beam), (hi, beam)], INK, .66, role='section')
        if not hip:
            for i in [1, 2, 3]:
                a = lo+(mid-lo)*i/4
                b = hi-(hi-mid)*i/4
                y1 = eave-(eave-top)*(.38 if i == 2 else (.16 if i == 1 else .68))+.24*scale
                g.rect((a, y1, b, y1+.2*scale), '#a56842', INK, .43, 'section')
                for xx in (a+.22*scale, b-.22*scale):
                    g.line([(xx, y1+.2*scale), (xx, beam)], '#8f6244', .12*scale, role='section')
        else:
            g.line([(r1, beam), (r1, top+.25*scale), (r2, top+.25*scale), (r2, beam)],
                   '#946248', .12*scale, role='section')


def draw_view(g, s, r, x, y, ratio, view, props=True, deck=False, zzero=None, levels=True):
    """x 为图上首轴，y 为地坪。long 取北至南，cross 取西至东，front 为正面。"""
    scale = 1000/ratio
    along_y = view == 'long' or (view == 'front' and r.side in 'EW')
    k = int(along_y)
    lower, upper = r.box[k], r.box[k+2]
    span = upper-lower
    u = x+span*scale
    at = lambda v: x+(v-lower)*scale
    ht = lambda v: y-v*scale
    z = s.z0 if zzero is None else zzero
    outside = view == 'front'
    dy = .45*scale
    g.line([(x-(r.eave+.55)*scale, y), (u+(r.eave+.55)*scale, y)], INK, .76, role='section')
    hatch(g, (x-.55*scale, y+.2, u+.55*scale, ht(-.33)), 4, '#ded9c7', '#697b77')
    colx = r.axes[k]
    if outside:
        # 立面在门心处分两组隔扇。门中没有投影立柱。
        g.rect((x, ht(r.clear), u, y), '#ece1c9', INK, .68)
        a, b = at(r.door.p[k]-r.door.raw/2), at(r.door.p[k]+r.door.raw/2)
        for j, (l, h) in enumerate(pairs(colx)):
            v1, v2 = at(l)+dy, at(h)-dy
            if not (v2 < a or v1 > b) or v2-v1 < scale:
                continue
            g.rect((v1, ht(3.75), v2, ht(.95)), '#365762', BRONZE, .58)
            for n in range(1, 8):
                t = v1+(v2-v1)*n/8
                g.line([(t, ht(3.75)), (t, ht(.95))], '#d8aa71', .38, role='joinery')
            for n in range(1, 5):
                g.line([(v1, ht(.95+n*.56)), (v2, ht(.95+n*.56))], '#d8aa71', .39, role='joinery')
        g.rect((a, ht(r.door.high), b, y), '#132e36', BRONZE, .74)
        for xx in (a, b):
            g.line([(xx, ht(r.door.high)), (xx, y)], BRICK, .14*scale, role='joinery')
        hdim(g, a+.12*scale if r.door.motion == 'swing' else a,
             b-.12*scale if r.door.motion == 'swing' else b, y+15, mm(r.door.width))
    else:
        for xx in [x, u]:
            is_door = ((along_y and r.side == ('N' if xx == x else 'S')) or
                       (not along_y and r.side == ('W' if xx == x else 'E')))
            d = r.door.depth*scale/2
            hatch(g, (xx-d, ht(r.clear), xx+d, ht(r.door.high if is_door else 0)), 2.4, '#b2c6bf', WALL)
            if is_door and r.door.motion == 'bar':
                for i in (-1, 1):
                    g.line([(xx+i*.65, y), (xx+i*.65, ht(r.door.high))], INK, .6, role='section')
        if props:
            # 沿切面或朝内投影实物的实际宽高，不拉伸物件占满开间。
            for obj in s.parts:
                if obj.group != r.tag or obj.kind in ('roof', 'base', 'col', 'wall', 'leaf', 'bars', 'lintel', 'window'):
                    continue
                a, b = obj.box[k], obj.box[k+2]
                if a < lower or b > upper:
                    continue
                xp, xq = at(a), at(b)
                yp, yq = ht(obj.z+obj.h), ht(obj.z)
                g.rect((xp, yp, xq, yq), '#dbb583' if obj.kind not in ('case', 'screen') else '#b97452',
                       INK, .46, 'object')
                if obj.kind in ('wood', 'bed') and yq-yp > 4:
                    g.rect((xp+1.5, yp+(yq-yp)*.3, xq-1.5, yq), PAPER, INK, .36, 'object')
                if obj.kind == 'rack':
                    g.line([(xp, yp), (xq, yq)], BRONZE, .4, role='object')
        g.line([(x-.65*scale, ht(4.6)), (u+.65*scale, ht(4.6))], BLUE, .4, '3 1.8', 'cut')
    if r.cols:
        for px in colx:
            t = at(px)
            g.rect((t-.33*scale, ht(.2), t+.33*scale, y), '#a5b3a8', INK, .44)
            g.rect((t-.22*scale, ht(r.clear), t+.22*scale, ht(.2)), '#9c503e', '#673b2d', .44)
            for i in range(3):
                d = (.35+i*.14)*scale
                g.rect((t-d, ht(r.clear+.16*(i+1)), t+d, ht(r.clear+.16*i)), '#c18d55', INK, .34)
    if not deck:
        facade_roof(g, x, u, ht(r.clear), ht(r.ridge), scale, outside, r.eave, not along_y)
    else:
        bearing = item(s, '市鼓楼承板')
        drum = item(s, '卯申开闭市鼓')
        deckx = [at(bearing.box[i]) for i in (k, k+2)]
        g.rect((deckx[0], ht(5.4), deckx[1], ht(4.8)), '#a18355', INK, .75, 'section')
        for i in sorted(set(obj.center[k] for obj in s.parts if obj.group == 'DRUM' and obj.kind == 'col')):
            g.rect((at(i)-.21*scale, ht(10.2), at(i)+.21*scale, ht(5.4)), BRICK, INK, .4)
        facade_roof(g, x, u, ht(10.2), ht(13.8), scale, outside, 1, not along_y)
        support = item(s, '开闭市鼓架')
        g.rect((at(support.box[k]), ht(6.3), at(support.box[k+2]), ht(5.4)), BRONZE, INK, .52)
        dx = at(drum.center[k])
        if along_y:
            g.rect((dx-.725*scale, ht(8.56), dx+.725*scale, ht(6.3)), BRICK, INK, .62)
            for yy in (6.52, 8.34):
                g.line([(dx-.74*scale, ht(yy)), (dx+.74*scale, ht(yy))], GOLD, .86, role='object')
        else:
            for rad, color in [(1.13, BRICK), (1.01, GOLD), (.93, TAN), (.22, BRICK)]:
                g.dot(dx, ht(7.43), rad*scale, color, BRONZE, .42, 'object')
            for n in range(20):
                theta = n*pi/10
                g.dot(dx+1.06*scale*cos(theta), ht(7.43)+1.06*scale*sin(theta), .033*scale, GOLD)
        if outside:
            # 二层正立面含平台、30 级明梯和栏槛。所有边线取清册的已圆整坐标。
            for obj in s.parts:
                if obj.kind == 'stair' or obj.row['name'] == '鼓楼登临平台':
                    g.rect((at(obj.box[0]), ht(obj.z+obj.h), at(obj.box[2]), ht(obj.z)),
                           '#c39761', INK, .4, 'section')
            for obj in s.parts:
                if obj.kind == 'rail' and obj.group == 'STAIR':
                    g.rect((at(obj.box[0]), ht(obj.z+obj.h), at(obj.box[2]), y), BRICK, INK, .38)
            for n in range(37):
                tx = lerp((deckx[0], 0), (deckx[1], 0), n/36)[0]
                g.line([(tx, ht(5.4)), (tx, ht(6.5))], '#8f4b27', .07*scale, role='joinery')
            g.line([(a, ht(6.5)) for a in deckx], BRICK, .12*scale, role='joinery')
        level(g, u+scale*(4.6 if outside else 1.6), ht(10.2), '+10.200')
    if not outside and not along_y:
        # 剖到正脊下的抬梁架，按柱列落蜀柱。横剖保留纵向联系枋和两端斜撑。
        below = 10.2 if deck else r.clear
        eave = 1 if deck else r.eave
        truss = sorted({a.center[0] for a in s.parts if a.group == 'DRUM' and a.kind == 'col'}) if deck else colx
        shift = min(span/4, 3.2)-eave
        v1, v2 = lower+shift, upper-shift
        levels_x = [v1]+[q for q in truss if v1+.60 < q < v2-.60]+[v2]
        beamtop = ht(below+.36)
        crown = ht(r.ridge-.5)
        if crown < beamtop-scale*.45:
            midy = .45*beamtop+.55*crown
            g.rect((at(v1), midy-.085*scale, at(v2), midy+.085*scale), '#b07c52', INK, .34, 'section')
            for j, val in enumerate(levels_x):
                xx = at(val)
                g.rect((xx-.08*scale, crown, xx+.08*scale, beamtop), '#bc8455', INK, .34, 'section')
                for side in (-1, 1):
                    pos = j+side
                    if 0 <= pos < len(levels_x):
                        run = min((beamtop-midy)*.87, abs(at(levels_x[pos])-xx)*.38)
                        g.line([(xx, midy), (xx+side*run, beamtop)], '#a16840', .104*scale, role='section')
            g.rect((at(v1)-.09*scale, crown-.12*scale, at(v2)+.09*scale, crown+.07*scale),
                   '#a36a44', INK, .32, 'section')
    if levels:
        for value in [0, 5.4 if deck else r.clear, r.ridge]:
            level(g, u+scale*(4.6 if deck and outside else r.eave+.7), ht(value), f'{z+value:+.3f}')
    for a, b in pairs(colx):
        hdim(g, at(a), at(b), y+(27 if outside else 15), mm(b-a))
    if len(colx) > 2 or lower != colx[0]:
        hdim(g, x, u, y+(39 if outside else 27), mm(span), 5)


def gate_section(g, x, y, width, height, ratio, title, model=None, slab=.68):
    sc = 1000/ratio
    a, b = x, x+width*sc
    base = y-height*sc
    for xx in [a-slab*sc, b]:
        hatch(g, (xx, base, xx+slab*sc, y), 3.1, '#c5d2c9', WALL)
    g.rect((a-slab*sc, base-.48*sc, b+slab*sc, base), '#b5704a', INK, .68, 'section')
    g.line([(a-(slab+.5)*sc, y), (b+(slab+.5)*sc, y)], INK, .78, role='section')
    hdim(g, a, b, y+11, mm(width))
    level(g, b+(slab+.25)*sc, base, num(height)+' m')
    if model:
        cx = (a+b)/2
        lo, hi = cx-model.width*sc/2, cx+model.width*sc/2
        g.rect((lo, y-model.high*sc, hi, y), CORAL, BRICK, .7, 'vehicle')
        g.rect((lo, y-(model.high+.45)*sc, hi, y-model.high*sc), 'none', BRICK, .45, 'vehicle', '2 1')
        for xx in [lo+.24*sc, hi-.24*sc]:
            g.rect((xx-.11*sc, y-.88*sc, xx+.11*sc, y), INK)
        g.rect((lo+.12*sc, y-1.25*sc, hi-.12*sc, y-1*sc), BRONZE)
        g.t(cx, y-model.high*.64*sc, model.name, 4.5, BRICK, 700)
    g.t((a+b)/2, y+21, title, 5.4, INK, 600)


def miniature(g, x, y, label, part, ratio=20, facetype='desk', caption=True):
    """单件大样，以局部 L 向看主面。y 为物件支承面。"""
    s = 1000/ratio
    l, w, h = part.l*s, part.w*s, part.h*s
    a, b, q = x-l/2, x+l/2, y-h
    if facetype in ('desk', 'bed', 'case', 'screen'):
        g.rect((a, q, b, q+h*.14), '#b27549', INK, .57, 'detail')
        for xx in (a+.055*l, b-.055*l):
            wd = min(.045*l, .09*s)
            g.rect((xx-wd, q+h*.14, xx+wd, y), '#945031', INK, .52, 'detail')
        if facetype == 'case':
            g.rect((a+l*.1, q+h*.14, b-l*.1, y-h*.07), '#d4a46d', INK, .45, 'detail')
            for i in range(3):
                for j in range(3):
                    dx, dy = l*.8/3, h*.79/3
                    xx, yy = a+l*.1+dx*i, q+h*.14+dy*j
                    g.rect((xx+.6, yy+.6, xx+dx-.6, yy+dy-.6), 'none', INK, .36, 'detail')
                    g.dot(xx+dx/2, yy+dy/2, .95, GOLD, INK, .28, 'detail')
        elif facetype == 'screen':
            for i in range(3):
                dx = l*.8/3
                xx = a+l*.1+i*dx
                g.rect((xx+.6, q+h*.17, xx+dx-.6, y-h*.15), '#265157', BRONZE, .46, 'detail')
                for t in (1, 2, 3, 4):
                    g.line([(xx+dx*.16, q+h*(.21+t*.11)), (xx+dx*.84, q+h*(.21+t*.11))],
                           GOLD, .6, role='detail')
        else:
            g.rect((a+l*.1, q+.22*h, b-l*.1, q+.37*h), '#b9814c', INK, .49, 'detail')
            g.line([(a+l*.1, y-h*.24), (b-l*.1, y-h*.24)], BRONZE, .08*s, role='detail')
    elif facetype == 'rack':
        g.rect((a, y-6, b, y), '#93613e', INK, .6, 'detail')
        for xx in (a+.2*l, b-.2*l):
            g.rect((xx-2, q, xx+2, y-6), '#b67d49', INK, .44, 'detail')
        for yy in (q+.18*h, q+.45*h, q+.72*h):
            g.rect((a, yy, b, yy+3.8), '#c68952', INK, .48, 'detail')
            for i in range(3):
                g.dot(a+l*(.32+.18*i), yy-1.2, 1.8, GOLD, INK, .34, 'detail')
    elif facetype == 'chain':
        g.rect((a, q, a+.22*l, y), STONE, INK, .58)
        g.dot(a+l*.56, y-.5*h, .41*min(l, h), '#9bafb2', INK, .6)
        g.dot(a+l*.56, y-.5*h, .27*min(l, h), PAPER, INK, .5)
    elif facetype == 'stone':
        hatch(g, (a, q, b, y), 3, '#e6e5d8', STONE)
    elif facetype == 'measure':
        g.poly([(a, q), (b, q), (b-.08*l, y), (a+.08*l, y)], '#ad9463', INK, .54)
        for i in range(5):
            g.line([(a+.15*l, q+3+i*2), (a+.27*l, q+3+i*2)], INK, .3, role='detail')
        g.rect((a, q, b, q+.12*h), '#c59d59', INK, .52)
    if caption:
        hdim(g, a, b, y+12, mm(part.l))
        g.t(x, y+23, label, 5.15, INK, 600)
        g.t(x, y+33.5, csv(part.row['size_mm'], ' × '), 4.65, MUTED)


def item(s, name):
    return next(r for r in s.parts if r.row['name'] == name)


def portal_elevation(g, s, d, roof_name, cx, y, ratio, plaque=''):
    """临街正投影，门墙、楣下、屋脊、单叶和铜钉在各自标高上。"""
    sc = 1000/ratio
    cap = item(s, roof_name+'·瓦顶')
    lintel = item(s, d.name+'·门楣')
    need(abs(cap.z-lintel.h-lintel.z) < EPS, 'GATE_BEAM', d.name)
    z = lambda h: y-h*sc
    ext = (cap.l if d.side in 'NS' else cap.w)*sc/2
    m = d.raw*sc/2
    left, right = cx-ext, cx+ext
    g.line([(left-sc, y), (right+sc, y)], INK, .82, role='section')
    hatch(g, (left, y+.1, right, z(-.38)), 4, '#d7d6c5', STONE)
    g.rect((left, z(cap.z), right, y), '#dbd9c9', STONE, .65, 'building')
    # 留白门枢、墩身砖缝及台脚。封闭位两扇各有 3 × 5 个门钉。
    for xx, xu in [(left, cx-m), (cx+m, right)]:
        g.rect((xx, z(.45), xu, y), '#95a6a1', INK, .5, 'building')
        for n in range(1, floor((cap.z-.45)/.36)):
            h = .45+.36*n
            g.line([(xx, z(h)), (xu, z(h))], '#a5afa3', .31, role='joinery')
            for j in range(1, 5):
                v = xx+(xu-xx)*(j-.45*(n%2))/5
                g.line([(v, z(h)), (v, z(h-.36))], '#a5afa3', .26, role='joinery')
    g.rect((cx-m, z(d.high), cx+m, y), INK, INK, .75)
    for sign, leaf in zip((-1, 1), d.leaves):
        xa, xb = sorted((cx, cx+sign*leaf.l*sc))
        g.rect((xa, z(d.high), xb, y), '#844332' if plaque else '#344d52', INK, .66, 'joinery')
        for j in range(1, 8):
            x = xa+(xb-xa)*j/8
            g.line([(x, z(d.high)), (x, y)], '#4c3228' if plaque else INK, .33, role='joinery')
        for n in range(5):
            yy = z(d.high*(.1+n*.2))
            g.rect((xa, yy-.07*sc, xb, yy+.07*sc), '#613120' if plaque else INK, BRONZE, .32)
            for j in (.18, .5, .82):
                g.dot(xa+(xb-xa)*j, yy, .078*sc, GOLD, BRONZE, .35)
        g.dot(cx+sign*.45*sc, z(d.high*.44), .17*sc, INK, GOLD, .9)
    if plaque:
        seal = item(s, '玄坛正署额匾')
        g.rect((cx-seal.l*sc/2, z(seal.z+seal.h), cx+seal.l*sc/2, z(seal.z)), INK, GOLD, .74)
        g.t(cx, z(seal.z+seal.h/2), plaque, 6.6, GOLD, 600)
    facade_roof(g, left+.65*sc, right-.65*sc, z(cap.z), z(cap.z+cap.h), sc, True, .65)
    for h in (0, d.high, cap.z+cap.h):
        level(g, right+1.12*sc, z(h), f'{s.z0+h:+.3f}')
    hdim(g, cx-m, cx+m, y+20, f'墙口 {mm(d.raw)}')
    hdim(g, left, right, y+30, mm((right-left)/sc))


def more_markets(page, p):
    s = p.sites['C_CAI']
    g = page.panel(21, (2040, 76, 2688, 452), '玄坛正署　北门临街立面', '1∶50　/　闭扇')
    portal_elevation(g, s, s.doors[0], '北正门', 2243, 352, 50, '玄 坛 正 署')
    g.table(2455, 153, [95, 113], ['门屋部位', '实尺 mm'],
            [['屋面平投', '14000 × 3800'], ['墙厚', '720'], ['楣下', '5000'], ['单扇宽', '3060'],
             ['单扇厚', '120'], ['全开净宽', '6000'], ['匾额厚', '160'], ['匾额底', '5060']], 22, 6.1)
    g.t(2058, 420, '门额外面齐北界。照壁在门内 6 m，向两侧分行。', 6, MUTED, 500, 'start')
    g.scale(2528, 421, 50, 5)
    g.close()
    g = page.panel(22, (2040, 464, 2688, 858), '四使司房　相对两厅横剖', '1∶60　/　西至东')
    for i, r in enumerate([s.officers[0], s.officers[2]]):
        xx = 2071+i*319
        draw_view(g, s, r, xx, 700, 60, 'cross')
        g.t(xx+114, 749, r.name+'　/　门朝'+CN[r.side], 6.5, SEA, 700)
    g.note(2057, 796, ['本图移近展示，未画中间开敞院坪。西庑北萧升、南曹宝，东庑北陈九公、南姚少司。',
                       '墙心 14000 × 11000，库案与坐具依职司镜向。每厅独立开门，净 3200 × 3800。'], 5.95, 21)
    g.scale(2555, 834, 60, 5)
    g.close()
    g = page.panel(23, (2040, 870, 2688, 1276), '粮契金库　横剖与柜面投影', '1∶50　/　西在左')
    vault = next(r for r in s.rooms if r.tag == 'VAULT2')
    draw_view(g, s, vault, 2134, 1141, 50, 'cross', props=False)
    for pr in s.parts:
        if pr.group != vault.tag or pr.kind != 'case':
            continue
        x = 2134+(pr.center[0]-vault.box[0])*20
        a, q = x-(pr.box[2]-pr.box[0])*10, x+(pr.box[2]-pr.box[0])*10
        y = 1141-pr.h*20
        g.rect((a, y, q, 1141), '#bc8553', INK, .61, 'object')
        if pr.h > 2:
            for j in range(1, 4):
                g.line([(a+(q-a)*j/4, y), (a+(q-a)*j/4, 1141)], BRONZE, .59, role='object')
                g.line([(a, y+pr.h*5*j), (q, y+pr.h*5*j)], BRONZE, .59, role='object')
        else:
            g.line([(a, y+4.1), (q, y+4.1)], BRONZE, .72, role='object')
    g.note(2057, 1200, ['重门闭位与收扇节点见 02。两端为交割箱，北面居中留出开门、搬契和转身位置。',
                       '三柜单件 3450 × 1040 × 2680，柜心距 4800。相邻两柜之间余 1350。'], 6.15, 21, INK)
    g.scale(2535, 1246, 50, 5)
    g.close()
    s = p.sites['C_BUREAU']
    g = page.panel(24, (2040, 1288, 2688, 1749), '市楼南立面　下署上鼓', '1∶50　/　南向街面')
    draw_view(g, s, s.main, 2097, 1650, 50, 'front', deck=True)
    g.t(2056, 1717, '东梯在画面右侧。鼓径 2260，鼓面正对天市南门。', 6.1, MUTED, 600, 'start')
    g.scale(2540, 1717, 50, 5)
    g.close()
    g = page.panel(25, (2040, 1761, 2688, 2222), '市楼横剖　楼板与鼓架', '1∶50　/　东西向')
    draw_view(g, s, s.main, 2125, 2112, 50, 'cross', deck=True)
    g.note(2057, 2168, ['取鼓架正投影，鼓座 3200 × 1550。楼板 22800 × 15800，顶面与登临平台同高。',
                       '上层桩位与下层分开放线。楼梯下砌实，平台下四柱承托。'], 6.05, 21)
    g.scale(2535, 2198, 50, 5)
    g.close()
    g = page.panel(26, (2040, 2234, 2688, 2695), '屠肆　沿前后院连续展开 D–D', '1∶60　/　北在左')
    s = p.sites['C_BUTCHER']
    base, x, sc = 2527, 2110, 1000/60
    tx = lambda t: x+(t-3)*sc
    g.line([(tx(1), base), (tx(31), base)], INK, .65, role='section')
    for r in s.rooms[::-1]:
        draw_view(g, s, r, tx(r.box[1]), base, 60, 'long', levels=False)
    for cy in [1, 15]:
        hatch(g, (tx(cy-.25), base-5*sc, tx(cy+.25), base), 3.1, '#c3d0c9', WALL)
    for position, label in [(7.5, '北　后宰'), (15, '院墙'), (24, '南　前铺')]:
        g.t(tx(position), base+42, label, 6.35, SEA, 700)
    hdim(g, tx(12), tx(19), base+15, 7000)
    level(g, tx(30), base-4.8*sc, '+4.800')
    level(g, tx(30), base-8.4*sc, '+8.400')
    g.note(2058, 2624, ['剖线过 X = 17 m，隔墙高 5000。交接门在 X = 32 m，避开此剖线。',
                       '厚案、售案为室内投影。西侧封墙，东侧周转，污水入瓮。'], 6.1, 22, INK)
    g.scale(2540, 2660, 60, 5)
    g.close()
    g = page.panel(27, (2040, 2707, 2688, 2954), '官量　平准台、标准器与刮尺', '1∶30　/　正投影')
    for j, (key, name) in enumerate([('C_DOU', '斗'), ('C_HU', '斛')]):
        z = p.sites[key]
        scale, cx, base = 1000/30, 2205+317*j, 2871
        desk = item(z, name+'校量场·平准台')
        obj = item(z, '标准天'+name)
        y = base-desk.h*scale
        x0, x1 = cx-desk.l*scale/2, cx+desk.l*scale/2
        hatch(g, (x0, y, x1, base), 4, '#dddcca', STONE)
        ht, lo, hi = y-obj.h*scale, cx-obj.l*scale/2, cx+obj.l*scale/2
        g.rect((lo, ht, hi, y), '#bf9856', INK, .58, 'object')
        g.rect((lo-1.1, ht, hi+1.1, ht+2.1), '#736238', INK, .45, 'object')
        for n in range(1, 6):
            g.line([(lo, ht+(y-ht)*n/6), (lo+5, ht+(y-ht)*n/6)], INK, .42, role='joinery')
        g.rect((cx+1.5*scale, y-.08*scale, cx+3.5*scale, y), BRONZE, INK, .45, 'object')
        hdim(g, x0, x1, base+12, 8000)
        hdim(g, lo, hi, ht-10, mm(obj.l))
        g.t(cx, 2777, '天'+name+'　器高 '+str(mm(obj.h))+'　·　台面 +0.460', 6, SEA, 600)
    g.t(2057, 2923, '尺度仅作器型外廓，容积不按图面推算。刮平尺取 2000 × 160 × 80。', 5.9, MUTED, 500, 'start')
    g.scale(2556, 2921, 30, 2)
    g.close()
    for i, (key, head, view, caption) in enumerate([
        ('C_LIE', '列肆　验玉台横剖与铺后存柜', 'cross', '柜高 2200，验玉台高 960，封盘置台。'),
        ('C_CAR', '车肆　北库临栈南立面', 'front', '两侧木栈外置，百货转运库南向开门。'),
        ('C_SILK', '帛度　量布厅南立面', 'front', '门净 4600，成匹布料从南坪入厅。'),
        ('C_SILK', '帛度　穿量布台横剖', 'cross', '中置量布长台。四架分列北墙，柱列不占操作面。')]):
        start = 12+i*672
        s = p.sites[key]
        g = page.panel(28+i, (start, 2966, start+660, 3320), head, '1∶80')
        draw_view(g, s, s.main, start+103, 3217, 80, view)
        g.note(start+18, 3292, [caption], 6.1, 15, MUTED)
        g.scale(start+540, 3290, 80, 6)
        g.close()


def finance_sheet(p):
    page = Sheet(p, 2, '玄坛正署与两市建筑详图', '北向交契　/　市楼当南门　/　斗斛校量　/　列肆、车肆、帛度与屠肆', 2700, 3356)
    s = p.sites['C_CAI']
    g = page.panel(1, (12, 76, 1320, 900), '玄坛正署　揭顶平面与院落轴网', 'C_CAI    /    1∶60    /    ±0.000')
    q = Plan(g, 79, 146, 60)
    draw_site(q, s)
    for pt, label in [((28, 20.8), '金鞭仪仗架'), ((36, 20.1), '赵公明公案'), ((43.4, 21), '三界行价总牌'),
                      ((19.4, 16.2), '西夹道'), ((52.5, 16.2), '东夹道')]:
        q.put(pt, label, 4.85, BRONZE, radius=29)
    g.scale(44, 882, 60, 6)
    g.t(235, 883, '朱色开弧为门扇全开位，虚轮廓为屋面投影。青线由照壁西端入堂，赤线绕堂入后库。', 5.4, MUTED, 500, 'start')
    g.t(1300, 883, '北门正对宋坊　/　南门内街东段', 6, BRICK, 600, 'end')
    g.close()
    g = page.panel(2, (1332, 76, 2028, 900), '财部正署　职司与构造索引', '独立署地　/　无星点')
    stamp(g, 1348, 115, '01', '街心至门线　13 m　·　北门距内街南缘 9 m')
    g.note(1349, 145, [
        '父基点   (−306, 654, 0) m　　　署界   72 000 × 42 000 mm　　　限高   13 000 mm',
        '由 I46 东行 54 m 到北门轴，向南入署。行价、香火折银与粮契分案，市政仍归市楼。',
        '正门 6 000 × 5 000。照壁两侧分流，交割坪在西，黑虎伏台居东。两夹门可互为绕行。'
    ], 6.15, 13.6)
    g.table(1348, 197, [90, 165, 165, 140, 102], ['位置', '房名', '占用人', '专件', '全开宽'],
            [[side, title+'司房', person, work, '3 200'] for side, title, person, work in [
                ('西北', '招宝天尊', '萧升', '验宝盘'), ('西南', '纳珍天尊', '曹宝', '纳珍匣'),
                ('东北', '招财使者', '陈九公', '折算筹盘'), ('东南', '利市仙官', '姚少司', '市契签匣')]], 20, 6.1)
    stamp(g, 1348, 317, '02', '正堂主件　/　立面 1∶20　/　L × W × H，mm')
    for xx, nm, form in [(1475, '赵公明公案', 'desk'), (1671, '金鞭仪仗架', 'rack'), (1888, '三界行价总牌', 'screen')]:
        miniature(g, xx, 514, nm, item(s, nm), 20, form)
    g.line([(1349, 570), (2010, 570)], RULE, .48, role='frame')
    stamp(g, 1348, 585, '03', '重门、账柜与伏台　/　节点 1∶20')
    miniature(g, 1452, 761, '粮契金库厚账柜', item(s, '粮契金库厚账柜'), 20, 'case')
    miniature(g, 1900, 761, '黑虎石伏台', item(s, '黑虎石伏台'), 20, 'stone')
    # 厚 540 的夹墙内界和沿内壁滑动的 120 包铁重门，正反位均有投影。
    g.rect((1558, 667, 1625, 694), '#c1d1cd', WALL, .58)
    g.rect((1795, 667, 1858, 694), '#c1d1cd', WALL, .58)
    g.rect((1625, 695, 1795, 701), 'none', BRICK, .62, 'opening', '2 1.4')
    for a, b in [(1540, 1625), (1795, 1880)]:
        g.rect((a, 695, b, 701), '#375862', INK, .58)
    hdim(g, 1625, 1795, 660, '3400')
    g.arrow((1700, 711), (1622, 711), BRICK, .6)
    g.arrow((1720, 711), (1798, 711), BRICK, .6)
    g.t(1710, 726, '包铁重门　两叶各滑 1700', 5.65, BRICK, 600)
    g.t(1710, 740, '单扇 1700 × 120 × 4100', 5.1, MUTED)
    g.note(1349, 830, ['库墙 540，扇后留 20 滑距。柜门朝北，开门不占夹道。库门关闭保留视线阻挡。',
                       '正堂柱径 440，柱础 660 × 660 × 200。梁下 4800，挂灯底 4600，切顶保留独立阴影。'], 5.95, 15)
    g.scale(1350, 881, 20, 2)
    g.close()
    for i, (left, right, first, title, view, desc) in enumerate([
            (12, 675, 95, '北立面　玄坛正堂', 'front', '面阔 24 000　·　中间柱距 6 000　·　门净 5 000 × 4 400'),
            (687, 1195, 785, 'A–A　南北纵剖', 'long', '北在左　/　进深 13 000　·　檐出 1 250　·　脊顶 +12.800'),
            (1207, 2028, 1287, 'B–B　东西横剖与陈设投影', 'cross', '西在左　/　鞭架、公案、行价总牌依次向东。蓝虚线为切顶面。')], 3):
        g = page.panel(i, (left, 912, right, 1276), title, '1∶60　/　m')
        draw_view(g, s, s.main, first, 1198, 60, view)
        g.t(left+13, 1259, desc, 5.6, INK, 500, 'start')
        g.scale(right-108, 1257.8, 60, 4)
        if i == 5:
            g.table(1822, 975, [86, 81], ['要部', '相对净高'], [['柱础顶', '200'], ['门楣下', '4 400'],
                    ['灯底', '4 600'], ['切顶线', '4 600'], ['梁下', '4 800'], ['屋脊', '12 800']], 19, 5.8)
        g.close()
    units = [
        ('C_SOUTH', '南市　井字街与八门', '两纵两横街净 6 m　·　南向市门分列市楼左右'),
        ('C_BUREAU', '市楼　市令公堂', '门净 4800 × 4200　·　面南理税课与校量'),
        ('C_BUREAU', '市楼　开闭市鼓楼', '东梯外置　·　平台 +5.400　·　卯开申闭'),
        ('STAIR', 'C–C　穿堂剖面与外梯', ''),
        ('C_DOU', '斗校量场　天斗与官秤亭', '场内露天，东侧另起秤亭　·　官秤通井街'),
        ('C_HU', '斛校量场　天斛与官秤亭', '台面 +0.460　·　刮平尺、送样案、记数案分设'),
        ('C_LIE', '列肆　金玉珠宝铺', '北列锁柜　·　中列验玉台　·　台侧留通道'),
        ('C_CAR', '车肆　百货转运场', '南口进出　·　两侧卸货后入北侧转运库'),
        ('C_NORTH', '东北市　井字街与八门', '屠肆在东北角，帛度在西南角，两处隔街'),
        ('C_SILK', '帛度　量布行', '长台 15 000 × 1 640 × 880　·　北架存匹'),
        ('C_BUTCHER', '屠肆　前铺后宰', '西侧实墙　·　前铺南入　·　收污不入街沟'),
        ('SECTION', 'D–D　两院剖面与秤亭', '')]
    for i, (k, title, caption) in enumerate(units):
        x, y = 12+507*(i % 4), 1288+473*(i//4)
        ratio = 450 if k in p.c.markets else 100
        g = page.panel(6+i, (x, y, x+495, y+461), title, f'1∶{ratio}' if k in ['STAIR', 'SECTION'] else k+f'   /   1∶{ratio}')
        if k in p.c.markets:
            z = Plan(g, x+60, y+41, ratio)
            market_diagram(z, p.sites[k])
        elif k == 'STAIR':
            z = p.sites['C_BUREAU']
            draw_view(g, z, z.main, x+45, y+193, 100, 'long', True, True)
            g.note(x+289, y+64, ['二层鼓台梁下 4800', '下层公堂梁下 4800', '承板与叠梁共 600', '东侧平台宽 3320', '上层地面 +5.400',
                                   '鼓架顶 +6.300', '鼓面直径 2260', '屋脊 +13.800'], 5.55, 15)
            stamp(g, x+16, y+237, 'C1', '东侧外梯展开　1∶50')
            a, b = x+118, y+390
            for obj in z.parts:
                if obj.kind in ('stair', 'riser') or obj.row['name'] == '鼓楼登临平台':
                    tint = '#d2d9ce' if obj.kind == 'riser' else '#b68b59'
                    g.rect((a+(19-obj.box[3])*20, b-(obj.z+obj.h)*20,
                            a+(19-obj.box[1])*20, b-obj.z*20), tint, INK, .36, 'section')
            for j in range(0, 31, 3):
                xx, yy = a+j*6, b-max(1, j)*3.6
                g.line([(xx, yy), (xx, yy-22)], BRONZE, 1.26, role='section')
            g.line([(a, b-25.6), (a+180, b-130), (a+240, b-130)], BRICK, 1.65, role='section')
            for xx in (a+188.6, a+231.4):
                g.rect((xx-3.8, b-96, xx+3.8, b), BRICK, INK, .42, 'section')
            g.line([(a-60, b), (a+240, b)], INK, .65, role='section')
            level(g, a-57, b, '±0.000', True)
            level(g, a+244, b-108, '+5.400')
            hdim(g, a, a+180, b+15, '30 × 300 = 9000')
            g.t(x+245, y+433, '30 级 × 180 高　·　上行过 65% 切层，下行低于 35% 回切', 5.55, MUTED)
        elif k == 'SECTION':
            s2 = p.sites['C_BUTCHER']
            draw_view(g, s2, s2.rooms[1], x+48, y+166, 100, 'long')
            draw_view(g, s2, s2.main, x+267, y+166, 100, 'long')
            g.t(x+93, y+204, '北 · 后宰作坊', 5.5, BRICK, 600)
            g.t(x+317, y+204, '南 · 售肉前铺', 5.5, BRICK, 600)
            g.t(x+248, y+227, '两段分开展示，院内墙轴距 7 m。连续展开见 26。', 5.4, MUTED)
            stamp(g, x+16, y+254, 'D1', '官秤亭横剖　1∶80')
            ox, oy = x+92, y+411
            for dx in (-2.65, 2.65):
                g.rect((ox+(dx-.21)*12.5, oy-60, ox+(dx+.21)*12.5, oy), BRICK, INK, .46)
            facade_roof(g, ox-2.65*12.5, ox+2.65*12.5, oy-60, oy-7.45*12.5, 12.5, False, .65, False)
            g.line([(ox-55, oy), (ox+55, oy)], INK, .65, role='section')
            g.line([(ox-23.75, oy), (ox-23.75, oy-34.5), (ox+23.75, oy-34.5), (ox+23.75, oy)],
                   BRONZE, 1.32, role='section')
            g.line([(ox+14.25, oy-34.5), (ox+14.25, oy-11.25)], BRONZE, .46, role='section')
            g.rect((ox+7.125, oy-11.25, ox+21.375, oy-9), GOLD, INK, .4, 'object')
            hdim(g, ox-33.125, ox+33.125, oy+13, '5300')
            g.table(x+196, y+296, [119, 153], ['部位', '尺寸 mm'], [['屋面平投', '6600 × 12000'], ['檐柱', 'Ø420'],
                    ['梁下 / 脊', '4800 / 7450'], ['秤架', '3800 × 720 × 2760'], ['秤盘', 'Ø1140 × 180'], ['父基点', 'C_SOUTH']], 18.5, 5.45)
        else:
            s2 = p.sites[k]
            z = Plan(g, x+59, y+68, 100)
            draw_site(z, s2, grid=True, upper=i == 2, cuts=i != 2)
            if k in ('C_DOU', 'C_HU'):
                south = p.sites['C_SOUTH']
                shift = s2.local(south.base)
                for obj in south.parts:
                    if obj.group == s2.pavilion:
                        part_shape(z, obj, shift)
                z.put((36.5, 7.7), '官秤亭', 4.95, BRICK)
            if k == 'C_SILK':
                z.put((19, 9.2), '量布台', 5, BRONZE)
        if caption:
            g.scale(x+17, y+442, ratio, 30 if ratio == 450 else 6)
            g.t(x+109, y+443, caption, 5.25, MUTED, 500, 'start')
        g.close()
    for i, (key, title, caption) in enumerate([('C_LIE', '列肆　南立面', '四组验玉位，南入'),
            ('C_CAR', '车肆　库房横剖', '库门净 5600 × 4200'), ('C_SILK', '帛度　量布纵剖', '两列台面 +0.880')]):
        g = page.panel(i+18, (12+i*676, 2707, 676+i*676, 2954), title, '1∶100　/　'+caption)
        z = p.sites[key]
        draw_view(g, z, z.main, g.x+68, 2886, 100, ['front', 'cross', 'long'][i])
        g.table(g.u-186, 2760, [76, 93], ['项目', '尺寸 mm'],
                [['面宽', mm(z.main.box[2]-z.main.box[0])], ['进深', mm(z.main.box[3]-z.main.box[1])],
                 ['门宽', mm(z.main.door.width)], ['净高', 4800], ['檐出', mm(z.main.eave)], ['屋脊', mm(z.main.ridge)]], 18.6, 5.4)
        g.scale(g.u-158, 2930, 100, 8)
        g.close()
    more_markets(page, p)
    return page.finish()


# Edge 对所有实字与所有有描边的图元测量。含剖线、轴线、引线、门弧、家具、图框。
# 所有图元均为根坐标，虚线按连续实线严格核查。空间分桶只用于加速候选对查找。
DOM_QA = r"""
document.fonts.ready.then(() => {
 const svg = document.querySelector("svg"), v=svg.viewBox.baseVal, box=[0,0,v.width,v.height];
 const errors={clips:[],overlaps:[],lines:[],empty:[],escapes:[]};
 const seen=[],segments=[],bins=new Map(),roles={};
 const contains=(b,r,t=0)=>r[0]>=b[0]-t && r[1]>=b[1]-t && r[2]<=b[2]+t && r[3]<=b[3]+t;
 const hits=(a,b)=>a[0]<b[2] && a[2]>b[0] && a[1]<b[3] && a[3]>b[1];
 function keys(r){
    const ids=[];
    for(let i=Math.floor(r[0]/30);i<=Math.floor(r[2]/30);++i)
     for(let j=Math.floor(r[1]/30);j<=Math.floor(r[3]/30);++j)ids.push(i*1000+j);
    return ids;
 }
 function strike(p,q,r,w){
   let lo=0,hi=1;
   for(let k=0;k<2;k++){
     const a=q[k]-p[k],b=r[k]-w,c=r[k+2]+w;
     if(a===0){if(p[k]<b||p[k]>c)return false;continue}
     const d=(b-p[k])/a,e=(c-p[k])/a;
     lo=Math.max(lo,Math.min(d,e)); hi=Math.min(hi,Math.max(d,e));
     if(lo>hi)return false;
   } return true;
 }
 for(let el of svg.querySelectorAll("rect,polygon,polyline,path,line,circle,ellipse")){
   let st=getComputedStyle(el),g=el.closest("[data-panel]");
   const {x,y,width,height}=el.getBBox(), e=[x,y,x+width,y+height];
   if(!contains(box,e,.002)||(g&&!contains(g.dataset.panel.split(" ").map(Number),e,.002)))
      errors.escapes.push([g?.id,el.tagName,e]);
   if(st.stroke==="none") continue;
   const thick=parseFloat(st.strokeWidth)/2, role=el.dataset.check;
   if(!role||!["rect","polyline","polygon"].includes(el.tagName))throw Error("Unchecked vector");
   const pts=el.tagName==="rect"?[[x,y],[x+width,y],[x+width,y+height],[x,y+height],[x,y]]:
       Array.from(el.points,t=>[t.x,t.y]);
   if(el.tagName==="polygon")pts.push(pts[0]);
   for(let i=1;i<pts.length;i++){
     let p=pts[i-1],q=pts[i],n=segments.length;
     const b=[Math.min(p[0],q[0])-thick,Math.min(p[1],q[1])-thick,
              Math.max(p[0],q[0])+thick,Math.max(p[1],q[1])+thick];
     segments.push([p,q,b,thick,role]);roles[role]=(roles[role]||0)+1;
     for(const k of keys(b)){if(!bins.has(k))bins.set(k,[]);bins.get(k).push(n)}
   }
 }
 for(let t of svg.querySelectorAll("text")){
   let g=t.closest("[data-panel]"),v=t.textContent;
   let b=g.dataset.panel.split(" ").map(Number);
   let {x,y,width,height}=t.getBBox(),r=[x,y,x+width,y+height];
   let st=getComputedStyle(t);
   if(!v.trim()||!t.getComputedTextLength()||t.getBoundingClientRect().height<1||
     st.visibility!=="visible"||st.display==="none"||Number(st.opacity)===0||st.fill==="none")
       errors.empty.push([g.id,v]);
   if(!contains(b,r)||!contains(box,r))errors.clips.push([g.id,v,r]);
   for(const [val,s] of seen)if(hits(s,r))errors.overlaps.push([g.id,v,val,r,s]);
   let tested=new Set();
   for(const k of keys(r))for(const i of bins.get(k)||[]){
     if(tested.has(i))continue; tested.add(i);
     const [p,q,bb,w,role]=segments[i];
     if(hits(bb,r)&&strike(p,q,r,w))errors.lines.push([g.id,v,role,p,q,r]);
   }
   seen.push([v,r]);
 }
 const info={ua:navigator.userAgent,fonts:document.fonts.status,texts:seen.length,
             segments:segments.length,roles:roles,diagnostics:{}};
 for(const [k,v] of Object.entries(errors)){info[k]=v.length;if(v.length)info.diagnostics[k]=v.slice(0,40)}
 const result=document.createElement('pre');result.id='report';
 result.textContent=JSON.stringify(info);document.body.replaceChildren(result);
});
"""


def edge_cmd(folder, page, *args):
    places = [os.getenv('EDGE_PATH'), shutil.which('msedge')]+[
        Path(os.getenv(key, '.'))/'Microsoft/Edge/Application/msedge.exe'
        for key in ['ProgramFiles(x86)', 'ProgramFiles', 'LOCALAPPDATA']]
    browser = next((str(x) for x in places if x and Path(x).is_file()), None)
    need(browser, 'EDGE', '请在本机配置 EDGE_PATH')
    command = [browser, '--headless=new', '--disable-gpu', '--no-first-run', '--disable-extensions',
               '--disable-background-networking', '--disable-sync', '--hide-scrollbars',
               '--force-device-scale-factor=1', '--user-data-dir='+str(folder/'profile'), *args, page.as_uri()]
    proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=150,
                          creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0))
    need(not proc.returncode, 'EDGE_PROCESS', proc.stderr[-500:].decode('utf8', 'replace'))
    return proc.stdout.decode('utf8', 'replace')


def edge_measure(folder, page, script, window):
    page.write_text('<!doctype html><meta charset="utf-8"><style>body{margin:0}</style><body>'+
                    script, 'utf8')
    doc = edge_cmd(folder, page, window, '--virtual-time-budget=5000', '--dump-dom')
    hit = re.search(r'<pre id="report">(.*?)</pre>', doc, re.S)
    need(hit, 'EDGE_DOM', doc[-800:])
    result = json.loads(html.unescape(hit[1]))
    need('Edg/' in result['ua'], 'EDGE_VERSION', result['ua'])
    return result


def edge_sheet(name, svg, screenshot=True):
    root = ET.fromstring(svg)
    w, h = [ceil(float(root.get(key)[:-2])*96/25.4) for key in ('width', 'height')]
    with tempfile.TemporaryDirectory(prefix='K8-TGC-Edge-') as tmp:
        folder = Path(tmp)
        source, png, page = (folder/(name+ext) for ext in ('.svg', '.png', '.html'))
        source.write_bytes(svg.encode())
        win = f'--window-size={w},{h}'
        if screenshot:
            edge_cmd(folder, source, win, '--screenshot='+str(png))
            with png.open('rb') as f:
                data = f.read(24)
            need(data[:8] == b'\x89PNG\r\n\x1a\n' and struct.unpack('>II', data[16:]) == (w, h)
                 and png.stat().st_size > 100000, 'PNG', name)
        r = edge_measure(folder, page, svg+'<script>'+DOM_QA+'</script>', win)
        need(r['fonts'] == 'loaded' and r['texts'] == len(list(root.iter(NS+'text'))) and
             r['roles']['building'] > 0 and r['segments'] > 500, 'MEASURE', name)
        r['width'], r['height'] = w, h
    need(not folder.exists() and not png.exists(), 'PNG_CLEANUP', name)
    return r


def drain_detail(g, x, y):
    # 1∶10，过门板下为开口 600 的石沟。直径按 mm 标。
    w = 100
    for j in (-1, 1):
        a, b = sorted((x+j*30, x+j*92))
        hatch(g, (a, y+12, b, y+68), 4.5, '#d5ded7', STONE)
        a, b = sorted((x+j*60, x+j*92))
        g.rect((a, y, b, y+12), '#d1c4af', BRONZE, .52, 'section')
    hatch(g, (x-30, y+52, x+30, y+68), 4, '#c4cec6', STONE)
    g.rect((x-30, y+33, x+30, y+52), WATER)
    g.line([(x-29.5, y+33), (x+29.5, y+33)], BLUE, .54, role='water')
    g.rect((x-60, y, x+60, y+12), '#c58b51', BRONZE, .62, 'section')
    g.line([(x-59, y+4), (x-28, y+5.5), (x+4, y+3.5), (x+38, y+5), (x+59, y+4)],
           '#925932', .38, role='detail')
    for xx in (-47, 47):
        g.dot(x+xx, y+6, 2, GOLD, BRONZE, .38)
    for a, b in [(-60, -30), (-30, 30), (30, 60)]:
        hdim(g, x+a, x+b, y-8, (b-a)*10)
    hdim(g, x-60, x+60, y-23, '1200')
    level(g, x+94, y, '±0.000')
    level(g, x+94, y+12, '−0.120')
    level(g, x+94, y+52, '−0.520')
    g.t(x, y+84, '盖板下净空 400　·　十字街中心投影剖位', 5.4, INK, 600)


def gutter_profile(g, x, y, site, run=77.5):
    # 同一横沟 X 递增，底坡真实。横 1:200、竖 1:10。
    x0, end = .8, .8+run
    lane = 36.6
    conv = lambda a: x+(a-x0)*5
    z = lambda a: y-100*drain_z((a, lane))
    g.poly([(x, y), (conv(end), y), (conv(end), z(end)), (x, z(x0))], '#e4efed', INK, .64, 'water')
    g.line([(x, z(x0)), (conv(end), z(end))], BLUE, 1.1, role='water')
    for board in site.bridges:
        if abs(board.center[1]-lane) > EPS:
            continue
        g.rect((conv(board.box[0]), y, conv(board.box[2]), y+board.h*100), '#c99152', BRONZE, .45)
    g.rect((conv(36), y, conv(44), y+12), '#b2bcb5', INK, .52)
    g.rect((conv(end), y, conv(end)+5.5, y+112), '#d2e2e1', BLUE, .62, 'water')
    for a, b in pairs([x0, 36, 44, end]):
        hdim(g, conv(a), conv(b), y-12, f'{num(b-a)} m')
    for a in (x0, 36, 44, end):
        g.t(conv(a)-(14 if a==end else 0), z(a)+9, f'{drain_z((a, lane)):+.3f}', 5.3, BLUE, 600)
    g.arrow((x+20, y+25), (x+142, y+25), BLUE, .72)
    g.t(x+233, y+29, '3‰　向东', 6, BLUE, 700)
    g.t(x+382, y+121, '沉砂井底 −1.120', 5.1, BLUE, 600, 'end')


def liang_sections(page, p):
    s = p.sites['C_LIANG']
    rooms = {r.tag:r for r in s.rooms}
    g = page.panel(12, (12, 1956, 855, 2326), '梁会馆　经账房、后院、议价厅至前门的连续纵剖', '1∶50　/　北在左')
    x, y = 110, 2205
    tx = lambda a: x+(a-4.5)*20
    g.line([(tx(3.8), y), (tx(32.3), y)], INK, .72, role='section')
    for section in ('ACCOUNTS', 'BARGAIN'):
        r = rooms[section]
        draw_view(g, s, r, tx(r.box[1]), y, 50, 'long', levels=False)
    for xx, ht, head in [(4.5, 4.3, 0), (31.5, 4.3, 3.7)]:
        hatch(g, (tx(xx-.2), y-ht*20, tx(xx+.2), y-head*20), 3.2, '#bbc7bc', STONE)
    for a, b in [(10.4, 17.4), (22.6, 31.5)]:
        hdim(g, tx(a), tx(b), y+15, mm(b-a))
    hdim(g, tx(4.5), tx(31.5), y+43, '27000')
    for a, name in [(8.05, '账房'), (13.9, '后院'), (20, '议价厅'), (27.05, '前院'), (31.5, '门')]:
        g.t(tx(a), 2267, name, 6.15, SEA, 600)
    for height in (0, 4.8, 7.6, 8.8):
        level(g, 717, y-20*height, f'{height:+.3f}')
    g.note(29, 2301, ['墙心 X = 57 m，院内绕厅东西侧行走。单厅见 03、04、07。'], 6, 15)
    g.scale(703, 2297, 50, 5)
    g.close()
    g = page.panel(13, (867, 1956, 1327, 2326), '会馆东院　双客舍纵剖', '1∶50')
    x = 935
    for k in ('GUEST1', 'GUEST2'):
        r = rooms[k]
        left = x+(r.box[1]-5.7)*20
        draw_view(g, s, r, left, y, 50, 'long', levels=False)
        g.t(left+48, 2253, r.name, 6.15, SEA, 600)
    g.line([(x+96, y), (x+174, y)], INK, .68, role='section')
    hdim(g, x+96, x+174, y+15, 3900)
    level(g, 1244, y-96, '+4.800')
    level(g, 1244, y-144, '+7.200')
    g.note(884, 2292, ['床榻高 540，行箧和灯台分置。两门均向南。'], 5.8, 16)
    g.close()
    g = page.panel(14, (1339, 1956, 1808, 2326), '西北井宅　北屋至院门', '1∶50')
    r = rooms['HOME06']
    x = 1390
    draw_view(g, s, r, x, y, 50, 'long', levels=False)
    g.line([(x+79, y), (x+352, y)], INK, .72, role='section')
    well = item(s, '西北宅院水井')
    a = x+(well.center[1]-r.box[1])*20
    for direction in (-1, 1):
        hatch(g, (a+direction*16-3.2, y-18.4, a+direction*16+3.2, y+15), 2.7)
    g.line([(a-12.8, y+6), (a, y+4), (a+12.8, y+6)], BLUE, .68, role='water')
    g.t(a, y-43, '院井投影', 5.8, BLUE, 600)
    level(g, x+128, y-96, '+4.800')
    level(g, x+128, y-136, '+6.800')
    gate = next(d for d in s.doors if d.name.startswith('宅06') and '北屋' not in d.name)
    dx = x+(gate.p[1]-r.box[1])*20
    lint = item(s, gate.name+'·门楣')
    hatch(g, (dx-gate.depth*10, y-20*(lint.z+lint.h), dx+gate.depth*10, y-20*lint.z), 2.2)
    g.t(dx, y-28, '院门', 5.6, BRICK, 600)
    hdim(g, a, dx, y+35, mm(gate.p[1]-well.center[1]))
    g.note(1357, 2283, ['井栏与门、北屋按坊内 Y 轴投影。井口与门心错开。', '过门板接横街北沟，井筒和雨沟分离。'], 5.8, 17)
    g.close()
    g = page.panel(15, (12, 2338, 649, 2734), '北库三列　货架与封箱纵剖', '1∶50　/　北在左')
    y = 2599
    start = 128
    tx = lambda q: start+(q-46.15)*20
    g.line([(tx(45.6), y), (tx(61.7), y)], INK, .75, role='section')
    for n in range(3):
        r = rooms['STORE'+str(n+1)]
        a, u = r.box[1], r.box[3]
        draw_view(g, s, r, tx(a), y, 50, 'long', levels=False)
        g.t(tx((a+u)/2), y+42, '北库 '+str(n+1), 5.75, SEA, 600)
        if n < 2:
            hdim(g, tx(u), tx(u+1.85), y+15, 1850)
    for value in (0, 3.8, 4.8, 7.8):
        level(g, 476, y-value*20, f'{value:+.3f}')
    g.note(29, 2680, ['两道库间墙轴距 1850，每侧扣 180，地面净 1490。各库东山墙外另留纵向搬道。',
                       '每库前口净 3200 × 3800，库内两只封箱让出门心。'], 6.1, 18)
    g.scale(519, 2705, 50, 5)
    g.close()
    g = page.panel(16, (661, 2338, 1336, 2734), '抱箱搬运　隔巷对穿与两次折行', '1∶80　/　全开门')
    zoom = (49.8, 45.9, 78.6, 73.9)
    scale = 80
    z = Plan(g, 684, 2377, scale, zoom[:2])
    # 物件按真实边界截取。全部水平或竖直，门楣、瓦顶和地坪不作为路障画入。
    for r in s.parts:
        if not intersect(r.box, zoom) or r.kind in ('leaf', 'lintel', 'roof', 'base', 'col'):
            continue
        box = tuple(f(zoom[i], r.box[i]) for i, f in enumerate([max, max, min, min]))
        z.rect(box, WALL if r.kind=='wall' else ('#d2b682' if r.kind in ('case', 'wood', 'rack') else TAN),
               STONE, .34)
    for d in s.doors:
        if not within(d.p, zoom):
            continue
        for box in open_leaves(d):
            if not intersect(box, zoom):
                continue
            x0, y0, x1, y1 = box
            z.rect((max(zoom[0], x0), max(zoom[1], y0), min(zoom[2], x1), min(zoom[3], y1)), BRICK, INK, .35)
    for b in p.cargo_path:
        z.rect(b, '#aedbcd')
    pts = next(q for name, q, *_ in s.routes if name == '隔巷卸货')
    trace(z, pts, SEA, .64, '2 1.4')
    for a, q in pts:
        z.rect((a-.6, q-.6, a+.6, q+.6), 'none', SEA, .61, 'vehicle')
    g.note(1079, 2401, ['水平包络　1200 × 1200', '高度　2100', '直角折行，分次过口。', '左邸店，右货院。', '由北库一前归位。'], 6, 23, INK)
    g.note(1079, 2547, ['青色为连续占地。', '最窄在一、二库之间。', f'单侧余量 ≥ {floor((p.cargo_worst[0]+EPS)*1000)} mm。',
                         '转向前收拢箱件。'], 6, 23, SEA)
    g.scale(1083, 2675, scale, 8)
    g.close()
    g = page.panel(17, (1348, 2338, 1808, 2734), '邸店　柜房与后院客舍纵剖', '1∶50')
    tx = lambda t: 1414+(t-46.5)*20
    for tag in ('INNROOM', 'COUNTER'):
        r = rooms[tag]
        draw_view(g, s, r, tx(r.box[1]), y, 50, 'long', levels=False)
    g.line([(tx(51.2), y), (tx(56), y)], INK, .62, role='section')
    hdim(g, tx(51.2), tx(56), y+15, 4800)
    for h in (0, 4.8, 7.2):
        level(g, 1730, y-h*20, f'{h:+.3f}')
    g.t(tx(48.85), y+47, '后院客舍', 6, SEA, 600)
    g.t(tx(58.4), y+47, '前院柜房', 6, SEA, 600)
    g.t(tx(53.6), y+47, '内院', 5.8, BRONZE, 600)
    g.note(1364, 2692, ['前院南出接坊南巷，后院客舍从柜房东侧绕入。'], 5.9, 17)
    g.close()


def liang_sheet(p):
    s = p.sites['C_LIANG']
    page = Sheet(p, 3, '梁坊全坊街巷与会馆详图', '四门十字街　/　西宅十一院　/　梁会馆、邸店与货院　/　明沟、盖沟及跨沟板', 1820, 2770)
    g = page.panel(1, (12, 76, 1122, 1195), '梁坊全坊揭顶平面　四门与宅巷', '梁坊 80 × 80 m　/　1∶80　/　±0.000')
    q = Plan(g, 77, 146, 80)
    draw_site(q, s)
    for xy, nm in [((40, 32), '北横街'), ((40, 66), '南横街'), ((11.8, 40), '往巴坊'), ((67, 40), '南北大街')]:
        q.put(xy, nm, 5.05, SEA, radius=17)
    g.scale(38, 1179, 80, 8)
    g.t(188, 1180, '西出巴坊　/　东接南北大街　/　北接北横街　/　出南门沿南横街西转至南市北门', 5.8, MUTED, 500, 'start')
    g.t(1100, 1180, '梁坊西北角 (−445, 345) m', 5.6, SEA, 600, 'end')
    g.close()
    g = page.panel(2, (1134, 76, 1808, 750), '梁会馆　坐北朝南　/　梁掌柜', 'C_LIANG　/　1∶50')
    q = Plan(g, 1203, 148, 50, s.hall_box[:2])
    q.chain([48.5, 51.6, 57, 62.4, 65.5, 70.5, 75.5], [4.5, 10.4, 17.4, 22.6, 27.8, 31.5])
    q.rect(s.hall_box, CORAL)
    draw_site(q, s, zoom=pad(s.hall_box, .28), grid=False)
    q.put((52, 12), '账柜', 4.9, BRONZE)
    q.put((60.4, 16.1), '议价长案', 5.2, BRONZE)
    q.put((67.9, 11.8), '客床', 4.85, BRONZE)
    q.put((62, 28), '侧院门', 5.1, BRICK)
    g.scale(1154, 727, 50, 4)
    g.t(1285, 728, '院心 (−383, 363, 0) m　·　东客舍间留出入通道，堂侧绕入后院。', 5.45, MUTED, 500, 'start')
    g.close()
    for i, (x, u, title, view) in enumerate([
        (1134, 1491, '议价厅南立面', 'front'), (1503, 1808, 'A–A　议价厅纵剖', 'long')], 3):
        g = page.panel(i, (x, 762, u, 1051), title, '1∶50')
        draw_view(g, s, s.main, x+42 if i == 3 else x+60, 985, 50, view)
        g.t(x+12, 1036, '明间 4800　·　梁下 4800' if i == 3 else '柱 Ø440　·　檐出 550', 5.4, MUTED, 500, 'start')
        g.close()
    g = page.panel(5, (1134, 1063, 1808, 1195), '前院交帖　/　后院核账　/　东院安客', '底心取父地标，尺寸 mm')
    rows = []
    for nm, note in [('梁掌柜议价长案', '正厅北侧受帖'), ('梁会馆商契总簿', '账房书案上'),
                     ('客舍床榻', '两室分别控顶'), ('会馆东廊凳', '靠南墙让出侧院门')]:
        a = item(s, nm)
        rows.append([a.id, nm, csv(a.row['size_mm'], ' × '), csv(a.row['local_m']), note])
    g.table(1146, 1097, [125, 123, 130, 133, 139], ['物件 ID', '名称', '尺寸', '局部 X / Y / Z m', '放置'], rows, 16.6, 5.65)
    g.close()
    g = page.panel(6, (12, 1207, 704, 1554), '东南两院　穿侧巷装卸横剖', '西至东　/　1∶60')
    # 经 y=70 同线对穿，剖门洞并向北投影两侧木栈及货箱。
    x0, y0, scale = 68, 1426, 1000/60
    X = lambda m: x0+(m-45.3)*scale
    Y = lambda z: y0-z*scale
    g.line([(X(44.5), y0), (X(79.2), y0)], INK, .7, role='section')
    for a, b in [(45.3, 59.2), (62.6, 78)]:
        for col in [a+1.6, b-1.6]:
            g.rect((X(col-.79), Y(.58), X(col+.79), y0), BRONZE, INK, .45, 'section')
            g.rect((X(col-.51), Y(1.44), X(col+.51), Y(.58)), TAN, INK, .45)
        for xx in [a, b]:
            hatch(g, (X(xx-.175), Y(4.2), X(xx+.175), Y(3.6 if xx in (59.2, 62.6) else 0)), 2.8)
    for value, title in [(52.25, '邸店前院'), (70.3, '货院')]:
        g.t(X(value), Y(3.4), title, 6.4, INK, 700)
    g.arrow((X(54.5), Y(2)), (X(66.8), Y(2)), BRICK, .88, 4)
    g.t(X(60.9), Y(5.2), '双口相对　净宽各 3600', 6.25, BRICK, 700)
    for a, b in pairs([45.3, 59.2, 62.6, 78]):
        hdim(g, X(a), X(b), y0+16, mm(b-a))
    hdim(g, X(45.3), X(78), y0+28, '32700')
    stamp(g, 29, 1251, '06a', '两口门中均在坊内 Y 70 m，轴距 3400，扣两侧半墙后巷净 3050。')
    g.note(31, 1490, ['从邸店隔巷交货，转入货院东通道。由南至北分抵三、二、一库。',
                        '门扇贴院内侧平移，巷中不堆包。货物从北库下架后沿原路交店，住客从邸店南门入。'], 5.95, 14)
    g.scale(32, 1534, 60, 6)
    g.close()
    g = page.panel(7, (716, 1207, 1272, 1554), 'B–B　议价厅横剖与柱础', '横剖 1∶50　/　节点 1∶10')
    draw_view(g, s, s.main, 765, 1466, 50, 'cross')
    x, y = 1169, 1466
    g.rect((x-22, y-150, x+22, y-20), '#ac5841', INK, .62, 'section')
    g.line([(x-22, y-128), (x-7, y-124), (x+8, y-132), (x+22, y-128)], PAPER, 3, role='detail')
    hatch(g, (x-33, y-20, x+33, y), 3.5, '#cad6cc', STONE)
    hdim(g, x-22, x+22, y-158, 'Ø440')
    hdim(g, x-33, x+33, y+13, '660')
    level(g, x+35, y-20, '+0.200')
    g.note(731, 1518, ['柱脚独立挡碰，柱身可局部透视。基础外边不侵门洞，切顶线在梁下 200。'], 5.7)
    g.close()
    g = page.panel(8, (1284, 1207, 1808, 1554), '宅院水井与街沟分开', '井栏 1∶20　/　北库 1∶80')
    x, y = 1386, 1344
    for i in (-1, 1):
        a = x+i*40
        hatch(g, (a-8, y-46, a+8, y+76), 3.5, '#c6d3cb', STONE)
    g.line([(x-79, y), (x-48, y)], INK, .7)
    g.line([(x+48, y), (x+79, y)], INK, .7)
    g.line([(x-32, y+62), (x-16, y+58), (x, y+66), (x+16, y+58), (x+32, y+62)], BLUE, .65)
    hdim(g, x-32, x+32, y-55, '1280')
    hdim(g, x-48, x+48, y-69, '1920')
    g.t(x, y+93, '宅 06　井栏高 920', 5.65, INK, 600)
    store = next(r for r in s.rooms if r.tag == 'STORE1')
    draw_view(g, s, store, 1550, 1416, 80, 'front')
    g.note(1302, 1487, ['井筒下部断开，井深不据此图。井口单设井栏，退在宅门内。',
                         '货院三列北库同构，门朝南。柜架进深 860，封箱位不阻开门。'], 5.85, 14)
    g.close()
    g = page.panel(9, (12, 1566, 607, 1944), '十字街断面　明沟及宅门木板', '街宽 1∶20　/　节点 1∶10')
    xx, yy = 283, 1671
    for i in [-1, 1]:
        cx = xx+i*170
        g.rect((cx-15, yy, cx+15, yy+26), WATER, BLUE, .45, 'water')
        g.line([(cx-15, yy+1), (cx-15, yy+26), (cx+15, yy+26), (cx+15, yy+1)], STONE, 2, role='section')
    g.line([(xx-155, yy), (xx+155, yy)], INK, .76, role='section')
    for a, b in pairs([-185, -155, 155, 185]):
        hdim(g, xx+a, xx+b, yy-11, (b-a)*20)
    hdim(g, xx-170, xx+170, yy-26, '沟心距 6800')
    g.rect((xx-49, yy-5.5, xx+49, yy), '#cfb27c', BRONZE, .46)
    g.t(xx, yy+16, '街面净 6200　·　坊门净 6000　·　左右沟各 600', 5.6, INK, 600)
    drain_detail(g, 164, 1795)
    g.note(327, 1755, ['跨沟木板　2800 × 1200 × 120', '两侧各搭 300，顶与街面齐平。', '廊道、踏板及箅面都保留脚下碰撞。',
                        '图中 −0.520 为 X + Y = 80 m 处沟底。', '宅院门槛外不堆货。交叉口改暗盖。'], 5.65, 18)
    g.scale(34, 1921, 10, 1)
    g.close()
    g = page.panel(10, (619, 1566, 1205, 1944), '北侧横沟纵剖　西高东低', '横 1∶200　/　竖 1∶10')
    gutter_profile(g, 700, 1693, s)
    g.t(636, 1616, '坊内 Y = 36.6 m　·　沟底按 X、Y 正向各落 3‰，交点同底。', 6, INK, 600, 'start')
    g.note(636, 1853, ['蓝色为沟槽下缘。X 36–44 m 设暗盖，宅门与会馆门前保留可翻检木板。',
                       '两横沟往东，两纵沟往南，末端各入沉砂井。溢流量和清掏周期须另做水力核算。',
                       '只验几何落差、交点和承搭。北库装卸、井口汲水与清沟分别占位。'], 5.72, 15)
    g.close()
    g = page.panel(11, (1217, 1566, 1808, 1944), '过沟板放样表', '十处　/　坊内西北角为零　/　m')
    names = ['宅 04', '宅 05', '井宅 06', '梁会馆', '横巷', '曲巷', '宅 11', '街口西南', '街口东南', '邸店货院侧巷']
    rows = []
    for name, part in zip(names, s.bridges):
        rows.append([part.id, name, csv(part.center), str(part.row['yaw_deg'])+'°', csv(s.world(part.center))])
    g.table(1232, 1612, [128, 106, 109, 66, 150], ['单件 ID', '所接', '坊内 X / Y', '偏航', '世界 X / Y'], rows, 23.2, 6)
    g.note(1233, 1892, ['世界 Z −0.120 m 为板底。不得重复叠加坊原点或流式层偏移。',
                        '从北横街进坊后，先到西宅横巷与会馆后院外墙，再到东西横街。'], 5.65, 15)
    g.close()
    liang_sections(page, p)
    return page.finish()


def bars_detail(g, x, y, ratio, door):
    """两扇铁栅正面，闭合宽和全开宽同值。"""
    scale = 1000/ratio
    w, h = scale*door.width, scale*door.high
    t = x+w/2
    g.rect((x-1.5, y-h-2, x+w+1.5, y), '#f7ede1', INK, .62, 'detail')
    for a in [x, t]:
        g.rect((a, y-h, a+w/2, y), 'none', STONE, 1.5, 'detail')
        for i in range(1, 6):
            xx = a+i*w/12
            g.line([(xx, y-h), (xx, y)], INK, .043*scale, role='detail')
        for v in (.14, .52, .86):
            yy = y-h*v
            g.rect((a, yy-1.7, a+w/2, yy+1.7), STONE, INK, .34, 'detail')
    g.rect((t-5, y-h*.52-4, t+5, y-h*.52+4), BRONZE, INK, .52, 'detail')
    g.dot(t, y-h*.52, 1.45, GOLD, INK, .25, 'detail')
    hdim(g, x, x+w, y+14, mm(door.width))
    level(g, x+w+5, y-h, '+3.200')


def route_inset(g, p, x, y, ratio=800):
    c = p.c
    z = Plan(g, x, y, ratio, (-610, 19))
    for k, fill in [('C_PRISON', TAN), ('C_COURT', PALE)]:
        site = p.sites[k]
        z.poly([site.world(v) for v in site.outline], fill, INK, .78)
    z.rect(c.rect('C_PIER'), '#ded2b9', BRONZE, .56)
    z.rect(c.rect('C_NG'), '#d1d9d2', INK, .66)
    for pts in [p.jailspur, p.lawspur, p.suitspur, [(-441, 24), (-441, 48), (-114, 48)],
                [c.xy('I12'), c.xy('C_NG')]]:
        z.line(pts, ROAD, 5*z.s, role='street')
    for run, col in [(p.sweeps[3].path, BRICK), ([c.xy('C_NG')]+p.suitspur, SEA)]:
        trace(z, run, col, 1.2, None)
    for pt, lab, col in [((-538, 85), '贯索监院', INK), ((-360, 35), '北埠', BRONZE),
                          ((-215, 92), '天纪官署', INK), ((-518, 42), '牢户', BRICK),
                          ((-291, 96), '西门', BRICK), ((-212, 146), '署门', SEA),
                          ((-388, 148), '天市北门', SEA)]:
        z.put(pt, lab, 5.65, col, radius=24)
    return z


def justice_facades(page, p):
    prison, court = [p.sites[k] for k in ('C_PRISON', 'C_COURT')]
    g = page.panel(17, (12, 3296, 652, 3700), '贯索北牢户　北立面', '临沿河路　/　1∶50')
    portal_elevation(g, prison, prison.doors[0], '北牢户门楼', 202, 3605, 50)
    g.table(396, 3356, [98, 139], ['部位', '控制尺寸'], [
        ['狱垣高', '8000'], ['屋面平投', '12000 × 6100'], ['门槛标高', '+2.000 m'],
        ['门楣下', '+7.300 m'], ['垣顶', '+10.000 m'], ['屋脊', '+13.500 m'],
        ['墙口', '6640'], ['通行净宽', '6400']], 25, 6.2)
    g.note(31, 3667, ['仅此一户。墙口宽含两侧停扇，开扇扫掠见 001 / 21。'], 6, 16, INK)
    g.scale(514, 3665, 50, 5)
    g.close()
    g = page.panel(18, (664, 3296, 1304, 3700), '贯索外院　收押房南立面', '1∶60')
    room = next(r for r in prison.rooms if r.tag == 'INTAKE')
    draw_view(g, prison, room, 767, 3595, 60, 'front')
    g.note(683, 3667, ['外院东侧，门朝南。西侧狱吏房隔院相对。'], 6, 16, INK)
    g.scale(1170, 3665, 60, 6)
    g.close()
    g = page.panel(19, (1316, 3296, 1956, 3700), '天纪两道外门　分列立面', '1∶60')
    for j, (key, title, x) in enumerate([('西提审门', '西门　/　入西舍候讯', 1458),
                                         ('南署门', '南署门　/　至辞曹受诉', 1770)]):
        portal_elevation(g, court, court.doors[j], key, x, 3580, 60)
        g.t(x, 3633, title, 6.35, SEA, 700)
    g.note(1335, 3667, ['标高均为世界 Z。两门的通行方向不同，见 09 门轴线。'], 6, 16)
    g.scale(1822, 3665, 60, 6)
    g.close()
    g = page.panel(20, (1968, 3296, 2608, 3700), '东北连廊　垂直廊轴横剖', '1∶40')
    cap = item(court, '东北连廊顶')
    x, y, sc = 2120, 3589, 25
    gap = p.link_clear
    t = (gap+.6)*sc/2
    g.line([(x-97, y), (x+97, y)], INK, .66, role='section')
    hatch(g, (x-87, y+.1, x+87, y+6), 4, '#dbd8c9', STONE)
    for a in [x-t, x+t]:
        g.rect((a-.30*sc, y-5, a+.30*sc, y), '#b5bfb1', WALL, .58, 'section')
        g.rect((a-.19*sc, y-cap.z*sc, a+.19*sc, y-5), BRICK, WALL, .47, 'section')
    facade_roof(g, x-t, x+t, y-cap.z*sc, y-(cap.z+cap.h)*sc, sc, False, (cap.w-gap-.6)/2, False)
    hdim(g, x-gap*sc/2, x+gap*sc/2, y+19, f'净 ≥ {floor(gap*1000)}')
    hdim(g, x-cap.w*sc/2, x+cap.w*sc/2, y+34, mm(cap.w))
    level(g, x+97, y-cap.z*sc, '+5.800')
    level(g, x+97, y-(cap.z+cap.h)*sc, '+8.250')
    g.table(2300, 3360, [117, 165], ['控制处', '定尺'], [
        ['屋面平投', csv(cap.row['size_mm'][:2], ' × ')], ['廊轴偏航', num(cap.row['yaw_deg'], 6)+'°'],
        ['两侧柱数', '各 5 根'], ['方柱础', '600 × 600 × 200'], ['柱径', '380'],
        ['两端墙口', '5600 × 4400'], ['廊内梁下', '4800'], ['柱础净距', '≥ '+str(floor(gap*1000))]], 25, 6.05)
    g.note(1986, 3667, ['柱础随斜廊偏航。量取两边实物内缘沿法向的最小投影间隔。'], 6, 16)
    g.scale(2477, 3665, 40, 4)
    g.close()
    for i, (s, title, a, b, desc) in enumerate([
        (prison, '外院　狱吏房与药房', 'OFFICE', 'PHARM', '两侧分房办事。药案在药房内，供药经收押院转交。'),
        (court, '西院　西舍候讯房', 'WAIT', None, '从天纪西门进院向北。由西舍南门出，东行穿便门。'),
        (court, '前院　辞曹受诉堂', 'SUIT', None, '朝南收状，递状台在北。受诉后向西回前院中轴。'),
        (court, '东南独院　格式院与西门', 'CODES', None, '院门和屋门均西开，分两重收卷。正本柜靠东墙。')]):
        x = 12+i*652
        g = page.panel(21+i, (x, 3712, x+640, 4082), title, '1∶60')
        r = next(t for t in s.rooms if t.tag == a)
        if b:
            r2 = next(t for t in s.rooms if t.tag == b)
            draw_view(g, s, r, x+49, 3970, 60, 'long')
            draw_view(g, s, r2, x+334, 3970, 60, 'cross')
            g.t(x+119, 4009, r.name+'　纵剖', 5.9, SEA, 600)
            g.t(x+460, 4009, r2.name+'　横剖', 5.9, SEA, 600)
        else:
            draw_view(g, s, r, x+66, 3970, 60, 'cross')
            g.table(x+443, 3798, [78, 98], ['部位', '定尺 mm'], [
                ['面宽 X', mm(r.box[2]-r.box[0])], ['进深 Y', mm(r.box[3]-r.box[1])],
                ['门向', CN[r.side]], ['门宽', mm(r.door.width)], ['门高', mm(r.door.high)],
                ['梁下', mm(r.clear)], ['脊相对高', mm(r.ridge)]], 23, 6.1)
            g.t(x+66+(r.box[2]-r.box[0])*1000/120, 4016, r.name+'　东西横剖', 6.05, SEA, 600)
        g.note(x+19, 4053, [desc], 6.05, 16, INK)
        g.scale(x+504, 4050, 60, 5)
        g.close()


def justice_sheet(p):
    page = Sheet(p, 4, '贯索监院与天纪官署施工详图', '九星围垣　/　一户两监二十八室　/　西门提审、南门受诉　/　东北连廊与格式院', 2620, 4118)
    s = p.sites['C_PRISON']
    g = page.panel(1, (12, 76, 1756, 1352), '贯索监院　唯一北牢户　/　两监分院揭顶平面', 'C_PRISON　/　1∶80　/　地面 +2.000')
    q = Plan(g, 80, 146, 80)
    draw_site(q, s)
    for i, (a, b) in enumerate(s.stars, 1):
        q.put((a, b), '索'+str(i), 4.8, BRONZE, radius=30)
    for pt, txt in [((65, 30.7), '分押'), ((65.5, 76), '中隔纵墙'), ((49.7, 76.6), '南排七间单人牢'),
                    ((111.8, 70), '东排五间单人牢')]:
        q.put(pt, txt, 5.55, BRICK, radius=35)
    g.scale(41, 1336, 80, 10)
    g.t(208, 1337, '九处垣符沿狱垣展开。青、赤两线同入外院，经各院门分开。两道病室门均向本监前院。', 6, MUTED, 500, 'start')
    g.t(1733, 1337, '北牢户（−531, 46.5, 2）m　/　西接男监，东接女监', 6, BRICK, 600, 'end')
    g.close()
    g = page.panel(2, (1768, 76, 2608, 762), '分押复尺　/　每室两扇栅、一处链环', 'M 男监 15　/　F 女监 13')
    rows = []
    for sex, area, typ, room in p.cells:
        rows.append([room.tag, sex+area+'院', {'大': '大通牢', '病': '病囚室', '单': '单人牢', '普': '普通牢'}[typ],
                     csv(s.world(room.door.p)), CN[room.side], mm(room.door.width),
                     csv([mm(room.box[i+2]-room.box[i]) for i in (0, 1)], ' × '),
                     str(sum(r.kind == 'bed' and r.group == room.tag for r in s.parts))])
    g.table(1781, 116, [73, 90, 102, 186, 74, 80, 144, 64],
            ['室号', '所在', '室型', '栅门中心 X / Y　m', '门向', '净宽', '轴面 × 进深', '石榻'], rows, 20.2, 6.3)
    for i, (text, color) in enumerate([('大通牢 3', CORAL), ('普通牢 11', GREEN), ('病囚室 2', WATER), ('单人牢 12', MAUVE)]):
        a = 1785+i*170
        g.rect((a, 724, a+13, 737), color, STONE, .58)
        g.t(a+19, 730.5, text, 6.2, INK, 600, 'start')
    g.t(2591, 731, '不指定要犯所在室', 5.9, BRICK, 600, 'end')
    g.close()
    g = page.panel(3, (1768, 774, 2608, 1082), 'A–A　北牢户与收押门道', '门道 1∶50　/　栅扇 1∶20')
    gate_section(g, 1840, 1027, 6.4, 5.3, 50, '北牢户　/　门枢内收', VAN, 1.1)
    bars_detail(g, 2099, 1027, 20, p.cells[8][3].door)
    g.t(2135, 1050, 'M09 单人牢栅门', 5.7, INK, 600)
    g.table(2250, 824, [145, 184], ['校核部位', '定尺 mm'], [
        ['狱垣厚 / 高', '1100 / 8000'], ['门洞净宽 × 高', '6400 × 5300'],
        ['实扇宽 × 厚', '3260 × 120'], ['囚车宽 × 高', '2400 × 3450'],
        ['男监后院门', '净宽 3800，Y 100 m'], ['女监后院门', '净宽 3800，Y 96 m'],
        ['纵墙厚 / 高', '800 / 6800'], ['前后隔墙厚 / 高', '640 / 5400']], 23, 6.2)
    g.close()
    g = page.panel(4, (1768, 1094, 2608, 1352), '监舍构件　/　锚环、石榻与医案', '榻案 1∶20　/　链环 1∶5')
    hook, couch, desk = [next(r for r in s.parts if r.group == 'M06' and r.row['name'].endswith(nm))
                         for nm in ('链环', '石榻01', '医案')]
    miniature(g, 1851, 1254, '锁灵链环', hook, 5, 'chain')
    miniature(g, 2034, 1254, '石榻', couch, 20, 'stone')
    miniature(g, 2237, 1254, '病囚医案', desk, 20)
    g.note(2378, 1152, ['环底高 820，中心高 1000。', '石榻贴长墙，中央留行走带。', '医案设于两间病囚室北侧。',
                        '病室的门向各自前院。', '栅门侧收，门闭阻挡视线。', '监内各院墙顶分别封实。'], 6, 23)
    g.t(1790, 1325, '床数是施工陈设量。女监大通牢纵向排床，男监两间大通牢横向排床。', 5.9, MUTED, 500, 'start')
    g.close()
    for i, (idx, title, caption, view) in enumerate([
            (0, 'B–B　男监前院大通牢', '东西剖　·　前院两间同构，门向东', 'cross'),
            (10, 'C–C　南排单人牢 M11', '南北剖　·　栅门在北，石榻靠南', 'long'),
            (5, '病囚室 M06　朝向西院', '东西剖　·　医案、寝榻与栅门', 'cross'),
            (15, '女监前院大通牢 F01', '南北剖　·　门向西，沿长边分置', 'long')], 5):
        a = 12+(i-5)*652
        g = page.panel(i, (a, 1364, a+640, 1701), title, '1∶50　/　+2.000')
        r = p.cells[idx][3]
        draw_view(g, s, r, a+53, 1615, 50, view)
        g.note(a+15, 1659, [caption, '净高 4800　/　栅高 3200　/　石榻面相对地坪 +480'], 6, 17, INK)
        if i in (6, 7):
            width = r.box[2]-r.box[0]
            q = Plan(g, a+380, 1430, 50, r.box[:2])
            q.chain([r.box[0], r.box[2]], [r.box[1], r.box[3]], False, False)
            q.rect(r.box, r.tint)
            for pr in s.parts:
                if pr.group == r.tag and pr.kind not in ('leaf', 'bars'):
                    part_shape(q, pr)
            draw_door(q, r.door)
            g.t(a+380+width*10, 1609, r.tag+'　栅门全开平面', 5.9, BRICK, 600)
        g.scale(a+474, 1670, 50, 5)
        g.close()
    s = p.sites['C_COURT']
    g = page.panel(9, (12, 1713, 2050, 2857), '天纪官署　前院、正院、西院与东院揭顶平面', 'C_COURT　/　1∶80　/　地面 +1.000')
    q = Plan(g, 79, 1786, 80)
    draw_site(q, s)
    for pos, text in [((14, 41), '提审交接'), ((57, 29.7), '主审'), ((73, 60), '辞曹受诉'),
                      ((121, 15.8), '通案牍库'), ((139, 44.9), '天条正本柜')]:
        q.put(pos, text, 5.5, BRONZE, radius=36)
    g.scale(36, 2841, 80, 10)
    g.t(215, 2842, '赤线　北埠提审　/　青线　署门受诉　/　蓝线　录事送卷　　各门关闭时分院保留实体墙，切顶不能穿透格式院。', 6.15, INK, 500, 'start')
    g.t(2028, 2842, '西门（−280.5, 103, 1）m　·　南署门（−224, 134.5, 1）m', 5.8, SEA, 600, 'end')
    g.close()
    g = page.panel(10, (2062, 1713, 2608, 2100), '两署联系与九星走向', '接道 1∶1000')
    route_inset(g, p, 2083, 1770, 1000)
    g.t(2086, 1935, '贯索北户沿河过埠折南入西门。受诉人从天市北门外东转。', 5.8, MUTED, 500, 'start')
    g.line([(2078, 1956), (2592, 1956)], RULE, .45, role='frame')
    pts = [(2100, 2044), (2164, 2037), (2204, 2036), (2228, 2046), (2234, 2014),
           (2296, 2020), (2432, 1977), (2513, 1989), (2530, 1968)]
    for a, b in pairs(pts):
        f = 5.25/dist(a, b)
        g.line([lerp(a, b, f), lerp(a, b, 1-f)], BRONZE, 1.05)
    for j, a in enumerate(pts):
        g.dot(*a, 5.25, GOLD, BRONZE, .67)
        g.t(a[0], a[1], j+1, 4.5, INK, 600)
    g.t(2086, 2075, '天纪九星　西段平列，东段折向东北。只示星序，不作房舍坐标。', 5.7, BRONZE, 600, 'start')
    g.close()
    g = page.panel(11, (2062, 2112, 2608, 2475), '天纪西门与南署门　门道横断', '1∶50')
    gate_section(g, 2110, 2320, 6.4, 5.2, 50, '西门　提审', VAN, .95)
    gate_section(g, 2380, 2320, 5.6, 4.6, 50, '署门　受诉', None, .95)
    g.note(2084, 2382, ['西门直抵西舍。过西院东墙便门，经西庑南侧空隙折向法厅。',
                        '署门内先到前院。往东为辞曹，往北穿内门才到正院。',
                        '院内地坪同高。两条引坡均在院墙以外，分开候审与递状。'], 6.15, 21, INK)
    g.close()
    g = page.panel(12, (2062, 2487, 2608, 2857), '东院廊门与文书分流', '1∶80　/　相对净高 4800')
    g.table(2076, 2534, [140, 124, 112, 141], ['部位', '门心方向', '净宽 mm', '净高 mm'],
            [[r.name, CN[r.side], mm(r.width), mm(r.high)] for r in s.doors if
               r.name in ('西院便门', '前院内门', '连廊西口', '连廊东口', '格式院西门', '录事厅·门', '东北案牍库·包铁重门')], 21, 6.1)
    g.note(2081, 2735, ['廊轴东行 21 m、北折 11.5 m。长约 23.94 m。',
                        f'柱础沿廊向旋转，扣两侧各 300，实测净宽 ≥ {floor(p.link_clear*1000)} mm。',
                        '东口往北至库，折向南面到录事厅前。格式院另走西门。',
                        '槐在法厅前，竹植录事厅前后。树冠可隐，墙面保持封闭。'], 6, 23)
    g.close()
    for i, (left, right, x, name, title, view, ratio, caption) in enumerate([
            (12, 800, 78, 'LAW', '法厅南立面', 'front', 60, '明间 6600　·　净开 5200 × 4400　·　两柱础各向外退 300'),
            (812, 1240, 865, 'LAW', 'D–D　法厅南北纵剖', 'long', 60, '厅柱 Ø440　·　檐出 1350　·　梁下 +5.800 m'),
            (1252, 1920, 1305, 'LAW', 'E–E　法厅东西横剖', 'cross', 60, '正中公案　/　东西书记案　/　墙封口留影'),
            (1932, 2608, 1993, 'CLERK', '录事厅与案牍库剖面', 'long', 80, '录事厅前后植竹。库门独立关闭，档案不随厅堂显隐。')], 13):
        g = page.panel(i, (left, 2869, right, 3284), title, f'1∶{ratio}　/　地面 +1.000')
        r = next(v for v in s.rooms if v.tag == name)
        draw_view(g, s, r, x, 3190, ratio, view)
        if i == 16:
            r = next(v for v in s.rooms if v.tag == 'ARCHIVE')
            draw_view(g, s, r, 2314, 3190, ratio, 'long')
            g.t(2085, 2983, '录事厅　进深 16 000', 6.2, SEA, 600)
            g.t(2364, 2983, '案牍库　进深 8 000', 6.2, SEA, 600)
        g.t(left+13, 3262, caption, 5.7, INK, 500, 'start')
        g.scale(right-123, 3261, ratio, 4)
        g.close()
    justice_facades(page, p)
    return page.finish()


# 001 的总平面、闭市路网、放样模组与交通分图。
def child(plan, site):
    return Plan(plan.g, *plan.at(site.base), plan.ratio)


def street(plan, path, width, fill=ROAD):
    # 铺面是有宽度的面，转角用同半宽的接头圆。标高由同一条三维中心线计算。
    for a, b in pairs(path):
        theta = atan2(b[1]-a[1], b[0]-a[0])
        plan.poly(oriented(lerp(a, b, .5)[:2], dist(a[:2], b[:2]), width, theta), fill)
    for pt in path[1:-1]:
        plan.dot(pt, width/2, fill, None)


def ward_plot(plan, s, name, detail=False):
    g = plan.g
    side = '西' if name in s.c.city['tower_order']['西'] else '东'
    fill = GREEN if side == '西' else PALE
    road = '#f8e0a5' if detail else '#fff5d9'
    plan.rect((0, 0, s.l, s.w), fill)
    if name == '梁':
        for a, b in [(2, 34.6), (45.4, 78)]:
            for y, v in [(2, 34.6), (45.4, 78)]:
                plan.rect((a, y, b, v), '#f6f0e3', '#978569', .36)
        plan.rect(s.hall_box, CORAL, BRICK, .74)
        plan.rect((51.6, 17.4, 62.4, 22.6), BRICK)
        for d in s.doors[:4]:
            plan.line([d.shift(-3), d.shift(3)], SEA, .62)
        plan.put((40, 40), '梁坊', 7.4, BRICK, radius=15)
        plan.put((62, 26.8), '会馆', 4.4, BRICK, radius=9)
        return
    doors = {d.side: d for d in s.doors if d.tag == 'WARD'}
    ax, ay = s.ax, s.ay
    if 'N' in doors:
        street(plan, [(ax, 0), (ax, s.w)], 6, road)
    first = 0 if 'W' in doors else ax
    last = s.l if 'E' in doors else ax
    street(plan, [(first, ay), (last, ay)], 6, road)
    # 模组里院块只示组合边界；留出的支巷朝本坊主街。
    for side_index, (x, u) in enumerate(((2.5, ax-4.8), (ax+4.8, s.l-2.5))):
        big = len(doors) == 3 and (('W' not in doors and side_index == 0) or ('E' not in doors and side_index == 1))
        for y, v in ([(2.5, s.w-2.5)] if big else [(2.5, ay-5), (ay+5, s.w-2.5)]):
            home = x <= s.hall_x <= u and y < ay
            plan.rect((x, y, u, v), '#f7f6ed', '#8ba198', .34)
            if home:
                if big:
                    plan.rect((x+3, v-16, u-3, v-5), fill, '#96a9a2', .4)
                continue
            if len(doors) == 2:
                for q, r in [(x+2, (x+u)/2-1.5), ((x+u)/2+1.5, u-2)]:
                    plan.rect((q, y+3, r, y+8), '#a4b8aa')
                    plan.rect((q, y+9, q+3.2, v-4), '#b4c6b7')
            else:
                plan.rect((x+2, y+3, u-2, y+8), '#a4b8aa')
                plan.rect((x+2, y+10, x+6, v-4), '#b4c6b7')
                plan.rect((u-6, y+10, u-2, v-4), '#b4c6b7')
            if detail:
                plan.put(((x+u)/2, (y+v)*.5+2), '宅院' if len(doors) != 2 else '排宅', 5.1, MUTED,
                         (x, y, u, v))
    plan.rect(s.rooms[0].box, CORAL)
    for item1 in s.parts:
        if item1.kind not in ('leaf', 'bars'):
            part_shape(plan, item1, compact=not detail)
    for d in s.doors:
        draw_door(plan, d, compact=not detail)
    if not detail:
        plan.put((ax, ay), name+'坊', 6.6, SEA, radius=20)
        plan.put((s.hall_x, 24), name+'会馆', 3.8, BRONZE, radius=11)
    else:
        plan.put((s.hall_x, 25), name+'会馆', 6.2, BRICK, radius=22)
        for d in doors.values():
            a, b = FACE[d.side]
            plan.put((d.p[0]-a*7, d.p[1]-b*7), CN[d.side]+'门', 5, BRONZE, radius=15)
        plan.chain([0, ax, s.l], [0, ay, s.w], outer=False, total=False)
        if 'N' in doors:
            hdim(g, plan.X(ax-3), plan.X(ax+3), plan.Y(s.w)+12, '6000', 4.1)
        else:
            plan.put((ax, ay), '街净 6000', 5.2, BRONZE)


def region(g, p):
    c = p.c
    z = Plan(g, 76, 170, 750, (-1060, -160))
    w1 = c.data['water_systems']['W1']['nodes']
    # 岸外水带只作对岸定位。C 不取西渡跳板或北埠航槽的几何所有权。
    nw, se = c.tiles
    need(nw[0] == se[0] and nw[3] == se[1], 'TILES', c.tiles)
    poly = [nw[:2], (nw[2], nw[1]), nw[2:], (se[2], se[1]), se[2:], (se[0], se[3])]
    z.poly(poly, '#f4f2e8', '#62858c', .68, 'boundary', '4 2')
    for i in range(-1000, -59, 100):
        for r, t in ([(-160, 72), (713, 760)] if i <= -750 else [(-160 if i <= -500 else 24, 760)]):
            z.line([(i, r), (i, t)], '#c0d0cb', .3, '1 2', 'grid')
        g.t(z.X(i), z.Y(760)+12, str(i), 4.6, MUTED)
    for i in range(-100, 751, 100):
        z.line([(-740 if 72 < i < 713 else -1060, i), (-500 if i < 24 else -60, i)], '#c0d0cb', .3, '1 2', 'grid')
        g.t(z.X(-1060)-12, z.Y(i), str(i), 4.6, MUTED)
    wnames = ['H01', 'FERRY', 'PLUNGE', 'SPLIT', 'H02', 'TURN', 'PIER', 'TJ']
    for a, b in pairs(wnames):
        u, v = c.xy(a), c.xy(b)
        if b == 'TJ':
            v = (-60, 0)
        ang = atan2(v[1]-u[1], v[0]-u[0])
        wa, wb = w1[a]['width_m']/2, w1[b]['width_m']/2
        z.poly([(pt[0]+i*d*sin(ang), pt[1]-i*d*cos(ang))
                for pt, d, i in [(u, wa, -1), (u, wa, 1), (v, wb, 1), (v, wb, -1)]], WATER)
        if a != 'H01':
            z.dot(u, wa, WATER, None)
        if dist(u, v) > 70:
            g.arrow(z.at(lerp(u, v, .28)), z.at(lerp(u, v, .52)), BLUE, .75, 4)
    z.put((-760, -193), '天河　东流', 7.5, BLUE, radius=30)
    z.put((-153, -1), '天河　往天津', 7.4, BLUE, radius=26)
    z.put((-372, -92), 'TG-B　接天津与北埠栈桥', 9, MUTED, radius=82)
    z.put((-615, -139), 'TG-C　西渡南岸', 6.1, SEA, radius=35)
    for name in ['GRAIN', 'MARKET', 'NORTH_C', 'CITY_PASS', 'CITY_GATE', 'INNER', 'CITY_AXIS', 'MONEY']:
        coords = [a[:2] for a in c.route(name) if any(within(a, b) for b in c.tiles) or name == 'NORTH_C']
        if name == 'NORTH_C':
            coords = [c.xy(a) for a in c.routes[name]['points'][:-1]]
        if len(coords) > 1:
            street(z, coords, c.routes[name]['width_m'], '#e4c083')
            if name not in ('CITY_AXIS', 'INNER'):
                z.line(coords, '#a57536', .45, '3 2', 'street')
    for pp in (p.jailspur, p.lawspur, p.suitspur):
        street(z, [a[:2] for a in pp], 4 if pp == p.suitspur else 6, '#e4c083')
    for a, b in p.aisles:
        street(z, [a, b], 8 if a[1] in [340, 430, 620] and a[1] == b[1] or a[0] == b[0] == -360 else 6)
    for a, b in p.lanes.values():
        street(z, [a, b], 6, ROAD)
    for a, b in p.streets:
        street(z, [a, b], 6, '#f3c893')
    for k in ('C_PRISON', 'C_COURT'):
        s = p.sites[k]
        q = child(z, s)
        q.poly(s.outline, '#e7ede4', INK, .85)
        for r in s.rooms:
            q.rect(r.box, r.tint, '#8b8271', .35)
        for d in ([s.doors[0]] if k == 'C_PRISON' else s.doors[:2]):
            q.line([d.shift(-d.width/2), d.shift(d.width/2)], BRICK, 2, role='opening')
    street(z, [a[:2] for a in c.route('BERTH')], c.routes['BERTH']['width_m'], '#c2b391')
    for k in ['C_NG', 'C_SG', 'C_WG', 'C_PIER', 'PIER_NECK']:
        s = p.sites[k]
        q = child(z, s)
        for item1 in s.parts:
            if item1.kind not in ('leaf', 'bars'):
                part_shape(q, item1, compact=True)
        for d in s.doors:
            draw_door(q, d, True)
    s = p.sites['RAMPART']
    q = child(z, s)
    for part in s.parts:
        part_shape(q, part, compact=True)
    for name, (s, _) in p.ward_info.items():
        ward_plot(child(z, s), s, name)
        tower = p.sites[ward_key(c, name)]
        q = child(z, tower)
        for a in tower.parts:
            part_shape(q, a, compact=True)
        # 塔心是垣楼定位，署地不用此符号。
        q.dot((5, 5), 2.65, GOLD, BRONZE, .6)
    for k in c.markets:
        s = p.sites[k]
        market_diagram(child(z, s), s)
    z.rect(c.rect('C_CAI'), '#f2ceae', BRICK, 1.05)
    money = p.sites['C_CAI']
    door = money.doors[0]
    z.line([money.world(door.shift(delta*door.width/2)) for delta in (-1, 1)], PAPER, 1.85, role='opening')
    z.put(c.xy('C_CAI'), '玄坛正署', 7.5, BRICK, c.rect('C_CAI'))
    for k in PORTS:
        a, b, d, *_ = p.faces[k][0]
        z.line([tuple(v/1000 for v in point[:2]) for point in [b, d]], BLUE, 1.32, role='interface')
        pt = z.at(c.xy(k))
        g.rect(pad((*pt, *pt), 2.5), PAPER, BLUE, .75, 'interface')
    for k, offset in {'I09': (12, -8), 'I10': (18, -9), 'I11': (12, -9), 'I12': (12, -4),
                      'I13': (14, -8), 'I14': (13, 8), 'I21': (-14, -8), 'I46': (-14, -8),
                      'I50': (-14, -8), 'I52': (13, -9)}.items():
        x, y = c.xy(k)
        z.put((x+offset[0], y+offset[1]), k, 6.1, BLUE, radius=18)
    for side, ns in c.city['tower_order'].items():
        for i, name in enumerate(ns, 1):
            key = ward_key(c, name)
            x, y = c.xy(key)
            dx, dy = (-22 if side == '西' else 21), 0
            if i < 3:
                dx, dy = 0, 13
            if i >= 10 or name == '晋':
                dx, dy = (8, -10) if name == '晋' else (0, -11)
            if name == '赵':
                dx, dy = 20, -9
            if name == '梁':
                dy = 5
            z.put((x+dx, y+dy), name+'楼', 5.8, BRONZE, radius=23)
    # 街名放在真实净带中；主街名竖排。坐标网格不跨入用地数字。
    for x, y, txt in [(-484, 340, '北横街'), (-310, 430, '南横街'), (-238, 620, '南门内街')]:
        z.put((x, y), txt, 5.35, BRONZE, (x-46, y-4.5, x+46, y+4.5), minsize=3.55)
    for j, lab in enumerate('南北大街'):
        z.put((-360, 365+j*9), lab, 5.2, BRONZE, (-364, 361+j*9, -356, 369+j*9))
    labels = [((-449, 681), '天市南门', 7.2), ((-378, 129), '天市北门', 6.7), ((-680, 320), '西门', 6.1),
              ((-524, 25), '贯索监院', 6.5), ((-209, 60), '天纪官署', 6.4), ((-396, 56), '北埠驳岸', 6.25),
              ((-185, 39), '北墙外沿河路', 6.3), ((-778, -111), '沿河路', 6.2), ((-1022, -96), '胃宿仓道', 6.1),
              ((-713, 123), '西渡往西门', 6.1), ((-207, 727), '市道接南天门', 6.4)]
    for pt, txt, size in labels:
        z.put(pt, txt, size, INK, radius=29)
    z.put((-450, 450), '南市', 6.4, BRICK, (-524, 436, -490, 446))
    z.put((-270, 175), '东北市', 6.4, BRICK, (-296, 166, -244, 185))
    g.scale(42, 1441, 750, 150)
    g.t(311, 1442, '世界米网格 100 m　·　方符为接口，金心为垣楼。界外水道和 I10–I11 为衔接示意。', 6.1, MUTED, 500, 'start')
    g.t(1464, 1442, '原点　L_TG_TianShi  (−360, 340, 0) m', 6.45, SEA, 600, 'end')
    return z


def tower_register(g, p):
    c = p.c
    g.rect((91, 476, 491, 1332), PAPER, '#8aa3a0', .56, 'frame')
    stamp(g, 105, 493, '01a', '二十二楼　自南门向北读　/　世界 m')
    rows = []
    for i, (west, east) in enumerate(zip(c.city['tower_order']['西'], c.city['tower_order']['东']), 1):
        rows.append([f'{i:02}', west, csv(c.xy('C_W'+str(i))), east, csv(c.xy('C_E'+str(i)))])
    g.table(105, 525, [36, 56, 113, 57, 108], ['次', '西垣', 'X / Y', '东垣', 'X / Y'], rows, 19.8, 6)
    g.note(105, 790, ['坊名承垣楼，坊址随街网。天市南门轴 X −450 正对市楼。', '南北大街轴 X −360。玄坛另立于内街南侧，不占星位。'],
           5.65, 14, INK)
    stamp(g, 105, 846, '01b', '东海楼与东巷　/　横剖 1∶80')
    X, Y = 294, 1065
    sc = 12.5
    g.line([(X-185, Y), (X+145, Y)], INK, .72, role='section')
    # 街心 X −90，楼心 X −84。西侧台脚 −86.500，街东缘 −87。
    cut_a = X+3.5*sc
    cut_b = X+10.7*sc
    hatch(g, (cut_a, Y-3.6*sc, cut_b, Y), 3.8, '#d8d7c7', STONE)
    for xx in [X+4.3*sc, X+9.4*sc]:
        g.rect((xx-.23*sc, Y-8.4*sc, xx+.23*sc, Y-3.6*sc), BRICK, INK, .54)
    facade_roof(g, X+2*sc, X+10*sc, Y-8.4*sc, Y-12.8*sc, sc, True, .95)
    g.rect((X-3*sc, Y-1.35, X+3*sc, Y), GOLD)
    g.line([(X, Y-72), (X, Y)], BLUE, .48, '3 1.5', 'axis')
    g.rect((X-13.66*sc, Y-5.65*sc, X-13*sc, Y), STONE, INK, .58, 'section')
    hdim(g, X-3*sc, X+3*sc, Y+15, '6000')
    level(g, X+11*sc, Y-8.4*sc, '+8.400')
    g.t(X-10.6*sc, Y-41, '燕坊东墙', 6.3, SEA, 600)
    g.t(X-20, Y-88, '东巷', 6.3, BLUE, 600)
    g.note(105, 1111, ['东海楼心 X −84 不动，台脚收进 2200 mm。', '巷东缘至台脚还余 500 mm，悬檐下净 8400 mm。'], 6, 16)
    g.line([(107, 1150), (475, 1150)], RULE, .48, role='frame')
    for i, (lab, tone, edge) in enumerate([('西十一坊', GREEN, SEA), ('东十一坊', PALE, SEA),
                                          ('两市与九肆', TAN, BRONZE), ('主街及接道', ROAD, BRONZE),
                                          ('司法与狱政', '#e7ede4', INK), ('玄坛署界', '#f2ceae', BRICK)]):
        x, y = 108+187*(i % 2), 1170+28*(i//2)
        g.rect((x, y, x+18, y+11), tone, edge, .6)
        g.t(x+27, y+5.5, lab, 6.25, INK, 500, 'start')
    g.note(105, 1276, ['图索引　02 闭市　03 接面　04 纵坡　05–08 坊模组',
                       '09 北埠　10–15 门洞与双向扫掠　16–18 坡折与复尺'], 5.75, 17, SEA)


def closed_plot(g, p):
    c = p.c
    z = Plan(g, g.x+50, g.y+39, 1125, (-670, 14))
    for k, v in c.wards.items():
        z.rect(v['rect_m'], GREEN if k in c.city['tower_order']['西'] else PALE, '#8ea59b', .32)
    for k in c.markets:
        z.rect(c.rect(k), CORAL, BRICK, .86)
        s = p.sites[k]
        for d in s.doors:
            x, y = z.at(s.world(d.p))
            for sign in (-1, 1):
                g.line([(x-2.5, y-2.5*sign), (x+2.5, y+2.5*sign)], BRICK, .8, role='opening')
        z.put(c.xy(k), c.land[k]['name']+'　八门闭', 8, BRICK, c.rect(k))
    z.rect(c.rect('C_CAI'), TAN, BRICK, .68)
    z.rect(c.rect('C_PIER'), '#d8e6e6', BLUE, .56)
    for a, b in p.public:
        z.line([a, b], SEA, .86, role='street')
    for (name, side), (a, b) in p.lanes.items():
        main = p.best_gate[name][1] == side
        z.dot(a, 2.25 if main else 1.55, GOLD if main else PAPER, SEA, .42)
    # 将由 Dijkstra 求得的完整路径标亮，拒绝用穿市直线替代。
    last = c.xy('I12')
    path = [last]
    while last in p.prev:
        last = p.prev[last]
        path.append(last)
    z.line(path, BLUE, 1.7, role='street')
    for k, v in c.wards.items():
        x, y = center(v['rect_m'])
        z.put((x, y-6), k+'坊', 6.2, INK, v['rect_m'])
        dd, side = p.best_gate[k]
        z.put((x, y+7), CN[side]+' '+num(dd), 5, SEA, v['rect_m'])
    for pos, string in [(c.xy('C_CAI'), '玄坛正署'), ((-406, 59), '北埠 I12'), ((-472, 683), '南门'),
                        ((-386, 135), '北门'), ((-661, 320), '西门')]:
        z.put(pos, string, 5.95, BRICK, radius=21)
    g.t(g.x+17, g.v-51, '金心为本坊最近门，空心为其余可达门。坊名下附方向及最短米数。', 5.65, MUTED, 500, 'start')
    g.t(g.x+17, g.v-30, f'闭市　{len(p.best_gate)} 坊 / {len(p.lanes)} 坊门　　署至北埠 {num(p.closed[c.xy("I12")])} m　　最远首门 {num(max(p.best_gate.values())[0])} m',
        6.3, SEA, 700, 'start')
    g.scale(g.u-124, g.v-31, 1125, 100)


def profiles(g, x, y, points, ratio_x, ratio_z, labels, tick=14):
    # 曲线横坐标是累计平距，纵坐标为同一世界 Z。
    xs = [x]
    for a, b in pairs(points):
        xs.append(xs[-1]+dist(a[:2], b[:2])*1000/ratio_x)
    pts = [(xx, y-q[2]*1000/ratio_z) for xx, q in zip(xs, points)]
    g.poly(pts+[(pts[-1][0], y+5), (x, y+5)], '#dce8df')
    g.line(pts, SEA, .92, role='profile')
    for i, (a, b) in enumerate(pts):
        g.line([(a, b), (a, y+6)], STONE, .35, '1.5 1', 'profile')
        g.dot(a, b, 1.48, GOLD, INK, .34, 'profile')
        if labels[i]:
            g.place(a, b-10, f'{points[i][2]:+.3f}', 4.7, SEA, 600, radius=tick)
            g.place(a, y+15, labels[i], 4.85, INK, 600, radius=tick+5)
    for i, (a, b) in enumerate(pairs(points)):
        if (abs(a[2]-b[2]) > EPS and xs[i+1]-xs[i] > 34):
            g.place((xs[i]+xs[i+1])/2, (pts[i][1]+pts[i+1][1])/2-14,
                    f'{tilt(a,b):+.3f}%', 4.75, BRONZE, 600, radius=16)
    return pts


def port_register(g, p):
    rows = []
    for k, (face, samples) in p.faces.items():
        r = p.c.ports[k]
        rows.append([k, r['name'], csv(r['world_m']), csv([r['width_m'], r['clear_m']], ' × '),
                     f'{max(abs(t) for *_,t in samples):.3f}%', '0'])
    g.table(g.x+12, g.y+44, [53, 151, 156, 97, 80, 73], ['端面', '名称', '世界 X / Y / Z', '净宽 × 高', '实坡', '差 mm'],
            rows, 20.5, 5.9)
    g.note(g.x+15, g.v-42, ['I09 步行接渡。I10 至 I11 经 TG-B。I21 接胃仓山道，仅验接面。',
                             '两端中心、路缘和洞顶均按整数毫米还原。端角与坡折坐标见手册。'], 5.55, 15)


def pier_detail(g, p):
    s = p.sites['C_PIER']
    z = Plan(g, g.x+76, g.y+89, 200)
    # 只画 B 区栈桥端段和交界，淡青带为邻层范围，绝不把河缘拉成直线。
    z.rect((0, -9, 92, -3), FAINT)
    z.rect((0, 18, 92, 24), ROAD)
    z.rect((42, -9, 50, -3), '#c2b391', STONE, .48)
    neck = p.sites['PIER_NECK']
    part_shape(z, neck.parts[0], s.local(neck.base))
    z.put((21, -6.1), 'TG-B 岸带　/　水线见总图', 5.15, SEA, (2, -9, 39, -3.1))
    for v in s.parts:
        part_shape(z, v)
    z.line([(46, -8.5), (46, 23)], BLUE, .62, '3 1.5', 'axis')
    z.line([(42, -3), (50, -3)], BRICK, 1.25, role='interface')
    z.line([(0, 18), (92, 18)], BRONZE, .55, role='street')
    z.line([(0, 24), (92, 24)], BRONZE, .55, role='street')
    z.put((54.5, -5.3), 'I12', 5.1, BRICK, radius=12)
    z.put((17, 5), '系缆石', 5, BRONZE, radius=15)
    z.put((34, 8), '船税案', 5, BRONZE, radius=12)
    z.put((73, 7), '分货台', 5, BRONZE, radius=13)
    z.put((75, 21), '沿河路 6000', 5.25, BRONZE, radius=17)
    hdim(g, z.X(0), z.X(92), z.Y(24)+14, '92000')
    # 驳岸台与栈桥分属两层。栈桥止在 I12，三米接段由 C 接手。
    g.t(g.x+15, g.y+257, '驳岸交接　/　栈桥止于 I12，南接 3000 至台北缘。靠泊设备不压中央 8000 通路。', 5.8, INK, 500, 'start')
    mark = p.c.data['water_systems']['W1']['nodes']['PIER']
    g.t(g.x+15, g.y+277, f'面顶 ±0.000，铺石厚 480。北埠航口常水 {mark["world_m"][2]:.3f}、汛水 {mark["flood_m"]:.3f}，均为 W1 节点值。', 5.8, MUTED, 500, 'start')
    g.scale(g.x+19, g.y+321, 200, 20)
    g.t(g.u-12, g.y+323, 'C_PIER　/　92 × 18 m　/　底心 (−360, 36, 0)', 5.55, SEA, 600, 'end')


def turn_detail(g, run, pt, p, ratio, caption):
    # 在纸幅允许范围内选取连续姿态，保留转弯的全部最不利角点与两端直段。
    model = run.vehicle
    s = 1000/ratio
    x, y = pt
    z = Plan(g, g.x+g.w/2, g.y+174, ratio, pt)
    area = (x-154/s, y-134/s, x+154/s, y+134/s)
    axis = pad(area, -model.reach()-.8)
    poses = [v for v in run.poses if within(v[:2], axis)]
    need(poses and any(v[3] for v in poses) and
         all(b[4]-a[4] <= .05+EPS for a, b in pairs(poses)), 'TURN_PLOT', (run.name, pt))
    blocks = [(w['rect_m'], GREEN) for w in p.c.wards.values()]+[
        (p.c.rect(k), TAN) for k in p.c.markets]+[(p.c.rect('C_PIER'), WATER)]
    for b, color in blocks:
        if intersect(area, b):
            part = tuple(f(area[i], b[i]) for i, f in enumerate([max, max, min, min]))
            z.rect(part, color, STONE, .47)
    for k in ['C_PRISON', 'C_COURT']:
        site = p.sites[k]
        for r in site.parts:
            if r.kind != 'outer':
                continue
            a, b = [site.world(lerp(r.poly[i], r.poly[3-i], .5)) for i in (0, 1)]
            hit = cut(a, b, area)
            if hit:
                z.line([lerp(a, b, t) for t in hit], STONE, r.w*s, role='building')
        for b in open_leaves(site.doors[0]):
            box = (*site.world(b[:2]), *site.world(b[2:]))
            if intersect(area, box):
                z.rect(tuple(f(area[i], box[i]) for i, f in enumerate([max, max, min, min])), BRICK, INK, .36, 'opening')
    def side(pts, radius):
        return [(a-radius*sin(h), b+radius*cos(h)) for a, b, h, *_ in pts]
    chosen = poses[::4]+[poses[-1]]
    inner, outer = side(chosen, run.half), side(chosen, -run.half)
    z.poly(inner+outer[::-1], '#eedfc1')
    z.line(inner, BRONZE, .7, role='kerb')
    z.line(outer, BRONZE, .7, role='kerb')
    # 正反各描出车角轨迹，按原始 50 mm 采样复核。实测余量取连续补偿后的下界。
    for direction, color in [(-1, '#a4c8bb'), (1, '#edb99f')]:
        step = 7
        for a, b, h, *_ in poses[::step]+[poses[-1]]:
            z.poly(model.envelope((a, b, h+(pi if direction == -1 else 0))), color)
    for direction, color in [(-1, SEA), (1, BRICK)]:
        for k in (1, 2):
            z.line([model.envelope((a, b, h+(pi if direction == -1 else 0)))[k] for a, b, h, *_ in chosen],
                   color, .48, role='sweep')
    z.line([v[:2] for v in chosen], BLUE, .58, '2.4 1.6', 'axis')
    arcs = [v for v in poses if v[3]]
    for i in (.11, .5, .9):
        a, b, h = arcs[int(len(arcs)*i)][:3]
        z.poly(model.envelope((a, b, h)), 'none', INK, .62, 'vehicle')
        g.arrow(z.at((a, b)), z.at((a+cos(h)*1.62, b+sin(h)*1.62)), INK, .6, 2.6, 'vehicle')
    for key in ('I46', 'I14'):
        if not within(p.c.xy(key), area):
            continue
        xx, yy = z.at(p.c.xy(key))
        g.rect((xx-1.5, yy-1.5, xx+1.5, yy+1.5), BLUE)
    g.t(g.x+12, g.y+328, caption, 5.55, INK, 600, 'start')
    g.t(g.x+12, g.y+347, f'{model.name}　R{model.radius}　/　核验带宽 {num(run.half*2)} m　/　路缘余 ≥ {down(run.results[0]["surface"])} m',
        5.25, MUTED, 500, 'start')
    g.scale(g.x+18, g.y+374, ratio, 10)
    g.t(g.u-13, g.y+375, '朱　去程　　青　返程', 5.5, SEA, 600, 'end')


def city_sheet(p):
    c = p.c
    page = Sheet(p, 1, '天市垣总控平面与北埠沿河路', '二十二坊与两市　/　十处接面　/　闭市通达　/　三类唐坊与双向车行扫掠', 2160, 3078)
    g = page.panel(1, (12, 76, 1484, 1460), '天市垣放样总图　西渡、北埠、司法双院与两垣星楼', '1∶750　/　网格 100 m　/　平原 ±0.000')
    region(g, p)
    tower_register(g, p)
    g.close()
    g = page.panel(2, (1496, 76, 2148, 806), '闭市核查　十六市门全闭', '1∶1125　/　从玄坛北门出发')
    closed_plot(g, p)
    g.close()
    g = page.panel(3, (1496, 818, 2148, 1146), '十处接口　中心与有效断面', 'C 侧交付　/　m')
    port_register(g, p)
    g.close()
    g = page.panel(4, (1496, 1158, 2148, 1460), '西渡沿河路与仓道纵坡', '折展平距　/　高程 m')
    course = c.route('NORTH_C')
    line = course[:6]+[c.point('I13')]
    profiles(g, 1533, 1281, line, 1800, 40, ['I09', '南岔', '西路岔', 'I10', 'I11', '', 'I13'], 22)
    g.note(1512, 1324, ['沿河路　横 1∶1800　竖 1∶40。I10–I11 过 TG-B，落至 ±0 后接北埠、天津。'], 5.6, 14, INK)
    profiles(g, 1535, 1417, c.route('GRAIN')[-2:], 600, 380, ['I21', '南岔'], 18)
    g.note(1790, 1378, ['仓道　横 1∶600　竖 1∶380。', 'I21 至南岔降 21 m，卸坡后接沿河路。', '坡限 18%。此段不套市内货车通行结论。'], 5.65, 18)
    g.close()
    for i, (name, label, qty, desc) in enumerate([('秦', '四门十字街', '十坊', '纵横两街分四院，门外接公共坊巷。'),
            ('河间', '两门横街', '八坊', '两端开门，排宅分巷，不加南北门。'),
            ('周', '丁字街　东开', '周、蜀', '大院置西，南北通贯，横街向东。'),
            ('九河', '丁字街　西开', '九河、吴越', '大院置东，横街西出。与周坊镜向。')], 5):
        a = 12+(i-5)*371
        g = page.panel(i, (a, 1472, a+359, 1834), name+'坊　'+label, qty+'　/　1∶320')
        s = p.ward_info[name][0]
        ward_plot(Plan(g, a+63, 1531, 320), s, name, True)
        g.t(a+14, 1817, desc, 5.65, MUTED, 500, 'start')
        g.scale(a+263, 1816, 320, 16)
        g.close()
    g = page.panel(9, (1496, 1472, 2148, 1834), '北埠驳岸　接栈桥与沿河路', 'C_PIER　/　1∶200')
    pier_detail(g, p)
    g.close()
    g = page.panel(10, (12, 1846, 358, 2244), '城门全开通车横断', '1∶80')
    gate_section(g, 105, 2008, 8, 7, 80, '南门　货车 + 俯仰 450', FREIGHT, .95)
    gate_section(g, 105, 2189, 8, 6.5, 80, '北门　囚车 + 俯仰 450', VAN, .95)
    g.close()
    turns = [(0, (-445, 626), '南门内街折东', '南市南墙在北，先过南门再折东。'),
             (0, (-366, 613), 'I46 折向北门', '沿南市东墙北上，带宽 8 m。'),
             (1, (-354, 54), '北埠东折', '北门出城转沿河路，北侧为分货台。'),
             (3, (-441, 38.5), '沿河路反弯', '两弯切点间直段 3 m，轴线向东。'),
             (3, (-301, 97), '西舍前转向', '从北埠以东折南，车头转东入西门。')]
    for i, (j, pt, title, caption) in enumerate(turns, 11):
        x = 370+358*(i-11)
        g = page.panel(i, (x, 1846, x+346, 2244), title, '1∶180')
        turn_detail(g, p.sweeps[j], pt, p, 180, caption)
        g.close()
    g = page.panel(16, (12, 2256, 805, 2634), '押解与受诉　墙外接坡', '横 1∶400　/　竖 1∶30')
    profiles(g, 54, 2405, p.jailspur[1:], 400, 30, ['北牢户', '西弯', '坡首', '坡脚', '东弯', '沿河路'], 19)
    g.note(428, 2315, ['牢户出门至西弯先平行，东行 52 m 降至沿河路。',
                       '折向北埠，沿河路不得候车。西门支线平直段升 1 m。',
                       '车队分时过埠。双向分别校验，未按多车并排放行。'], 5.75, 19, INK)
    profiles(g, 54, 2556, p.lawspur[:-1], 400, 30, ['北岔', '坡脚', '坡顶', '西折', '西门'], 19)
    profiles(g, 329, 2556, p.suitspur, 400, 30, ['北门外', '坡脚', '坡顶', '', '南署门'], 21)
    g.t(33, 2602, '西门支路　/　提审', 5.85, BRICK, 600, 'start')
    g.t(329, 2602, '南门支路　/　辞曹受诉', 5.85, SEA, 600, 'start')
    g.close()
    g = page.panel(17, (817, 2256, 1598, 2634), '双向车驾扫掠复核　/　保守余量', '每向步长 ≤ 50 mm　/　m')
    rows = []
    for run in p.sweeps:
        for r in run.results:
            rows.append([run.name, '去' if r['direction'] == 1 else '返', len(run.poses),
                         down(r['surface']), down(r['lateral']), down(r['top']), r['item']])
    g.table(832, 2302, [182, 64, 96, 89, 88, 85, 145], ['路径', '方向', '姿态数', '路缘余', '障碍余', '顶余', '最近障碍'], rows, 20.9, 6.1)
    g.note(835, 2547, ['货车前 4.60、后 2.60、宽 2.60、高 3.65，R12。囚车前 3.70、后 2.10、宽 2.40、高 3.45，R8。',
                        '含前导与车辕。总控车 9 × 3.2 × 4.8，R12 只核 8 m 轴道直达北埠，6 m 等宽弯道余量不足。',
                        '路缘余按全程最窄带统一保守计，顶余另扣俯仰 0.45 m。号位、最不利姿态与反证见手册。'], 5.85, 20)
    g.close()
    g = page.panel(18, (1610, 2256, 2148, 2634), '接面剖位与北埠岸台纵剖', '1∶100　/　北在左')
    x, y = 1672, 2413
    g.rect((x, y, x+30, y+4.8), '#d6cab8', STONE, .42, 'section')
    hatch(g, (x+30, y, x+210, y+4.8), 4, '#dcd5bf', STONE)
    g.rect((x+30, y+4.8, x+210, y+27), '#e5d6ba', BRONZE, .45, 'section')
    g.line([(x+210, y), (x+270, y)], INK, .7, role='section')
    for a, b in [(0, 30), (30, 210), (210, 270)]:
        hdim(g, x+a, x+b, y-14, (b-a)*100)
    for value, txt in [(0, 'I12'), (120, '北埠装卸面'), (240, '沿河路')]:
        g.t(x+value, y+39, txt, 5.4, SEA, 600)
    level(g, x+280, y, '±0.000')
    g.t(x, y-54, '栈桥南端', 5.5, INK, 600)
    g.t(x+119, y-54, '石面厚 480', 5.5, INK, 600)
    g.t(x+240, y-54, '车道净高 6500', 5.5, INK, 600)
    g.line([(x+210, y-65), (x+270, y-65)], BLUE, .55, '3 2', 'level')
    g.note(1627, 2501, ['水面由 TG-B 维护。岸台顶与 I12 同高，不在岸台下加穿墙捷径。',
                        '两市闭门后从街心入埠，不经过市楼、列肆或财署院墙。',
                        '转弯图绘两向车角和三组车身，截取最靠近弯心的路段。',
                        '未计水文流量、车队会车、战斗推挤或动态遮挡。'], 5.8, 22, MUTED)
    g.scale(1632, 2610, 100, 8)
    g.close()
    final_sweeps(page, p)
    return page.finish()


def portal_sweep(g, p, run, key):
    """截全开门墩、叶厚与道路，平面截取车辆换向后同一次轴心过槛的两个轮廓。"""
    s = p.sites[key]
    d, car = s.doors[0], run.vehicle
    pos = s.world(d.p)
    x, y = g.x+g.w/2, g.y+157
    z = Plan(g, x, y, 70, d.p)
    xx, yy = d.p
    frame = (xx-12.8, yy-8, xx+12.8, yy+8)
    side = d.side in 'NS'
    norm = 8 if side else 12.8
    lane = run.half
    z.poly([d.shift(i*lane, j*norm) for i, j in [(-1, -1), (1, -1), (1, 1), (-1, 1)]], ROAD)
    for sign in (-1, 1):
        z.line([d.shift(sign*lane, j*norm) for j in (-1, 1)], BRONZE, .5, '3 1.6', 'kerb')
    for r in s.parts:
        if r.kind not in ('outer', 'wall') or not intersect(r.box, frame):
            continue
        if r.row['yaw_deg'] % 90 == 0:
            z.rect(tuple(f(frame[i], r.box[i]) for i, f in enumerate((max, max, min, min))), WALL, INK, .5)
        else:
            a, b = [lerp(r.poly[i], r.poly[3-i], .5) for i in (0, 1)]
            hit = cut(a, b, pad(frame, -r.w/2))
            if hit:
                z.line([lerp(a, b, j) for j in hit], WALL, z.s*r.w, role='building')
    draw_door(z, d)
    pose = min(run.poses, key=lambda q: dist(q[:2], pos))
    need(dist(pose[:2], pos) <= .025+EPS and not pose[3], 'STRAIGHT_DOOR', d.name)
    a, b = s.local(pose[:2])
    ang = pose[2]
    for sign, color in ((1, BRICK), (-1, SEA)):
        val = ang+(pi if sign == -1 else 0)
        shape = car.envelope((a, b, val))
        z.poly(shape, '#fff5da' if sign == 1 else 'none', color, .86, 'vehicle', '3 1.6' if sign < 0 else None)
        nose = (a+car.front*cos(val), b+car.front*sin(val))
        z.line([(a, b), nose], color, .48, role='vehicle')
        g.arrow(z.at((a, b)), z.at((a+2.5*cos(val), b+2.5*sin(val))), color, .85, 4, 'vehicle')
        t = d.shift(sign*car.width/2, 0)
        u = d.shift(sign*d.width/2, 0)
        z.line([t, u], BLUE, .52, role='dimension')
        for start, end in [(t, u), (u, t)]:
            g.arrow(z.at(lerp(start, end, .35)), z.at(start), BLUE, .45, 2.2, 'dimension')
    z.dot((a, b), .12, INK)
    q = x-d.width/2*z.s
    w = x+d.width/2*z.s
    for left, right in pairs([q, x-car.width*z.s/2, x+car.width*z.s/2, w]):
        hdim(g, left, right, g.y+290, mm((right-left)/z.s), 4.85)
    if not side:
        g.t(g.x+16, g.y+290, '移出横断', 5.1, MUTED, 600, 'start')
    _, lat, sky = next(k for k in run.limits if k[0] == d.name)
    g.t(g.x+16, g.y+315, f'槛心　{csv((*pos, s.z0))} m　/　净宽 {mm(d.width)}　/　净高 {mm(d.high)}', 5.75, INK, 600, 'start')
    g.t(g.x+16, g.y+338, f'{car.name}调头分验　/　扣连续误差后侧余 ≥ {down(lat)} m　/　顶余 ≥ {down(sky)} m', 5.5, MUTED, 500, 'start')
    g.scale(g.x+20, g.y+369, 70, 7)
    g.t(g.u-16, g.y+371, '朱　去程　　青　返程　　蓝　侧隙', 5.55, SEA, 600, 'end')


def final_sweeps(page, p):
    for i, (k, j) in enumerate([('C_SG', 0), ('C_NG', 0), ('C_PRISON', 2), ('C_COURT', 3)]):
        x = 12+430*i
        title = p.sites[k].doors[0].name+'　门槛双向扫掠'
        g = page.panel(19+i, (x, 2646, x+418, 3042), title, '开足 90°　/　1∶70')
        portal_sweep(g, p, p.sweeps[j], k)
        g.close()
    g = page.panel(23, (1732, 2646, 2148, 3042), '市道转入南门中轴　I14', '1∶180')
    turn_detail(g, p.sweeps[0], p.c.xy('I14'), p, 180, '路桩在两直线交点，行车轴沿切弧过弯。')
    g.close()


# --------------------------------- 交付与归档 --------------------------------
SHEETS = {
    'TG-C-001': (city_sheet, '天市垣总控平面与北埠沿河路', '城坊 1∶750，唐坊 1∶320，门槛 1∶70'),
    'TG-C-002': (finance_sheet, '玄坛正署与两市建筑详图', '玄坛 1∶60，铺场 1∶80 至 1∶100'),
    'TG-C-003': (liang_sheet, '梁坊全坊街巷与会馆详图', '全坊 1∶80，会馆 1∶50，沟板 1∶10'),
    'TG-C-004': (justice_sheet, '贯索监院与天纪官署施工详图', '双院 1∶80，牢户 1∶50，栅扇 1∶20')
}


def serialize_parts(p):
    buf = '[\n'+',\n'.join('  '+json.dumps(r, ensure_ascii=False, allow_nan=False) for r in p.rows)+'\n]\n'
    parsed = json.loads(buf, object_pairs_hook=unique)
    need(parsed == p.rows, 'JSON_ROUNDTRIP', len(parsed))
    check_rows(p, parsed)
    return buf


def render_all(p):
    result = {k: fn(p) for k, (fn, *_unused) in SHEETS.items()}
    need(p.drawn == {row['id'] for row in p.rows}, 'SVG_IDS', len(p.drawn))
    for name, svg in result.items():
        root = ET.fromstring(svg)
        w, h = [float(root.get(k)[:-2]) for k in ('width', 'height')]
        need(root.findtext(NS+'title') == name+'　'+SHEETS[name][1] and
             list(map(float, root.get('viewBox').split())) == [0, 0, w, h], 'SHEET_NAME', name)
        need(all(g.get('data-ref') in p.drawn for g in root.iter() if 'data-ref' in g.attrib),
             'DANGLING_REF', name)
    return result


def publish(path, data, check):
    body = data.encode()
    if path.exists() and path.read_bytes().replace(b'\r\n', b'\n') == body:
        return
    need(not check, 'OUTDATED', str(path))
    need(not path.is_symlink(), 'SYMLINK', str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(body)
    need(path.read_bytes() == body, 'WRITE', str(path))


def digest(source):
    return hashlib.sha256(source.encode()).hexdigest()


def audit_sheets(svgs):
    reports = {}
    for name, svg in svgs.items():
        r = edge_sheet(name, svg)
        need(not r['diagnostics'], 'EDGE_QA', (name, r['diagnostics']))
        reports[name] = {k: r[k] for k in ('width', 'height', 'texts', 'segments', 'clips', 'overlaps',
                                             'lines', 'empty', 'escapes')}
        print(f'PASS Edge {name} | {r["width"]}×{r["height"]} | 文 {r["texts"]} / 线段 {r["segments"]} | '
              f'clips={r["clips"]}, overlaps={r["overlaps"]}, lines={r["lines"]}, '
              f'empty={r["empty"]}, escapes={r["escapes"]} | PNG 已清', flush=True)
    return reports


def audit_key(svgs):
    # 仅对图面与量测算法均未变的生成件复用上次实测。--edge 始终重跑本机 Edge。
    return digest(DOM_QA+'\n'+'\n'.join(digest(s) for s in svgs.values()))


def check_control(p):
    """按原脚本只读接口交叉检查，不运行会写总图的入口。"""
    path = ROOT/'技术参考/天宫总控校验.py'
    obj = p.c.targets['objects']
    call = subprocess.run([sys.executable, '-B', '-X', 'utf8', str(path), '--check', '--objects', str(obj)],
                          cwd=ROOT, capture_output=True, timeout=200, encoding='utf8', errors='replace',
                          env={**os.environ, 'PYTHONIOENCODING':'utf8'},
                          creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0))
    result = call.stdout
    neg = re.search(r'负向反例按预期被拒\s+(\d+)\s*/\s*(\d+)', result)
    need(call.returncode == 0 and f'PASS 清册 {len(p.rows)}' in result and neg and neg[1] == neg[2],
         'MASTER_CHECK', (call.stderr[-650:], result[-380:]))
    print(f'PASS 总控只读交叉验算 | 清册 {len(p.rows)} | 总控反例 {neg[1]}/{neg[2]}')
    return {'cases':int(neg[1]), 'master':digest(path.read_text('utf8')), 'items':digest(obj.read_text('utf8'))}


def prev_report(path, svgs, p):
    if not path.is_file():
        return None
    match = re.search(r'^<!-- TG-C-EDGE (\{.*\}) -->$', path.read_text('utf8'), re.M)
    if not match:
        return None
    rec = json.loads(match[1], object_pairs_hook=unique)
    if rec['fingerprint'] != audit_key(svgs):
        return None
    report = rec.get('control', {})
    master = ROOT/'技术参考/天宫总控校验.py'
    if (report.get('items') == digest(serialize_parts(p)) and master.exists()
            and report.get('master') == digest(master.read_text('utf8'))):
        p.master = report
    data = rec['values']
    need(list(data) == list(svgs), 'QA_COVERAGE', '重跑 --edge')
    for name, r in data.items():
        need(all(r[k] == 0 for k in ('clips', 'overlaps', 'lines', 'empty', 'escapes')) and
             r['texts'] == svgs[name].count('<text ') and r['segments'] > 500, 'QA_REPORT', name)
    return data


class Book:
    """使用普通 Markdown 表格，每张图的单件表按父地标分组。"""
    def __init__(self):
        self.lines = []

    def para(self, *paragraphs):
        self.lines.extend(t.strip()+'\n' for t in paragraphs)

    def table(self, headers, rows):
        def row(columns):
            fields = [str(v).replace('|', '｜').replace('\n', ' ') for v in columns]
            need(len(fields) == len(headers), 'COLUMNS', fields)
            return '| '+' | '.join(fields)+' |'
        self.lines.append(row(headers))
        self.lines.append(row(['---']*len(headers)))
        self.lines.extend(row(values) for values in rows)
        self.lines.append('')

    def fold(self, title):
        self.para('<details><summary>'+title+'</summary>')

    def end(self):
        self.para('</details>')

    def sheet(self, name):
        filename = f'TG-C/{name}.svg'
        label = f'{name}　{SHEETS[name][1]}'
        self.para(f'## {label}', f'[打开毫米原幅]({filename})　·　{SHEETS[name][2]}',
                  f'![{label}]({filename})')

    def text(self):
        return '\n'.join(self.lines).rstrip()+'\n'


def show_triplet(x):
    return csv(x, ',') if x is not None else '—'


def book_intro(b, p, svgs):
    c = p.c
    origin = c.data['sublevels'][c.level]['origin_m']
    b.para('# TG-C　天市垣建筑施工说明与物件清册',
           '**K8 · 钟山天庭　/　阶段 2　/　CIV　/　单人自审**',
           f'本册覆盖天市垣、梁坊、玄坛正署、贯索监院和天纪官署。'
           f'按 {c.data["contract_version"]} 从 {len(c.land)} 处地标放样，交付 {len(p.faces)} 处接面和 {len(p.rows)} 件物件。'
           '先看总图辨道路与坊界，再按图号进入揭顶平面、立面、剖面和构件详图。'
           '全量逐件表在册末，按图号与父地标展开。',
           '[唯一放样表](../技术参考/天宫UE5放样坐标.json)　·　[施工规范](天宫世界UE5施工规范与放样表.md)　·　'
           '[生成与复核脚本](../技术参考/天宫施工图_TG-C.py)　·　[完整单件 JSON](../技术参考/天宫施工物件清册_TG-C.json)　·　'
           '[总控校验](../技术参考/天宫总控校验.py)')
    grid = []
    for k, (_, title, scale) in SHEETS.items():
        root = ET.fromstring(svgs[k])
        grid.append([f'[{k}](TG-C/{k}.svg)', title, scale,
                     root.get('width')[:-2]+' × '+root.get('height')[:-2],
                     len(re.findall('id="P[0-9]+"', svgs[k])), sum(r['sheet'] == k for r in p.rows)])
    b.table(['图号', '范围', '主要比例', '纸幅 mm', '分图', '物件'], grid)
    b.para('### 放样与读图',
           f'同层 `{c.level}`，原点为世界 ({csv(origin)}) m。东为 +X，南为 +Y，向上为 +Z。'
           '按原幅打印，图纸 1 单位为 1 mm，1∶80 图面每米 12.5 mm。北向固定朝上。'
           '建筑尺寸链为毫米，标高、用地与道路总图为米。按轴线落墙，门宽取开启后实净，门扇明示开启轨迹和停位。'
           '实线深色表示墙及实物，点划细线表示上空投影或轴线。剖切端字母索引对应剖面。',
           '施工沿用盛唐长安东西市、里坊、衙署与狱垣的空间母本。有人居用的单层柱础至梁底按 4.800 m，'
           '正堂檐灯最低点 4.600 m。门楼、城垣与开敞场坪另列通行净高。柱础高 200 mm，柱与础同心。'
           '屋盖包络自梁下到屋脊，剖面给出梁架与坡向。门、廊与阶梯按实净复尺。'
           '本册服务 UE5 灰盒、资产与碰撞施工，构造和尺寸取项目工作尺。',
           '门、柜、榻、秤、鼓和瓦顶等可在 SVG 中按 `data-id` 对照清册，跨图引用用 `data-ref`。'
           '清册取未旋转的自身 L × W × H，底面中心为原点。俯视从东转向南为正，只施加一次 `yaw_deg`。'
           '门叶以闭位入表，图上开启位置按门枢或侧滑行程计算。屋盖内梁架、栅条、柜格等固定细部随所属构件整体制作。')


def book_city(b, p):
    c = p.c
    b.sheet('TG-C-001')
    b.para('### 城门、坊墙与两市',
           '城南先认市楼。天市南门与市楼共用 X = −450 m 的中轴，南北大街在东侧 90 m。'
           '从天市南门向北走至南门内街，西折可到韩坊一带，东折可入南北大街或去玄坛正署。'
           '北横街 Y = 340 m 接西门，南横街 Y = 430 m 贴南市北墙外。两市内各开两纵两横井字街，路宽 6 m。'
           '闭市只收市门，外城三门与公共坊巷不随之截断。',
           '西垣自南向北为'+'、'.join(c.city['tower_order']['西'])+'。东垣自南向北为'+
           '、'.join(c.city['tower_order']['东'])+'。每楼各对应一个同名坊和一所会馆。'
           '四门十字街十坊，二门横街八坊，三门丁字街四坊。周、蜀向东开横街，九河、吴越向西开横街。'
           '标准坊的浅色院块表示组合余地，单独编号施工的围墙、会馆、门与摆件见表。梁坊逐宅展开于 003。',
           '北墙外保留贯索在西、天纪在东、北埠居中的次序。天河经西渡向东南，至北埠转东。'
           'I12 以南先接 3 m 顺接段，再接 92 × 18 m 驳岸，岸台石面顶为 ±0.000，南侧沿河路宽 6 m。'
           '系缆石靠岸，装卸台分落两翼，中间留出南北通道。税案随市署使用，南北大街与沿河路不设候车位。'
           'I09 至西路岔接西门，I21 为胃仓来路。I10 到 I11 沿河借过太微工作层，I13 出界后往天津。',
           '### 两市闭门通达记录',
           '从玄坛北门出发，以公共道路中心线真交点拆边，按平距求最短路。撤掉两市十六处门外短接、井街和铺场连线后，'
           '逐一核实所有坊门。到北埠量到 I12 缝心。表中门距为米，空栏用横线表示该侧无门。'
           '“最近”只在同坊各门之间比较。')
    rows = []
    for side, group in c.city['tower_order'].items():
        for name in group:
            choices = {}
            for d in SIDES:
                if (name, d) in p.lanes:
                    gate = p.lanes[name, d][0]
                    choices[d] = num(p.closed[gate])
            q, d = p.best_gate[name]
            rows.append([side+'垣'+name+'楼', name+'坊', {4: '十字', 3: '丁字', 2: '横街'}[len(choices)],
                         *(choices.get(i, '—') for i in SIDES), CN[d]+' '+num(q)])
    b.table(['垣楼', '街坊', '模组', '北门', '东门', '南门', '西门', '最近 m'], rows)
    most = max(p.best_gate, key=lambda n: p.best_gate[n][0])
    b.para(f'实测闭市仍通 {len(p.lanes)} 个坊门。各坊取最近门后，最远为{most}坊 {num(p.best_gate[most][0])} m。'
           f'玄坛至北埠 {num(p.closed[c.xy("I12")])} m。北门外横封大街时，北埠失联，反证命中。')
    b.fold('展开 68 处坊门的世界放样点与公共街心接点')
    b.table(['坊门', '门轴 XY m', '公共街心 XY m', '接段 m'],
            ([name+'坊'+CN[side]+'门', show_triplet(a), show_triplet(q), num(dist(a, q))]
             for (name, side), (a, q) in p.lanes.items()))
    b.end()


def book_finance(b, p):
    c = p.c
    s = p.sites['C_CAI']
    b.sheet('TG-C-002')
    b.para('### 玄坛正署　C_CAI',
           f'**财部正署单独占地，无星点，坊数仍为二十二。** 底心 ({csv(c.point(s.k))}) m，包络 72 × 42 × 13 m。'
           f'北正门 ({csv(p.stations["money"])}) m，向北接南门内街东段。街心 Y = 620 m，南缘 Y = 624 m，'
           f'署界退街 {num(p.setback)} m。门枢退入 360 mm，北向匾额及门屋均收在界内。',
           '粮契从北门入，照壁西边可到交割坪，不必把货包搬过公案。东侧黑虎石伏台与水槽离开正门转折处。'
           '人从壁端绕回中轴，进玄坛正堂。赵公明公案朝北，西置金鞭仪仗架，东列三界行价总牌。'
           '正堂墙轴面宽 24 m、进深 13 m。五间柱距从西向东为 4100、4200、6000、4200、4100 mm。'
           '门净 5000 × 4400 mm，屋脊 +12.800 m。A–A 纵剖走公案中线，B–B 横剖取柱列及器具投影。',
           '西、东各两间司房，各自有门、有案、有柜。院角分设东西夹门，库院临北开三间包铁重门，'
           '西折银、中收粮契、东收银锭。每间设三座厚账柜和两只交割箱。任一夹门锁闭，另一门仍可通三库。')
    rows = []
    for r, spot in zip(s.officers, ('西北', '西南', '东北', '东南')):
        tools = [q.row['name'] for q in s.parts if q.group == r.tag and
                 q.kind in ('wood', 'chair', 'case')]
        rows.append([spot, r.name, CN[r.side], show_triplet(s.world(r.door.p)), '、'.join(tools)])
    b.table(['院位', '独立职司', '门向', '门心 XY m', '陈设'], rows)
    b.para('### 南市与东北市',
           '南市市楼上击鼓，下为市令公堂。第一层梁下 +4.800 m，上层楼面 +5.400 m，上层梁下 +10.200 m，'
           '屋脊 +13.800 m。东梯自南向北，净梯宽 3200 mm，共 30 级，逐级高 180 mm、进 300 mm。'
           f'顶端接 3320 × 3000 mm 平台，平台与末级齐平。逐级实砌，沿梯外侧立栏。梯脚到鼓架共核 {p.stair_count} 个位置。'
           '市令掌市籍、官量与船税。财部独立行署，市令公堂保留原职。',
           '自市楼北行先斛后斗。两处 32 × 32 × 4 m 的校量地标均为露天场，正中设平准台，'
           '上置标准器、刮平尺，待验器置两侧。场东各有一座官秤亭，柱与屋盖挂南市 C_SOUTH，梁底 4800 mm，'
           '避开井街。列肆验玉沿展台行走。车肆木栈退到两边，卸货坪从南口直进，车只到坪上。',
           '东北市帛度设两张 15 m 长台，各嵌 12 m 刻尺。屠肆前铺向南，后院在北，'
           '前后隔墙只在东侧留交接门。清洗槽旁密闭收污，单独外运。开市从街心量到铺场边界，另以人形栅格连到实际堂门。')
    b.table(['地标', '铺场', '街心 XY m', '入场 XY m', '从玄坛出发 m'],
            ([k, c.land[k]['name'], show_triplet(road), show_triplet(e), num(p.opened[e])]
             for k, (road, e) in p.shops.items()))
    b.para('屠肆的西侧是封墙。总控的 512 m 量到最近地界，本图从南侧开口入场，'
           '实走至南界为 515 m。增加的 3 m 保住前铺与后宰院分流，沿用原地标与街线。')


def book_liang(b, p):
    s = p.sites['C_LIANG']
    b.sheet('TG-C-003')
    b.para('梁坊西接巴坊，北门接北横街，东临南北大街，向南出坊后西行即至南市北门。'
           '全坊 80 × 80 m，先取世界西北角 (−445, 345) m，再放 40 m 纵横街心。行道宽 6 m，两侧各留 100 mm 路肩，沟间净 6.2 m。'
           '西北六院、西南五院循横巷与曲巷入户。西北宅井单独使用，井水不入街沟。',
           f'梁会馆底心 ({csv(p.c.point(s.k))}) m，27 × 27 m。正门向南，'
           '前院交帖，议价厅在两院之间，后院北屋为账房。绕议价厅东侧可入后院。'
           '东客舍与植树侧院另开内门，廊凳沿墙退开。第二间东客舍收短，给东侧留出通廊。'
           '图示折点在坊内 Y = 16.4 m，避开后院廊凳端头。',
           '东南邸店与货院隔巷相对，装卸口同在坊内 Y = 70 m。墙轴相隔 3400 mm，两侧各扣 175 mm 后净 3050 mm。'
           '箱件横穿两门，入货院转北，经侧栈尽头绕到北面三列库房。这里按人携件交接，整辆市道货车不进侧巷。',
           '图 16 将人和箱合为 1200 × 1200 × 2100 mm 的外廓，箱件保持正向，沿直角路线分步横移。'
           f'一、二库墙间实净 1490 mm，两侧最少各余 {mm(p.cargo_worst[0])} mm。将箱件堆在装卸口会截断搬运线。',
           '两街各有两道边沟，明沟清口 600 mm，交叉口改盖沟。沿 +X 与 +Y 各降 3‰，'
           '汇交处采用同一沟底高程。十处板桥单件 2800 × 1200 × 120 mm，横跨净沟，两端各搁 300 mm，板顶齐路。'
           '四个沟尾各设独立沉砂井清掏，堵塞与溢流留待水文工况复核。')
    b.fold('展开十二段沟底与十处过门板的放样记录')
    b.table(['构件号', '类别', '起点 XY m', '终点 XY m', '起底 mm', '末底 mm'],
            ([item.id, item.row['name'], show_triplet(a), show_triplet(q), mm(za), mm(zb)]
             for item, a, q, za, zb in s.channels))
    b.table(['板号', '坊内 XY m', '世界 XY m', '长边朝向', '板顶 mm'],
            ([q.id, show_triplet(q.center), show_triplet(s.world(q.center)),
              '南北' if q.row['yaw_deg'] else '东西', mm(q.z+q.h)] for q in s.bridges))
    b.end()


def book_justice(b, p):
    b.sheet('TG-C-004')
    s = p.sites['C_PRISON']
    b.para('### 贯索监院　C_PRISON',
           f'地坪 +2.000 m，狱垣依九个星位转折，**外垣只开北牢户**，门槛心 ({csv(p.stations["prison"])}) m。'
           '查验时先把实际墙段端点投回垣线，逐段拼缝，再查每一道门到外垣的距离。'
           '入口以内先到外院。西侧狱吏房和席具库，东侧收押房、药房、水井。'
           '横墙分两门入西男监、东女监，中隔纵墙不留穿行口。两监各配浴房、前圊厕与后圊厕。',
           '男监前院两间大通牢、三间普通牢、一间病囚室，后院两间普通牢、七间单人牢。'
           '女监前院一间大通牢、两间普通牢、一间病囚室，后院四间普通牢、五间单人牢。'
           '男监后院门 Y = 100 m，女监后院门 Y = 96 m，南北错开 4 m。'
           '逐室核门、石榻与锁灵链环。沿原图铺席位置数，每间病囚室北列三榻，南墙增设医案。')
    counts = Counter()
    rows = []
    for sex, yard, kind, room in p.cells:
        parts = [obj for obj in s.parts if obj.group == room.tag]
        n = Counter(obj.kind for obj in parts)
        n['med'] = sum('医案' in obj.row['name'] for obj in parts)
        counts.update(n)
        x, y, u, v = room.box
        rows.append([room.tag, sex+yard+'院', {'大':'大通牢', '病':'病囚室', '普':'普通牢', '单':'单人牢'}[kind],
                     f'{mm(u-x)}×{mm(v-y)}', show_triplet(s.world(room.door.p)),
                     CN[room.door.side], n['bars'], n['bed'], n['ring'], n['med']])
    b.table(['号', '监别', '房型', '墙轴 mm', '栅门 XY m', '开向', '栅扇', '石榻', '链环', '医案'], rows)
    b.para(f'男监 15 间、女监 13 间。两监合计 {counts["bars"]} 扇铁栅栏、{counts["bed"]} 张石榻、'
           f'{counts["ring"]} 处锁灵链环与 {counts["med"]} 张室内医案。外院药房另计。',
           '### 天纪官署　C_COURT',
           f'地坪 +1.000 m。提审从北牢户出发，顺沿河路东行，过北埠再南折入西门 ({csv(p.stations["trial"])}) m。'
           '西舍候讯房在西院北端，经西院便门从西庑旁入法厅前庭。'
           f'受诉从城北门外向东，经南署门 ({csv(p.stations["suit"])}) m，西前廊候行，东入辞曹受诉堂。'
           '通过前院内门可到植槐的正院。南署门与西门分设，押解与受诉只在法厅前庭汇合。',
           '法厅东西有庑，东侧沿斜廊折向东北，入东院后可至录事厅和东北案牍库。'
           f'廊轴自正院向东 21 m、向北 11.5 m，方柱础与廊轴同向，沿法向量得最小净距 {down(p.link_clear)} m。'
           '录事厅前后植竹。东南格式院独立围合，只向西接东院。天纪九星取相对走向，官署间数按职责安排。')


def book_seams(b, p):
    c = p.c
    b.para('## 接面、坡折与双向扫掠',
           '### 十处接面',
           '每个断面以主表 direction_refs 所指有向线为切线，以实际相邻路线的三维折点重算坡度。'
           '每侧先把本层局部毫米值加回该层原点，再与按法向偏半宽、向上抬净高所得的五个点逐项核对。'
           '斜线投影在世界毫米处取整。I14、I46、I50 是层内交接，两端仍分别核对。'
           '表中转角从 +X 向 +Y 计，邻坡取所有相邻段的绝对最大值。')
    rows = []
    for key in PORTS:
        ref = c.ports[key]
        face, sample = p.faces[key]
        a, q = map(c.point, ref['direction_refs'])
        theta = degrees(atan2(q[1]-a[1], q[0]-a[0])) % 360
        rows.append([key, ref['name'], show_triplet(face[0]), f'{mm(ref["width_m"])}×{mm(ref["clear_m"])}',
                     num(theta, 6), num(max(abs(t[3]) for t in sample)), num(ref['grade_max_pct']), '0'])
    b.table(['接口', '位置', '世界底心 mm', '净宽×高 mm', '切向 °', '邻坡 %', '坡限 %', '最大残差 mm'], rows)
    b.fold('展开每个接面的左右下缘、上缘和两端局部原点')
    rows = []
    for key in PORTS:
        face, _ = p.faces[key]
        a, q = c.ports[key]['ends']
        rows.append([key, *(show_triplet(t) for t in face[1:]),
                     *(i['sublevel']+' '+show_triplet(i['local_mm']) for i in (a, q))])
    b.table(['接口', '左下 XYZ mm', '右下 XYZ mm', '右上 XYZ mm', '左上 XYZ mm', '始层局部心 mm', '终层局部心 mm'], rows)
    b.end()
    b.fold('展开本区道路、押解和受诉支路的全部坡折站')
    rows = []
    for key, segments in p.profiles.items():
        r = c.routes[key]
        for u, v, t in segments:
            rows.append([r['name'], show_triplet(u), show_triplet(v), num(dist(u[:2], v[:2])), num(t, 4),
                         num(r['width_m']), num(r['clear_m'])])
    for key, route, width, height in [('牢户支路', p.jailspur, 6, 5.3), ('西门支路', p.lawspur, 6, 5.2),
                                      ('受诉支路', p.suitspur, 4, 4.6)]:
        for a, q in pairs(route):
            rows.append([key, show_triplet(a), show_triplet(q), num(dist(a[:2], q[:2])),
                         num(tilt(a, q), 4), width, height])
    b.table(['路径', '起点 XYZ m', '止点 XYZ m', '平距 m', '有向坡 %', '基本宽 m', '净高 m'], rows)
    b.para('接口另按各自断面裁定。仓道 I21 至南岔按原路坡限 18% 管理，胃仓来路不套用城内两类车的结论。'
           '西渡步行桥与北埠水工本体归邻区，本册保留接头。')
    b.end()
    b.para('### 车道推演',
           '以车轴为参考点，按前导、车辕、车厢、载物合成刚性外廓。车辆取本区施工假设，'
           '另以总控车原尺寸和原半径复测同一条入埠路线。各弯按切线圆弧放样，路面沿弧心线等距外放，'
           'I14 与 I46 的接面桩留在直线交点，车轴走圆弧。分时单车过门，返程车头旋转 180°。'
           '囚车在北牢户内落客，天纪西门内交接，至候讯房改步行。')
    models = []
    for v in [FREIGHT, VAN, p.gauge]:
        models.append([v.name, num(v.front), num(v.rear), num(v.width), num(v.high), num(v.radius),
                       num(v.offset(), 5), num(.025*(1+v.reach()/v.radius)*1000, 2)])
    b.table(['车型', '前伸 m', '后伸 m', '宽 m', '高 m', '轴半径 m', '弯道外扩 m', '连续补偿 mm'], models)
    b.para('轴线直弧连续，相邻样点间距不超过 50 mm。最远车角半径记为 ρ，'
           '每侧扣除 0.025 × (1 + ρ/R) m 作为连续运动误差。最大外扩取 hypot(R + 半宽, 最大前后伸) − R。'
           '铺面按全程最窄半宽统一扣外扩与误差。障碍取两有向矩形四条分离轴上的最大间隔，再扣同一误差。'
           '顶余按道路、接面及实际门楣的最低值扣车高和 450 mm 俯仰量。路缘、障碍和顶余均须达到 500 mm。'
           '余量向下取到毫米。最不利车姿取实障间距最小的一处，里程从去程起点沿切弧量。')
    rows = []
    for r in p.sweeps:
        for result in r.results:
            fwd = result['direction'] > 0
            x, y, a, _, length = r.poses[result['at']]
            angle = (degrees(a)+(0 if fwd else 180)) % 360
            rows.append([r.name, r.vehicle.name+('去' if fwd else '返'), len(r.poses),
                         down(result['surface']), down(result['lateral']), down(result['top']),
                         result['item'], num(length), num(x)+','+num(y), num(angle)])
    b.table(['路径', '车向', '姿态数', '路缘余 m', '实障余 m', '顶余 m', '最近实障', '轴里程 m', '轴 XY m', '朝向 °'], rows)
    count = sum(len(r.poses)*len(r.results) for r in p.sweeps)
    b.para(f'四条线路、五组工况，双向共 {count} 个姿态。南北城门、北牢户与天纪西门最窄开扇见 001 的 19–22，'
           '转弯扫掠见 11–15 和 23。门楣、路面与障碍均独立复核，俯仰采用限界余量法。',
           '总控车取 9 × 3.2 × 4.8 m、R12。8 m 轴道可直达北埠。若照此半径驶入宽 6 m 的等宽弯道，'
           f'未扣采样补偿时外侧已只余 {down(3-p.gauge.offset())} m，低于 0.500 m。'
           '该转弯只按本册核过的货车与囚车放行。新车、不同半径或并排通行须先复查弯道。')
    b.fold('展开车辆路径折点、全长与开扇断面余量')
    for r in p.sweeps:
        b.para(f'**{r.name}**　轴线长 {num(r.lengths[-1])} m，验算带宽 {num(r.half*2)} m。'
               + ' → '.join('('+show_triplet(a)+')' for a in r.path)+'。')
    b.table(['路径', '全开门', '单侧余 m', '门楣余 m'],
            ([r.name, name, down(lat), down(top)] for r in p.sweeps for name, lat, top in r.limits))
    b.end()


def book_tests(b, p, svgs, reports):
    b.para('## 验收、裁决与重查条件',
           '### 平面、立面与分门反查',
           f'本区共 {sum(len(s.rooms) for s in p.sites.values())} 间录入净高校验的房厅，'
           f'{sum(len(s.doors) for s in p.sites.values())} 处门洞，含三处敞口。'
           '检查实体旋转后边界、相邻屋檐、器具与门扇运动范围，分别量柱顶、梁底、门楣和阶梯。'
           f'另在 {len(p.walks)} 处场地分层检查通路，按 800 × 800 × 2100 mm 的步行外廓，'
           '采用 200 mm 四邻接网格，向障碍外扩人形半宽和半格，明沟仅在板桥或盖沟处放行。'
           f'沿图上 {sum(len(s.routes) for s in p.sites.values())} 条引导线每隔至多 50 mm 取样。'
           '门槛内侧有可达格才计入室，树木按 900 mm 树穴阻挡。',
           '监院分别闭西、东院门及两座后院门，验证被锁分区不可达、另一侧或前院仍可到达。'
           '闭北牢户后无室可入。天纪锁西门与便门时，从南署门仍可到辞曹和法厅。'
           '锁南署门与前院内门时，从西门仍可到西舍与法厅。'
           '梁坊十处板桥均从坊门可达，三库门前和装卸两院连续可走。')
    b.table(['本区负向输入', '命中校验', '结果'], ([name, '`'+code+'`', '拒绝'] for name, code in p.tests))
    b.para('### Microsoft Edge 原幅复测')
    if reports:
        b.table(['图号', 'PNG 像素', '实字框', '描边线段', 'clips', 'overlaps', 'lines', '空字', '图元出界'],
                ([name, f'{r["width"]}×{r["height"]}', r['texts'], r['segments'], r['clips'],
                  r['overlaps'], r['lines'], r['empty'], r['escapes']] for name, r in reports.items()))
        b.para('以原幅 96 dpi 分图渲染，检查 PNG 头及宽高。Edge 待字体就绪后量取全部可见文字的 getBBox，'
               '逐框与整图、所属分图、其他文字及描边求交。虚线按连续实线，线宽取实际半宽扩框，包含建筑、家具、剖线、'
               '尺寸界线、门弧与外框。所有临时网页、PNG 和用户配置置于 TemporaryDirectory，退出后核对目录已清理。',
               '<!-- TG-C-EDGE '+json.dumps(dict(fingerprint=audit_key(svgs), values=reports, control=p.master),
                                            separators=(',', ':'))+' -->')
    else:
        b.para('本版图面尚无匹配的浏览器量测记录。执行本区脚本并附加 `--edge` 可生成实测结果。')
    b.para('### 区域联查与抽查意见',
           '本轮只更新四张 TG-C 图、生成器、单件 JSON 与本册。'
           '定位回查[天宫总控图](天宫UE5总控与坐标分区图.svg)、[钟山天庭总图](钟山天庭总图.svg)与'
           '[洪荒总图](../神州舆图/洪荒地理简图.svg)。'
           '核对[布局正文](天宫布局与星官.md)、[坊市](天市垣坊市图.svg)、[梁坊](梁坊街巷图.svg)、'
           '[贯索](贯索监院图.svg)、[天纪](天纪官署图.svg)的方位、入口与通路。'
           '向外查[西渡](西北天门与瑶池图.svg)、[劲草山](劲草山区域地形图.svg)、[平邪山](平邪山区域地形图.svg)的来路。'
           '沿河路仍在城北、水南，过北埠向东接天津。相邻区接面按一期总表锁定，邻区施工图与 UE5 接缝留总装复测。',
           '署名及职司参照[财部选址考据](../考据资料/九天应元府与财部正署星官选址考据.md)和'
           '[钟山天庭人物第四节](../人物设定/03_钟山天庭.md)。图册深度参照'
           '[翠云宫](../幽冥舆图/翠云宫建筑施工说明与物件清册.md)与[制图样板](../技术参考/幽冥施工图_翠云宫.py)。'
           '玄坛正署为本作新址。旧图与旧文尚未补录的新址和人物留白按总控排程在阶段 3 联查。'
           '本册未改旧图、考据、主文、人物或邻区资料。',
           '**B 级抽查**　东海楼中心保持原位，西侧台脚向东收 2200 mm，西柱随台脚退入。'
           '直放方台会侵占公共纵巷，此法保留巷宽，代价是楼台西挑加大。若换楼台母本或调整坊宽，须连同柱础及西檐复尺。'
           '斗斛亭落在场东，屠肆从南入场，梁会馆侧院让路。重排货棚、换门扇或改阵列后，重跑相应通路、净空与签图。',
           '**结论**　'+('本区脚本、图面和接口放样复测通过。' if reports else '几何检查通过，图面暂缓。')+
           '无需制作人决断。现场安装仍需核实资产枢轴与碰撞，未进行 UE5 实玩。'
           '实玩时先让两市闭门，从玄坛北门走到北埠并进梁坊，查街道不断、门墙不误隐。'
           '再将囚车送到天纪西门，同时从南署门受诉，查两路先分后合。登市楼后回到公堂，查上层地板切换与下层点选。'
           '多车并行、拥挤、战斗遮挡与排水流量不在本次验证范围。',
           '### 复核命令',
           '```powershell\npython 技术参考/天宫施工图_TG-C.py\n'
           'python 技术参考/天宫总控校验.py --check --objects 技术参考/天宫施工物件清册_TG-C.json\n'
           'python 技术参考/天宫施工图_TG-C.py --check --edge\n'
           'python 技术参考/天宫总控校验.py --check --edge --objects 技术参考/天宫施工物件清册_TG-C.json\n```',
           '本区脚本只用 Python 3.10 及以上标准库。`--check` 只比对本区所有派生文件。'
           '`--edge` 强制重新渲染，并以总控 `--check --objects` 交叉复核。本机路径也可由 `EDGE_PATH` 指定。图面或量测算法变化后，'
           '旧测值失效，运行生成器加 `--edge` 更新记录。',
           f'工作区接手基线 `cd11f3836d694f1dd6826770460171295903916a`。放样表 UTF-8 内容 SHA-256 为 `{p.c.sha}`。')


def book_doors(b, p):
    b.para('## 门洞、门枢与全开停位',
           '门槛坐标和开位坐标均为世界米。城门、坊门、两市门和正署北门的槛心保留契约位置，'
           '收进墙内的门枢单列。北、南向洞口先西扇后东扇，东、西向先北扇后南扇。'
           '转扇按门枢偏航，移扇沿墙向两侧退让，清册中仍为闭位。弹出屋顶或淡出门叶时保留门锁与视线状态。'
           '表内动作与姿态供 UE5 交接，未验证动画插值。')
    for sheet in SHEETS:
        data = []
        for s in p.sites.values():
            if s.sheet != sheet:
                continue
            for d in s.doors:
                motion = {'pass':'敞口', 'swing':'对开', 'slide':'侧移', 'bar':'移栅'}[d.motion]
                if d.motion == 'pass':
                    data.append([d.name, CN[d.side], show_triplet((*s.world(d.p), s.z0)),
                                 f'{mm(d.width)}×{mm(d.high)}', motion, '—', '—', '—', '—'])
                    continue
                pivots, hold = [], []
                for side, leaf, box in zip((-1, 1), d.leaves, open_leaves(d)):
                    if d.motion == 'swing':
                        h = d.shift(side*leaf.l, d.sign*d.inset)
                        az = (-1 if d.side in 'NS' else 1)*side*d.sign*90
                        pivots.append(show_triplet(s.world(h))+f' ({az:+d}°)')
                        # 转后中心由清册闭位与门枢反算，独立比对图面开叶矩形。
                        dx, dy = [q-t for q, t in zip(leaf.center, h)]
                        final = h[0]-dy*az/90, h[1]+dx*az/90
                    else:
                        final = d.shift(side*.75*d.width, d.sign*(d.depth/2+d.thick/2+.02))
                        pivots.append(f'{side*mm(leaf.l):+d} mm')
                    need(dist(final, center(box)) < .000501, 'DOOR_POSE', leaf.id)
                    hold.append(show_triplet(s.world(final)))
                data.append([d.name, CN[d.side], show_triplet((*s.world(d.p), s.z0)),
                             f'{mm(d.width)}×{mm(d.high)}', motion, ' / '.join(i.id for i in d.leaves),
                             ' / '.join(pivots), ' / '.join(hold), mm(d.raw)])
        b.fold(f'{sheet}　·　{len(data)} 处门洞')
        b.table(['位置', '向', '槛心 XYZ', '净宽×高 mm', '制式', '两扇 ID', '两枢 XY 及转角或移距',
                 '开启后叶心 XY', '墙口 mm'], data)
        b.end()


def book_inventory(b, p):
    c = p.c
    by_anchor = Counter(r['building'] for r in p.rows)
    b.para('## 全量物件清册',
           f'共 {len(p.rows)} 行。每组标题给出 `sheet` 和 `building`，每件共有 `zone = TG-C`、'
           f'`sublevel = {c.level}`、`arch_style = CIV`。表列依次为物件 ID、名称、自身三围、朝向、'
           '父点局部坐标、世界坐标、切顶组、相机规则、材质和做法。按 ID 可从图面反查 JSON。'
           '各向均以整数毫米逐项校验 `10 × world_cm = 10 × building.world_cm + 1000 × local_m`，'
           '导入 UE5 时直接使用世界厘米，勿再次叠加层原点。',
           '### 父点与放样范围',
           '塔、门、署、监院等直接采用本地标底心。坊院按 city.wards 的实际边界落位，'
           '未独立编号的标准坊以同名垣楼为坐标参考，编号含 FANG。连续垣段含 RAMPART，借北门为基点。'
           '梁坊全坊借 C_LIANG 为基点，梁会馆自身核 27 m 方界，宅巷与货院核 80 m 坊界。'
           '同一基点下的附属工程依自身边界复核，不能把坊内物件压到星楼或会馆的屋盖里。'
           '北埠的 PIER_NECK 是 I12 至岸台北缘的顺接板，归 C_PIER。官秤亭和空廛挂各自市地，分层与相机从后缀区分。',
           '按[俯视相机方案](../技术参考/俯视角CRPG室内与建筑相机技术方案.md)保留视觉、行走碰撞和视线判定。'
           '首层 01，鼓楼上层 02。Cutout 仅切当前遮挡件，RoofShadow 切瓦顶并保留影子，FloorMask 随楼层切换。'
           'VisionBlocker 的门栅随开闭改变视线，Solid 保持实体，Open 用于随墙垣符。'
           '监室依编号分组，男女监、库院及法厅分别控顶。')
    b.table(['父地标', '名称', '底心 cm', '原包络 m', '切顶基组', '件数'],
            ([key, d['name'], show_triplet(d['world_cm']), csv(d['size_m'], '×'), d['fade_group'], by_anchor[key]]
             for key, d in c.land.items()))
    b.table(['相机规则', '件数'], sorted(Counter(row['camera_rule'] for row in p.rows).items()))
    grouped = defaultdict(list)
    for row in p.rows:
        grouped[row['sheet'], row['building']].append(row)
    for code, (_, name, _) in SHEETS.items():
        b.para('### '+code+'　'+name)
        for key in c.land:
            records = grouped.get((code, key))
            if not records:
                continue
            b.fold(f'{code}　/　{key}　{c.land[key]["name"]}　·　{len(records)} 件')
            b.table(['物件 ID', '名称', 'L×W×H mm', '角度 °', '局部 XYZ m', '世界 XYZ cm', '切顶组', '相机', '材质', '做法'],
                    ([row['id'], row['name'], '×'.join(map(str, row['size_mm'])), num(row['yaw_deg'], 6),
                      show_triplet(row['local_m']), show_triplet(row['world_cm']), row['fade_group'],
                      row['camera_rule'], row['material_group'], row['note']] for row in records))
            b.end()


def make_book(p, svgs, reports):
    b = Book()
    book_intro(b, p, svgs)
    b.para('### 本版复核摘要',
           f'十处接面按底心和四角逐点复算，残差 0 mm。闭市后仍通 {len(p.lanes)} 个坊门、玄坛北门及北埠。'
           f'货车与囚车按四条线路双向扫掠，另验总控车直达北埠。共计 {sum(2*len(r.poses) for r in p.sweeps)} 个姿态。'
           f'本区 {len(p.tests)} 项负向输入逐项命中预期断言。')
    if reports:
        b.para(f'Edge 原幅量测 {sum(x["texts"] for x in reports.values())} 个字框、'
               f'{sum(x["segments"] for x in reports.values())} 条描边线段。裁切、字框互压、线压字、空字及图元出界均为零。'
               '手册直接嵌入四张施工图，逐项校验图题、相对路径和全量单件表。')
    if p.master:
        b.para(f'总控只读校验通过，接收 {len(p.rows)} 件物件，负向反例 {p.master["cases"]}/{p.master["cases"]} 项如期拒绝。'
               f'清册 UTF-8 内容 SHA-256 为 `{p.master["items"]}`。')
    book_city(b, p)
    book_finance(b, p)
    book_liang(b, p)
    book_justice(b, p)
    book_seams(b, p)
    book_tests(b, p, svgs, reports)
    book_doors(b, p)
    book_inventory(b, p)
    return b.text()


LINK = re.compile(r'(!?)\[([^\]\n]+)\]\(([^()\n]+)\)')


def check_book(p, text):
    parent = p.c.targets['manual'].parent
    links = LINK.findall(text)
    imgs = []
    for img, title, link in links:
        path = (parent/link).resolve()
        need(path.is_relative_to(ROOT) and path.is_file() and path.stat().st_size and
             not Path(link).is_absolute(), 'BROKEN_LINK', link)
        if img:
            root = ET.parse(path).getroot()
            need(root.findtext(NS+'title') == title, 'CAPTION', (title, link))
            imgs.append(link)
    need(imgs == [f'TG-C/{k}.svg' for k in SHEETS], 'EMBEDS', imgs)
    lines = set(r['id'] for r in p.rows)
    pattern = r'^\| (TG-C-[A-Z0-9_]+-\d{4}) \| [^\n]+$'
    inventory = text[text.index('## 全量物件清册'):]
    seen = re.findall(pattern, inventory, re.M)
    need(len(seen) == len(lines) and set(seen) == lines, 'INVENTORY', (len(seen), len(lines)))
    need(text.count('<details>') == text.count('</details>'), 'FOLDS', '不成对')
    print(f'PASS 手册 | {len(imgs)} 张内嵌图 | {len(links)} 处相对链接，断链 0 | 清册逐件 {len(seen)} 行')


def md_preview(text, base):
    """按本册真正用到的 Markdown 子集生成离线 DOM，所有本地图片仍从磁盘载入。"""
    out = ['<base href="'+base.resolve().as_uri()+'/">',
           '<style>*{box-sizing:border-box}main{max-width:1392px;margin:auto;padding:24px;'
           'font:16px/1.66 "Microsoft YaHei",sans-serif;color:#163340}'
           'h1,h2{color:#075752}a{color:#09665a}th{background:#e2eeeb}'
           'td,th{border:1px solid #aaa;padding:4px 8px;vertical-align:top}'
           'table{border-collapse:collapse;width:100%;overflow-wrap:anywhere}'
           'img{display:block;width:100%;height:auto}summary{color:#814c17;cursor:pointer}'
           'pre,code{background:#f2f3ee;white-space:pre-wrap}details{margin-bottom:8px}</style><main>']

    def inline(line):
        def repl(m):
            kind, label, target = m.groups()
            if kind:
                return '<img src="'+target+'" alt="'+label+'">'
            return '<a href="'+target+'">'+label+'</a>'
        val = LINK.sub(repl, html.escape(line, quote=True))
        val = re.sub(r'\*\*(.+?)\*\*', r'<strong>\1</strong>', val)
        return re.sub(r'`([^`]+)`', r'<code>\1</code>', val)

    in_table, in_code = False, False
    for line in text.splitlines()+['']:
        if in_table and not line.startswith('|'):
            out.append('</table>')
            in_table = False
        if line.startswith('```'):
            out.append('</pre>' if in_code else '<pre>')
            in_code = not in_code
        elif in_code:
            out.append(html.escape(line)+'\n')
        elif line.startswith(('<details>', '</details>')):
            out.append(line)
        elif not line or line.startswith('<!--'):
            continue
        elif line.startswith('|'):
            if re.fullmatch(r'[\s:|\-]+', line):
                continue
            tag = 'td' if in_table else 'th'
            if not in_table:
                out.append('<table>')
                in_table = True
            cols = [inline(t.strip()) for t in line.strip('|').split('|')]
            out.append('<tr>'+''.join(f'<{tag}>{v}</{tag}>' for v in cols)+'</tr>')
        elif line.startswith('#'):
            t = str(min(6, len(line)-len(line.lstrip('#'))))
            out.append('<h'+t+'>'+inline(line.lstrip('# '))+'</h'+t+'>')
        else:
            out.append('<p>'+inline(line)+'</p>')
    return ''.join(out)+'</main>'


BOOK_QA = r"""
addEventListener('load',async()=>{
    await document.fonts.ready;
    const imgs=Array.from(document.images);
    await Promise.all(imgs.map(i=>i.decode().catch(()=>{})));
    const all=imgs.map(i=>[i.getAttribute('src'),i.alt,i.naturalWidth,i.naturalHeight,i.getBoundingClientRect().width]);
    const ids=Array.from(document.querySelectorAll('details tr td:first-child'),c=>c.textContent)
        .filter(t=>/^TG-C-[A-Z0-9_]+-\d{4}$/.test(t));
    const r={ua:navigator.userAgent,images:all,links:document.links.length,
             count:new Set(ids).size,headings:document.querySelectorAll('h2').length};
    const el=document.createElement('pre');el.id='report';el.textContent=JSON.stringify(r);
    document.body.replaceChildren(el);
});
"""


def edge_book(path, n, main=False):
    text = path.read_text('utf8')
    with tempfile.TemporaryDirectory(prefix='K8-TGC-Book-') as tmp:
        folder = Path(tmp)
        body = md_preview(text, path.parent)+'<script>'+BOOK_QA+'</script>'
        report = edge_measure(folder, folder/'index.html', body, '--window-size=1440,1080')
        imgs = report['images']
        need(all(w > 0 and h > 0 and width > 0 for _, _, w, h, width in imgs), 'IMAGE_LOAD', imgs)
        if main:
            targets = ['天市垣坊市图.svg', '梁坊街巷图.svg', '贯索监院图.svg', '天纪官署图.svg']
            need(all(t in (r[0] for r in imgs) for t in targets), 'MAIN_EMBEDS', imgs)
        else:
            need(len(imgs) == 4 and report['count'] == n and report['headings'] >= 7, 'BOOK_DOM', report)
            need(report['links']+len(imgs) == len(LINK.findall(text)), 'LINK_DOM', report['links'])
    need(not folder.exists(), 'TEMP', str(folder))
    print(f'PASS Edge {path.name} | 实载图片 {len(imgs)} / {len(imgs)}'+
          ('' if main else f' | 物件 ID {report["count"]}'))


def main():
    parser = argparse.ArgumentParser(description='TG-C 天市垣图册、毫米物件与几何验算')
    parser.add_argument('--check', action='store_true', help='只读复验图、清册与手册')
    parser.add_argument('--edge', action='store_true', help='强制用本机 Edge 原幅渲染并实测所有字框和手册')
    args = parser.parse_args()
    p = design()
    verify(p)
    svgs = render_all(p)
    items = serialize_parts(p)
    paths = p.c.targets
    manual = paths['manual']
    p.master = {}
    reports = audit_sheets(svgs) if args.edge else prev_report(manual, svgs, p)
    if not args.edge and reports:
        print('INFO 图面和量测算法指纹一致，保留上次实测。--edge 可强制重测')
    if not reports:
        print('INFO 本版图面未量测。请运行本区脚本并附加 --edge 取得签图数据')
    for name, body in svgs.items():
        publish(paths['svg_dir']/(name+'.svg'), body, args.check)
    publish(paths['objects'], items, args.check)
    if args.edge:
        p.master = check_control(p)
    book = make_book(p, svgs, reports)
    check_book(p, book)
    publish(manual, book, args.check)
    if args.edge:
        edge_book(manual, len(p.rows))
        edge_book(manual.parent/'天宫布局与星官.md', 0, True)
    need(p.c.sha == Control().sha, 'SOURCE_DRIFT', '放样表在运行时改变，须重新核验')
    print(f'PASS TG-C {"只读一致" if args.check else "生成完毕"} | 4 SVG / 1 JSON / 1 MD | 施工图物件 ID 全覆盖')


if __name__ == '__main__':
    main()
