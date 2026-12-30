"""K8 | TG-E 施工图、逐件放样与自审。Python 3.10+，仅用标准库。

默认派生四幅图、一本手册和一份 JSON。--check 只读比对，--edge 调本机 Edge。
图纸平面采用世界米，图框为纸面毫米。清册底心按整数毫米一次换算。
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import copy
from dataclasses import dataclass
from decimal import Decimal
import hashlib
import html
import itertools
import json
from math import (atan2, ceil, cos, degrees, floor, hypot, inf, isclose, pi, radians,
                  sin, sqrt)
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / '技术参考/天宫UE5放样坐标.json'
ZONE, YA, DS = 'TG-E', 'L_TG_YaoChi', 'L_TG_DouShuai'
PORTS = 'I03 I06 I07 I08 I09 I22 I23 I47 I49 I55 H01 H02 H04 H09 H10'.split()
SHEETS = ['TG-E-%03d' % n for n in range(1, 5)]
EPS = 1e-7
PAIRS = itertools.pairwise
NORTH = -pi / 2


class Invalid(ValueError):
    def __init__(self, code, info):
        self.code = code
        super().__init__(f'{code} | {info}')


def require(ok, code, info):
    if not ok:
        raise Invalid(code, info)


def unique(items):
    m = dict(items)
    require(len(m) == len(items), 'DUP_KEY', list(m)[:4])
    return m


def exact(x, scale=1000):
    """拒绝亚毫米数据。浮点仅用于三角函数及图面投影。"""
    n = Decimal(str(x))*scale
    require(n.is_finite() and n == int(n), 'INTEGER_MM', x)
    return int(n)


def mm(x):
    return int(round(x*1000))


def compact(i, n):
    return i // n if i % n == 0 else i/n


def num(x, n=3):
    return f'{round(x, n) or 0:.{n}f}'.rstrip('0').rstrip('.') if n else str(round(x))


def csv(p, sep=', '):
    return sep.join(num(v) if isinstance(v, (int, float)) else str(v) for v in p)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def lerp(a, b, f):
    return tuple(x+(y-x)*f for x, y in zip(a, b))


def dist(a, b):
    return hypot(b[0]-a[0], b[1]-a[1])


def length(path):
    return sum(dist(a, b) for a, b in PAIRS(path))


def grade(a, b):
    return 100*(b[2]-a[2])/dist(a, b)


def normal(a, b, size):
    k = size/dist(a, b)
    return (a[1]-b[1])*k, (b[0]-a[0])*k


def center(box):
    x, y, r, b = box
    return (x+r)/2, (y+b)/2


def frame(x, y, w, h):
    return x-w/2, y-h/2, x+w/2, y+h/2


def corners(box):
    x, y, r, b = box
    return [(x, y), (r, y), (r, b), (x, b)]


def aabb(pts):
    xs, ys = zip(*(p[:2] for p in pts))
    return min(xs), min(ys), max(xs), max(ys)


def expand(box, d):
    a, b, c, e = box
    return a-d, b-d, c+d, e+d


def inside(p, box):
    return box[0] <= p[0] <= box[2] and box[1] <= p[1] <= box[3]


def overlap(a, b):
    return a[0] < b[2] and a[1] < b[3] and a[2] > b[0] and a[3] > b[1]


def gap(p, box):
    return hypot(max(0, box[0]-p[0], p[0]-box[2]), max(0, box[1]-p[1], p[1]-box[3]))


def nearest(p, a, b):
    x, y = b[0]-a[0], b[1]-a[1]
    t = max(0., min(1., ((p[0]-a[0])*x+(p[1]-a[1])*y)/(x*x+y*y or 1)))
    return (a[0]+x*t, a[1]+y*t)


def dseg(p, a, b):
    return dist(p, nearest(p, a, b))


def intersects(a, b, box):
    lo, hi = 0., 1.
    for j in (0, 1):
        t = b[j]-a[j]
        if abs(t) < 1e-10:
            if not box[j] <= a[j] <= box[j+2]:
                return False
            continue
        p, q = (box[j]-a[j])/t, (box[j+2]-a[j])/t
        lo, hi = max(lo, min(p, q)), min(hi, max(p, q))
        if hi < lo:
            return False
    return True


def segment_box(a, b, box):
    if intersects(a, b, box):
        return 0.
    return min(gap(a, box), gap(b, box), *(dseg(p, a, b) for p in corners(box)))


def in_poly(p, poly):
    x, y = p[:2]
    return sum((a[1] > y) != (b[1] > y) and
               a[0]+(b[0]-a[0])*(y-a[1])/(b[1]-a[1]) > x
               for a, b in PAIRS(poly+[poly[0]])) % 2 == 1


def ellipse(c, rx, ry, count=32, phase=0):
    return [(c[0]+rx*cos(phase+i*2*pi/count), c[1]+ry*sin(phase+i*2*pi/count))
            for i in range(count)]


def strip(a, b, half, end=0):
    v = normal(a, b, half)
    w = tuple(-x for x in normal(a, b, half if not end else end))
    return [add(a, v), add(b, (-w[0], -w[1])), add(b, w), add(a, (-v[0], -v[1]))]


def xyrot(x, y, angle, u, v):
    return x+u*cos(angle)-v*sin(angle), y+u*sin(angle)+v*cos(angle)


@dataclass
class Item:
    row: dict
    shape: str
    x: float
    y: float
    z: float
    w: float
    d: float
    h: float
    yaw: float
    tag: str

    def poly(self):
        return [xyrot(self.x, self.y, radians(self.yaw), a, b)
                for a, b in corners(frame(0, 0, self.w, self.d))]

    @property
    def box(self):
        return aabb(self.poly())


class Project:
    def __init__(self):
        raw = SOURCE.read_text('utf-8-sig')
        self.hash = hashlib.sha256(raw.encode()).hexdigest()
        d = self.d = json.loads(raw, object_pairs_hook=unique)
        self.config = d['zones'][ZONE]
        self.land = {k: v for k, v in d['landmarks'].items() if v['zone'] == ZONE}
        self.levels = {k: v for k, v in d['sublevels'].items() if v['zone'] == ZONE}
        self.ports = {k: v for k, v in d['cross_zone_interfaces'].items()
                      if any(e['sublevel'] in self.levels for e in v['ends'])}
        require(set(self.ports) == set(PORTS) and len(self.land) == 26 and
                set(self.levels) == {YA, DS}, 'SCOPE', list(self.ports))
        require(all(not j['star_marker'] and j['arch_style'] == 'GAR' for j in self.land.values())
                and {'E_PEAR','E_PAL','E_DOU'} <= set(d['no_star']), 'NO_STAR', ZONE)
        self.water = d['water_systems']
        self.nodes = {k: n for w in self.water.values() for k, n in w['nodes'].items()}
        self.road = d['routes']
        self.P = dict(d['control_points'])
        for k, v in d['landmarks'].items():
            self.P[k] = [exact(x, 10)/1000 for x in v['world_cm']]
        for src in (d['cross_zone_interfaces'], self.nodes):
            self.P.update({k: v['world_m'] for k, v in src.items() if 'world_m' in v})
        self.pool = self.water['W3']['pool_xy_m']
        self.portal = d['portal']
        self.objects = []
        self.serial = Counter()
        self.door = []
        self.runs = {}
        self.room = []
        self.summary = {}
        self.failures = []
        self.trees = []
        self.garden = []
        self.groves = []
        self.work = {}
        self.sections = {}
        self.paths = {n: [self.pt(p) for p in v['points']] for n, v in self.road.items()}
        self.folder = ROOT / self.config['svg_dir']
        self.out = ROOT / self.config['objects']
        self.doc = ROOT / self.config['manual']
        require([self.folder, self.out, self.doc] ==
                [ROOT/'天宫舆图/TG-E', ROOT/'技术参考/天宫施工物件清册_TG-E.json',
                 ROOT/'天宫舆图/TG-E建筑施工说明与物件清册.md'], 'OWNERSHIP', ZONE)

    def pt(self, k):
        return tuple(self.P[k] if isinstance(k, str) else k)

    def rect(self, k):
        return frame(*self.pt(k)[:2], *self.land[k]['size_m'][:2])

    def reach(self, g, name, a, b):
        keys = self.water[g]['reaches'][name]['path']
        return keys[keys.index(a):keys.index(b)+1]

    def ss(self, key, title, path, w, kind='walk'):
        """共用同一根线做画图、长度、通行复核。日常人行线 Z 为完成面。"""
        self.runs[key] = (title, [self.pt(p) for p in path], w, kind)

    def put(self, b, name, pos, size, shape='box', mat='榆木朱漆', rule='Solid',
            part='01_PROPS', note='', yaw=0, tag='', sheet=None):
        b = b if b.startswith('E_') else 'E_'+b
        parent = self.land[b]
        code = b[2:]
        self.serial[code] += 1
        if not sheet:
            sheet = (1 if code in ('RIDGE', 'FERRY', 'BR') else
                     3 if code in ('PEAR', 'FLOWER', 'WATCH', 'ADMIN', 'EARTH', 'POWER')
                     else 4 if code in ('DOU', 'CLOUD') else 2)
        world = tuple(map(mm, pos))
        sizes = list(map(mm, size))
        yaw = round(yaw % 360, 6) % 360
        require(all(v > 0 for v in sizes), 'SIZE', (b, name, sizes))
        row = dict(id=f'TG-E-{code}-{self.serial[code]:04d}', name=name,
                   zone=ZONE, sheet=SHEETS[sheet-1], sublevel=parent['sublevel'], building=b,
                   world_cm=[compact(x, 10) for x in world],
                   local_m=[compact(x-exact(y, 10), 1000) for x, y in zip(world, parent['world_cm'])],
                   size_mm=sizes, yaw_deg=yaw, fade_group=parent['fade_group']+'_'+part,
                   camera_rule=rule, material_group=mat, arch_style=parent['arch_style'],
                   note=note or '底面中心定位，按图示留空')
        it = Item(row, shape, *(a/1000 for a in (*world, *sizes)), yaw, tag)
        self.objects.append(it)
        return it

    def slab(self, b, name, box, z, thick=.2, kind='floor', part='01_FLOOR',
             mat='青石铺地', rule='FloorMask', **kw):
        l, n, r, s = box
        return self.put(b, name, (*center(box), z-thick), (r-l, s-n, thick), kind, mat,
                        rule, part, note=f'完成面 {z:+.3f} m，保留承重及拾取面', **kw)

    def beam(self, b, name, a, c, width, z, height, kind, part, rule, mat, note, **kw):
        return self.put(b, name, (*lerp(a[:2], c[:2], .5), z), (dist(a, c), width, height),
                        kind, mat, rule, part, note, degrees(atan2(c[1]-a[1], c[0]-a[0])), **kw)

    def walk(self, b, key, part='01_PASS', roof=False, thick=.24, sheet=None):
        title, pts, wide, _ = self.runs[key]
        for i, (a, c) in enumerate(PAIRS(pts), 1):
            # 人可以继续进室，实体铺板和廊檐在门面截止。亭内只用已有的水平地栿。
            limit={'DINE':2,'FIRE':4,'BOTTLE':2,'CHILD':2,'WATCHER':2,'LOTUS':2,'SPR':2,'LAKE':1}
            if i>limit.get(key,len(pts)) or (key=='SLOPE' and i==2):
                continue
            if key=='GAL' and i==1:
                # I06 的端面法向按 TG-D 来向。斜板与檐口都在界内收头，避免矩形越界。
                for kind, width, base, height, group, rule, material in [
                        ('deck',wide,c[2]-thick,thick+a[2]-c[2],part,'FloorMask','石枕木铺'),
                        ('roof',wide+1.6,c[2]+5,1.8+a[2]-c[2],part+'_ROOF','RoofShadow','青筒瓦')]:
                    poly = gal_head(self, width)
                    l,n,r,s = aabb(poly)
                    self.put(b,title+'界内斜裁'+('檐' if kind=='roof' else '板'),
                             (*center((l,n,r,s)),base),(r-l,s-n,height),kind,material,rule,group,
                             'I06 顶面沿线 +25 至 +24，界上齐 X 切头，平面折点 m '+
                             ' / '.join(csv(q) for q in poly),tag='I06')
                continue
            note = f'{key} 第{i}段，顶标高 {a[2]:+.3f} → {c[2]:+.3f} m，平距计长，依折点削接'
            steps={('WALK',5):50,('UP',1):75,('UP',2):40,('Y_STEP',1):10,
                   ('TAP1',1):11,('TAP2',1):14,('LANE',1):14}
            if (key,i) in steps:
                count=steps[key,i]
                note+=f'，共 {count} 级，等分踢高 {abs(c[2]-a[2])*1000/count:.3f}，水平踏长 {dist(a,c)*1000/count:.3f}'
            if not (key=='FRUIT' and i==2):
                self.beam(b, f'{title}·{i:02}', a, c, wide, min(a[2], c[2])-thick,
                          thick+abs(c[2]-a[2]), 'deck', part, 'FloorMask', '石枕木铺', note, sheet=sheet)
            else:
                note+='，下承环池路·04 单一铺装，柱退至公共带外'
            if roof:
                self.beam(b, f'{title}廊顶·{i:02}', a, c, 6.3 if key=='FRUIT' and i==2 else wide+1.6, min(a[2], c[2])+5,
                          1.8+abs(c[2]-a[2]), 'roof', part+'_ROOF', 'RoofShadow',
                          '青筒瓦素脊', note+'，梁下 5000，随坡折顶', sheet=sheet)


def gal_head(p, width):
    a,c=p.paths['GALLERY'][4:6]
    v=normal(a,c,width/2)
    t=lerp(a,c,.06)
    return [(a[0],a[1]-width/2),add(t,v),add(c,v),add(c,(-v[0],-v[1])),
            add(t,(-v[0],-v[1])),(a[0],a[1]+width/2)]


# ---- 院墙、门扇、檐柱和屋面构件。门轴以开口净中和门洞原宽定位。----
def wall(p, b, name, box, z, openings, group, height=5., thick=.4, swing=True):
    for face in 'NSWE':
        x0, y0, x1, y1 = box
        flat = face in 'NS'
        u0, u1, fixed = ((x0, x1, y0 if face == 'N' else y1) if flat else
                         (y0+thick/2, y1-thick/2, x0 if face == 'W' else x1))
        def xy(u, off=0):
            return (u, fixed+off) if flat else (fixed+off, u)
        def stretch(a, c, code):
            if c-a > .001:
                p.beam(b, name+'·'+face+code, xy(a), xy(c), thick, z, height,
                       'wall', group+'_WALL', 'Cutout', '灰砖石脚朱木枋',
                       f'实心封顶，厚 {mm(thick)}，切口保留碰撞')
        cursor = u0
        for k, (u, w) in enumerate(sorted(openings.get(face, [])), 1):
            require(u-w/2 >= cursor and u+w/2 <= u1, 'OPENING', (b, name, face, u, w, box))
            stretch(cursor, u-w/2, str(k))
            cursor = u+w/2
            if not swing:
                continue
            t = .12
            door_h = min(height, 4.3)
            p.door.append((b, name, face, xy(u), z, w, t, door_h))
            for sign, label in ((-1, '甲'), (1, '乙')):
                hinge = xy(u+sign*w/2)
                end = xy(u)
                p.beam(b, name+face+'扇'+label, hinge, end, t, z, door_h, 'leaf',
                       group+'_DOOR', 'VisionBlocker', '柏木包铜',
                       f'铰 {csv(hinge)} m，闭位下料，内开 90°，扣双扇后净 {mm(w-2*t)}',
                       tag=face)
            if height > door_h:
                p.beam(b, name+face+'门楣', xy(u-w/2), xy(u+w/2), thick, z+door_h,
                       height-door_h, 'lintel', group+'_WALL', 'Cutout', '彩绘木枋',
                       '门头过梁，随本室墙组')
        stretch(cursor, u1, '尾')


def house(p, b, name, box, z, openings, group, roof_h=3.2, eave=.88, columns=None,
          open_pav=False, cut=5., swing=True, base=True, roof=True):
    l, n, r, s = box
    p.room.append((b, name, box, z, cut, group))
    if base:
        p.slab(b, name+'·地栿', expand(box, .3), z, .28, part=group+'_FLOOR')
    if not open_pav:
        wall(p, b, name, box, z, openings, group, cut, swing=swing)
    if columns:
        xs, ys = columns
        for i, x in enumerate(xs):
            for j, y in enumerate(ys):
                if x not in (xs[0], xs[-1]) and y not in (ys[0], ys[-1]):
                    continue
                p.put(b, name+f'·檐柱 {i+1}{chr(65+j)}', (x, y, z), (.48, .48, cut), 'pillar',
                      '丹漆楠木', 'Cutout', group+'_WALL', '径 480，柱脚包石，柱顶承阑额')
    if roof:
        p.put(b, name+'·歇山顶', (*center(box), z+cut), (r-l+2*eave, s-n+2*eave, roof_h),
              'roof', '青瓦木构鸱尾', 'RoofShadow', group+'_ROOF',
              f'出跳 {mm(eave)}，梁下 {mm(cut)}，连瓦当与挂件切顶保影')


def fence(p, b, name, box, z, holes, group='01_COURT', h=2.8, doors=True):
    wall(p, b, name, box, z, holes, group, h, .36, doors)


def simple_contents(p, b, group, z, specs):
    for name, x, y, w, d, h, *rest in specs:
        shape, mat, note = (rest+['box', '榆木铜饰', '留出正面操作位置'][len(rest):])[:3]
        p.put(b, name, (x, y, z), (w, d, h), shape, mat, 'Solid', group+'_PROPS', note)


# 三洲斜列。南湾以水道把曲桥西端与大陆截开，小亭与寝阁同洲。
ISLANDS = [
    [(-771,-313),(-767,-317),(-757,-316),(-754,-312),(-759,-309),(-769,-309)],
    [(-789,-302),(-785,-306),(-775,-305),(-772,-299),(-780,-297),(-788,-298)],
    [(-812,-289),(-806,-294),(-795,-293),(-792,-287),(-801,-284),(-810,-285)],
    [(-730,-254),(-720,-259),(-716,-274),(-708,-280),(-694,-280),(-686,-275),
     (-685,-261),(-693,-253),(-714,-246),(-726,-243.8),(-730,-244.5)]]


CROSSINGS={'PEACH_W':('RING','W3','BROOK'),'CUL6':('RING','W6','SPRING'),
           'OLD_BR':('RING','W5','GREEN'),'SERVANT':('SERVE','W5','GREEN'),
           'FRUIT_BR':('FRUIT','W5','GREEN'),'GREEN_BR':('COACH','W5','GREEN')}


def bridge_limits(p,key):
    """桥板局部坐标裁河岸。叠区内路纵坡和汛水均作分片线性插值，极值必在裁后顶点。"""
    run,water,reach=CROSSINGS[key]
    th,minimum,_=p.d['hydraulic_crossings'][run+'/'+key]
    path=p.paths[run]
    idx=next(i for i,a in enumerate(path) if dist(a,p.pt(key))<EPS)
    keys=p.water[water]['reaches'][reach]['path']
    j=keys.index(key)
    stream=keys[j-1:j+2]
    widths=(p.road[run]['width_m']+.6)/2
    t=path[idx]
    report=[]
    for dest in [path[idx-1],path[idx+1]]:
        span=dist(t,dest)
        theta=atan2(dest[1]-t[1],dest[0]-t[0])
        def local(q):
            return xyrot(0,0,-theta,q[0]-t[0],q[1]-t[1])
        def world(q):
            return xyrot(t[0],t[1],theta,*q)
        def along(s):
            return lerp(t,dest,s/span)
        samples=[]
        def include(vertex,flood):
            road=along(vertex[0])[2]
            samples.append((vertex[0],road-th-flood,world(vertex),road,flood))
        for a,b in PAIRS(stream):
            projected=[local(q) for q in channel_outline(p,a,b)]
            cut=clip_poly(projected,(0,-widths,span,widths))
            for q in cut:
                r,s=p.pt(a),p.pt(b)
                u=dist(nearest(world(q),r,s),r)/dist(r,s)
                flood=p.nodes[a]['flood_m']*(1-u)+p.nodes[b]['flood_m']*u
                include(q,flood)
        # 弯点两侧水线闭合的三角形按节点汛水补齐。与直段重叠则取更坏值。
        prev=channel_outline(p,*stream[:2])
        nxt=channel_outline(p,*stream[1:])
        for a,b in [(prev[1],nxt[0]),(prev[2],nxt[3])]:
            for q in clip_poly([local(a),local(b),(0,0)],(0,-widths,span,widths)):
                include(q,p.nodes[key]['flood_m'])
        far=max(q[0] for q in samples)
        worst=min(samples,key=lambda q:q[1])
        span_m=max(4,ceil(2*(far+1))/2)
        require(worst[1]>=minimum and span_m<span,'ABUTMENT',(key,worst,span_m))
        report.append(dict(span=span_m,far=far,worst=worst,thick=th,half=widths,
                           start=t,end=along(span_m),seat=along(span_m-.6),stream=stream))
    return report


def make_bridge(p,k,name,b):
    run=CROSSINGS[k][0]
    for i,g in enumerate(bridge_limits(p,k)):
        t,end,seat,th=g['start'],g['end'],g['seat'],g['thick']
        suffix='·'+'甲乙'[i]
        deck=name+suffix
        sn=1 if k in ('PEACH_W','CUL6') else 2
        p.beam(b,deck,t,end,g['half']*2,min(t[2],end[2])-th,th+abs(t[2]-end[2]),
               'bridge','01_'+k,'FloorMask','桥板青石',
               f'中心顶 {t[2]:+.3f} → 端顶 {end[2]:+.3f} m，实厚 {mm(th)}，'
               f'{run} 贴坡替换面层，转折削拼，外角补齐',tag=k,sheet=sn)
        foot=p.nodes[k]['bed_m']-.5
        p.beam(b,name+'台座'+suffix,seat,end,g['half']*2,foot,max(seat[2],end[2])-th-foot,
               'abutment','01_'+k+'_BASE','Solid','干砌青石',
               f'外端承托 600，顶面顺板底削坡，板下 {mm(th)}，不侵汛水投影',tag=k,sheet=sn)


def scan_bridges(p,shorten=None):
    found={}
    for key in CROSSINGS:
        limits=bridge_limits(p,key)
        boards=[o for o in p.objects if o.shape=='bridge' and o.tag==key]
        base=[o for o in p.objects if o.shape=='abutment' and o.tag==key]
        require(len(boards)==len(base)==2,'BRIDGE_PAIR',key)
        for i,(g,o,seat) in enumerate(zip(limits,boards,base)):
            reach=(shorten[1] if shorten and (key,i)==(shorten[0],0) else o.w)
            g['back']=reach-seat.w-g['far']
            require(g['back']>=.4-EPS,'WET_EDGE',(key,i,g['back']))
            a,b=g['start'],g['end']
            require(abs(reach-g['span'])<.001 and o.d==2*g['half'] and
                    abs(o.z+g['thick']-min(a[2],b[2]))<.001 and
                    abs(o.z+o.h-max(a[2],b[2]))<.001 and
                    dist((seat.x,seat.y),lerp(g['seat'],b,.5))<.001 and
                    abs(seat.z+seat.h+g['thick']-max(g['seat'][2],b[2]))<.001 and
                    dist((o.x,o.y),lerp(a,b,.5))<.001 and o.yaw==seat.yaw,
                    'BRIDGE_PLAN',(key,i,o.row['id']))
            g['board'],g['abutment']=o.row['id'],seat.row['id']
        found[key]=limits
    p.work['spans']=found
    p.summary['wet_min']=min(g['worst'][1] for pair in found.values() for g in pair)

def lake(p):
    # 坎桥的定位是完成面中心，桥腹在该面以下。斜接处用喇叭口石翼接道路。
    x, y, z = p.pt('E_BR')
    spec = p.water['W3']['weir']
    l, d, t = p.land['E_BR']['size_m']
    p.slab('BR','南堤桥板', frame(x,y,l,d), z, t, mat='青灰整石')
    for k, sign in enumerate((-1,1)):
        side = '西东'[k]
        pad = (l-spec['span_m'])/2
        p.put('BR', side+'桥台', (x+sign*(l-pad)/2,y,3), (pad,d+.8,z-t-3),
              'wall','块石','Solid','01_PIER','台间净跨 12000')
        if sign < 0:
            p.put('BR','北桥栏',(x,y-2.34,z),(l,.28,1.1),'wall','青石望柱',
                  'Cutout','01_RAIL','直线净边北退 2200')
        else:
            east = p.paths['DAM'][-3]
            slope = (east[1]-y)/(east[0]-x)
            p.put('BR','桥东展宽翼石',(x+l/4,y+d/2+slope*l/4,z-t),
                  (l/2,slope*l/2+.4,t),'wing','青石','Solid','01_PIER',
                  '三角翼，按东侧斜来路放样，南缘随坡展宽，不侵净跨')
            p.beam('BR','西半南桥栏',(x-l/2,y+2.34),(x-.33,y+2.34),.28,z,1.1,
                   'wall','01_RAIL','Cutout','白石','斜接倒角')
            p.beam('BR','东翼南桥栏',(x-.33,y+2.34),(x+l/2,y+2.44+slope*l/2),.28,z,1.1,
                   'wall','01_RAIL','Cutout','白石','平行东引道，转角向外让足四米')
    p.put('BR','天然溢流石坎',(x,y,1.5),(8,4.2,4.5),'box','玄青岩','Solid','01_SILL',
          '原岩不凿闸，常水齐顶停泄')
    p.put('BR','岩唇跌水面',(x,y+3,-.6),(8,.16,7.08),'water','水雾','Open','01_FALL',
          '越堰时启用，向南入天河落潭，低水隐去')
    for i, poly in enumerate(ISLANDS):
        l,n,r,s = aabb(poly)
        p.put('SLEEP' if i==3 else 'TERRACE', ('东洲','中洲','西洲','南湾寝阁洲')[i]+'·洲床',
              (*center((l,n,r,s)),1.5),(r-l,s-n,7.5 if i==3 else 6.4),'terrain','池石植壤',
              'Solid','01_ISLET','按 001 岸线成形，包络不可作实心方盒',sheet=1)
    # 西渡船沿南北向横渡，船首靠岸。跳板在两岸陆上斜槽内转动。
    f = p.d['bridges']['WEST']
    route = p.paths['FERRY']
    bx, by, bz = p.pt('FERRY')
    h = f['deck_above_water_m']
    for i in (0,1):
        bank, end = (route[0],route[1]) if not i else (route[3],route[2])
        key = '北南'[i]
        p.beam('FERRY', key+'岸浮跳板', bank,end, f['ramp_width_m'], bz+h-.18,
               .18+abs(bz+h-bank[2]), 'deck', '01_GANGWAY','FloorMask','铁箍榆板',
               '平距 16 m，岸端铰 +0.600，浮端 +0.120 至 +0.640，伸缩搭接')
        for sign in (-1,1):
            p.put('FERRY',key+'岸系舟石'+('西' if sign<0 else '东'),
                  (bx+sign*2.45,end[1]+(-1 if not i else 1),.12),(.6,.6,1.12),
                  'round','青石','Solid','01_PIER','退跳板中线 2450')
    L, W, H = f['boat_m']
    p.put('FERRY','西渡敞篷舢板',(bx,route[1][1]+L/2,bz-f['draft_m']),
          (L,W,H),'boat','桐油舷木','Solid','01_BOAT',
          '北泊初位，吃水 600，甲板高出水面 600，横渡时封航',90)
    rx,ry,rz = p.pt('E_RIDGE')
    p.put('RIDGE','弇山古槐',(rx-6,ry+2,rz),(8,7,13.6),'tree','槐木','Cutout','01_TREE',
          '西磴支路尽头，树影与刻石分件')
    p.put('RIDGE','东临两湾刻石',(rx+3.3,ry+1.5,rz),(3.24,1.62,2.8),
          'rock','青灰岩','Solid','01_STONE','阴刻面向水，非星官',18)
    p.slab('RIDGE','槐下观景石坪',frame(rx,ry,22,14),rz,.45)
    p.ss('PUBLIC','南堤公共路',p.paths['DAM'],4,'public')
    p.ss('BANK','环池路',p.paths['RING'],4,'public')
    p.ss('UP','弇山支路',p.paths['RIDGE'],3,'public')
    p.ss('WALK','西磴',p.paths['WEST'][2:],4,'public')
    for key, b in [('PUBLIC','BR'),('BANK','PAL'),('UP','RIDGE'),('WALK','RIDGE')]:
        p.walk(b,key,'01_'+key,sheet=1)
    for k,name,b in [('PEACH_W','饮马塘西独涵','PEAR'),('CUL6','南门西独涵','PEAR'),
                     ('OLD_BR','环池旧桥','PAL'),('FRUIT_BR','送果廊水跨','PAL'),
                     ('SERVANT','翠水小桥','SERVICE'),('GREEN_BR','车道石涵','YARD')]:
        make_bridge(p,k,name,b)


HALL_X = [-711,-706,-701,-695,-690,-685]
HALL_Y = [-332,-327.5,-323,-317,-312.5,-308]
SEVEN_X = [-634,-629,-624,-619,-614,-609,-604]


def palace(p):
    """东来客线、南门内线与备宴线。廊分段收放，转角采用同标高榫接。"""
    hz = p.pt('E_HALL')[2]
    x0, y0, x1, y1 = p.rect('E_HALL')
    require((x0+2,y0+2,x1-2,y1-2)==(HALL_X[0],HALL_Y[0],HALL_X[-1],HALL_Y[-1]),
            'HALL_GRID', p.rect('E_HALL'))
    # 宝阁正面临西。东门入宾，左右绕扆。西檐两侧另开折廊。
    openings = dict(W=[(-329.75,3.6),(-320,5.2),(-310.25,3.6)],
                    E=[(-320,5.2)], S=[(-698,4.4)], N=[(-698,4.4)])
    house(p,'HALL','宝阁',(-711,-332,-685,-308),hz,openings,'01',5.45,2,
          (HALL_X,HALL_Y),roof=False)
    for side,box in zip('北南西东',[(x0,y0,x1,-327),(x0,-313,x1,y1),
                                     (x0,-327,-706,-313),(-690,-327,x1,-313)]):
        p.put('HALL','宝阁下檐·'+side,(*center(box),hz+5),(box[2]-box[0],box[3]-box[1],5.45),
              'roof','黛瓦漆木','RoofShadow','01_ROOF','下檐四片围合，天井 16000 × 14000 禁封')
    p.put('HALL','宝阁上檐挑空顶',(-698,-320,18.4),(20,18,6.6),'roof','青瓦朱梃',
          'RoofShadow','02_ROOF','上檐脊 +25.000，下檐中留 16 × 14 m 天井，无上层可站面')
    for i, x in enumerate((-706,-690)):
        for j,y in enumerate((-327.5,-312.5)):
            p.put('HALL',f'金柱 {i+1}{j+1}',(x,y,hz),(.64,.64,9.4),'pillar','丹漆楠木',
                  'Cutout','01_WALL','承上檐，中堂无柱')
    simple_contents(p,'HALL','01',hz,[
        ('九凤丹霞扆',-693.35,-320,.36,5.4,3.45,'screen','朱漆错金','主座东背，展翅分九翎'),
        ('王母主座',-695,-320,1.42,2.25,1.58,'seat','沉香木鎏金','面西向台与弇山'),
        ('碧玉盆承案',-697.65,-320,1.5,2.95,.82,'desk','黄花梨','盆底嵌圈槽'),
        ('香几北',-695,-324,1.2,.86,1.05),('香几南',-695,-316,1.2,.86,1.05)])
    p.put('HALL','碧玉盆',(-697.65,-320,hz+.82),(1.26,1.26,.43),'round','碧玉',
          'Solid','01_PROPS','净口 1100，搁承案面，禁漂浮')
    for k,y in enumerate((-326,-314)):
        for j,x in enumerate((-703.5,-692.45)):
            p.put('HALL',f'{"北南"[k]}席案 {j+1}',(x,y,hz),(4.1,1.15,.78),'desk','紫檀素漆',
                  'Solid','01_PROPS','席后通道向侧门散席')
            for sign in (-1,1):
                p.put('HALL','席垫'+str(4*k+2*j+(1 if sign<0 else 2)),(x+sign*.98,y+(-1.25 if not k else 1.25),hz),
                      (.88,.77,.18),'seat','朱纹锦','Solid','01_PROPS','面向明间')
    for i,(x,y) in enumerate([(-709,-325),(-709,-315),(-687,-325),(-687,-315)]):
        p.put('HALL',f'檐灯 {i+1}',(x,y,13.64),(.49,.49,.36),'lamp','青铜绢纱','RoofShadow',
              '01_ROOF','灯下净 4640，阴影代理留存')
    p.slab('TERRACE','瑶台石面',p.rect('E_TERRACE'),hz,.55)
    for k,sign in enumerate([-1,1]):
        for j,(a,c) in enumerate([(-749,-732),(-728,-715)]):
            p.put('TERRACE',f'{"北南"[k]}栏 {j+1}',((a+c)/2,-320+sign*7.86,hz),
                  (c-a,.28,1.15),'rail','白石','Cutout','01_RAIL','跨中断开 4 m 通宴阁')
        for i in range(5):
            p.put('TERRACE',f'架水石柱 {k+1}-{i+1}',(-746+i*7.1,-320+sign*6.4,1.5),
                  (.92,.92,6.95),'pier','青石','Solid','01_PIER','底齐池床 +1.50，上承台板，北排东端一桩埋岸')
    p.put('TERRACE','望弇山西栏',(-748.86,-320,9),(.28,16,1.15),'rail','白石','Cutout',
          '01_RAIL','临池护边，镜头局部透视')
    p.slab('TERRACE','台阁接板',(-715,-327,-711,-313),9,.44)
    for b,sign in [('NFEAST',-1),('SFEAST',1)]:
        x,y,z = p.pt('E_'+b)
        side = '北' if sign<0 else '南'
        box = frame(x,y,23,15)
        openings = ({'S':[(-729.5,3.5),(-713,3.6)]} if sign < 0
                    else {'N':[(-729.5,3.5),(-720.9,3.6)]})
        house(p,b,side+'宴阁',box,z,openings,'01',4.75,1.45)
        for j,tx in enumerate((x-5,x+5)):
            simple_contents(p,b,'01',z,[(side+f'阁筵案 {j+1}',tx,y,2.1,6.2,.76,'desk')])
            for t in (-2,0,2):
                p.put(b,f'{side}阁宾席 {j*3+2+t//2}',(tx+(1.8 if not j else -1.8),y+t,z),
                      (.88,.8,.2),'seat','绣席','Solid','01_PROPS','背向侧廊')
    # 南湾与前庭。客人从堂东院门进，曲桥接内门，后廊从院墙北侧绕过。
    house(p,'LIGHT','光碧堂',(-676.5,-289,-649.5,-275),9,
          dict(N=[(-663,4)],W=[(-286,3.6)],E=[(-283,3.6)]),'01',4.6,1.5)
    simple_contents(p,'LIGHT','01',9,[('会见主榻',-664,-278,5.2,2,.72,'seat'),
                                    ('奉茶案',-670,-281,1.4,3,.78,'desk'),
                                    ('拜匣案',-655,-281,1.4,3,.78,'desk')])
    house(p,'SLEEP','寝阁',(-711,-273,-689,-261),9,dict(W=[(-267,4)],E=[(-267,4)]),
          '01',6.2,1.4)
    simple_contents(p,'SLEEP','01',9,[('曲屏',-704,-270.25,.35,3.1,2.75,'screen'),
                                      ('寝榻',-700,-270,4.1,2.28,1.05,'seat'),
                                      ('镜台',-693,-263,2,1.05,1.32,'desk'),
                                      ('衣箱',-708,-263,2.1,.96,1.12)])
    house(p,'PAV','临水小亭',frame(-722,-250,7,7),9,{},'01',2.75,1.45,
          ([-725.5,-718.5],[-253.5,-246.5]),True)
    simple_contents(p,'PAV','01',9,[('观水石几',-722,-250,1.3,1.3,.76,'round','玉石')])
    # 同院七间，共庭西出。普通侍女院出口朝北。
    fence(p,'SEVEN','七仙女院',(-638,-296,-600,-270),9,dict(W=[(-283,4)]))
    for i,x in enumerate(SEVEN_X):
        house(p,'SEVEN',f'近侍居室 {i+1}',frame(x,-290,4.55,8),9,
              dict(S=[(x,2.2)]),f'01_R{i+1}',roof=False)
        simple_contents(p,'SEVEN',f'01_R{i+1}',9,[(f'居室 {i+1}·卧榻',x-1.05,-291.5,1.45,2.5,.62,'seat'),
                                               (f'居室 {i+1}·妆奁',x+1.25,-292,.85,1.3,1.1)])
    p.put('SEVEN','七间连檐',(-619,-290,14),(36.9,10,3.6),'roof','青瓦','RoofShadow',
          '01_ROOF','共檐分室，西门通堂后廊，不定衣色次序')
    house(p,'SEVEN','近侍公厅',frame(-619,-274.8,27,6.4),9,dict(N=[(-619,4)]),'01_COMMON')
    fence(p,'DORM','侍女院',(-632,-356,-600,-334),10,dict(N=[(-616,3.8)]))
    for j,xx in enumerate([-625,-607]):
        house(p,'DORM',f'侍女舍 {j+1}',frame(xx,-345,10,15),10,
              {('E' if j==0 else 'W'):[(-345,3.2)]},f'01_R{j+1}')
        for k,y in enumerate([-350,-346,-342,-339]):
            simple_contents(p,'DORM',f'01_R{j+1}',10,[(f'铺位 {j*4+k+1}',xx,y,3,1.4,.62,'seat')])
    house(p,'GATE','宫东门',frame(-598,-320,6,12),9,dict(E=[(-320,5.2)],W=[(-320,5.2)]),
          '01',5.8,.94)
    # 由东门两颊收至两处住院，围墙止于宫内。北廊用独立门控，不把外环路关进院内。
    for i,(a,b) in enumerate([((-598,-326),(-598,-356)),((-598,-356),(-600,-356)),
                              ((-598,-314),(-598,-270)),((-598,-270),(-600,-270)),
                              ((-638,-270),(-657,-270)),((-632,-356),(-644,-356)),
                              ((-648,-356),(-696,-356)),((-700,-356),(-706.7,-356))]):
        p.beam('PAL',f'宫垣 {i+1}',a,b,.32,9,3.9,'wall','01_EDGE_WALL','Cutout',
               '夯土灰瓦','门侧收至院墙，北侧通廊留在墙外')
    for x,title,z in [(-646,'前庭北门',10),(-698,'备宴门',9.682)]:
        for i,sign in enumerate((-1,1)):
            p.put('PAL',title+('甲' if i==0 else '乙'),(x+sign,-356,z),(2,.12,3.55),
                  'leaf','柏木包铜','VisionBlocker','01_EDGE_DOOR',
                  '向南开，守内庭，不封环池路',tag='N')
    # 南院断墙。内门和院门均有真实门洞。
    wall(p,'PAL','南院门墙',(-678.5,-300,-647,-294),9,
         dict(N=[(-663,4.4)],S=[(-663,4.4)],W=[(-297,4)],E=[(-297,4)]),
         '01_SOUTH',3.6,.34,False)
    p.beam('PAL','曲桥内门·槛',(-683,-283),(-679,-283),.24,9,.035,'sill',
           '01_INNER','FloorMask','石槛','净 4 m，门北为内廊')
    for u in (-683,-679):
        p.put('PAL','内门闩扇'+('西' if u<-681 else '东'),((u-681)/2,-283,9),(2,.12,4.25),
              'leaf','朱漆柏木','VisionBlocker','01_INNER','曲桥内门，向南开，净 3760',tag='N')
    p.ss('GUEST','宾客',p.paths['DROP']+[(-681,-320,9),(-685,-320,9),(-689,-320,9),
             (-689,-323.95,9),(-692.5,-323.95,9)],4,'guest')
    p.ss('QUEEN','王母内廊',[(-681,-283,9),(-681,-297,9),(-698,-297,9),(-698,-308,9),
                           (-698,-311,9),(-700,-313,9),(-700,-320,9)],3.6,'inner')
    p.ss('CROOK','曲桥',[(-689,-267,9),(-677,-267,9),(-677,-273,9),
                         (-681,-273,9),(-681,-283,9)],3.6,'inner')
    p.ss('PAVIL','林下石径',[(-711,-267,9),(-716,-267,9),(-718,-258,9),(-722,-253.5,9)],3,'inner')
    p.ss('INNER','堂后廊',[(-638,-283,9),(-645,-283,9),(-645,-292,9),
                         (-663,-292,9),(-681,-292,9)],3,'inner')
    p.ss('COURT','前庭至南院',[(-663,-320,9),(-663,-300,9),(-663,-289,9)],3.4,'guest')
    p.ss('HBACK','堂西门',[(-676.5,-286,9),(-681,-286,9)],3,'inner')
    p.ss('FEAST_N','北折廊',[(-711,-329.75,9),(-713,-329.75,9),(-713,-340.5,9)],3.2,'guest')
    p.ss('FEAST_S','南折廊',[(-711,-310.25,9),(-720.9,-310.25,9),(-720.9,-300.5,9)],3.2,'guest')
    p.ss('N_T','北阁登台',[(-729.5,-340.5,9),(-729.5,-328,9)],3.4,'guest')
    p.ss('S_T','南阁登台',[(-729.5,-300.5,9),(-729.5,-312,9)],3.4,'guest')
    for name,b in [('CROOK','PAL'),('INNER','PAL'),('FEAST_N','NFEAST'),('FEAST_S','SFEAST'),
                   ('N_T','NFEAST'),('S_T','SFEAST'),('PAVIL','SLEEP'),('COURT','PAL'),('HBACK','LIGHT')]:
        p.walk(b,name,'01_'+name,name in ['INNER','FEAST_N','FEAST_S'])
    p.ss('INNER_W','宝阁南内廊',p.runs['QUEEN'][1][:4],3.6,'deck')
    p.walk('PAL','INNER_W','01_INNER',True)
    p.slab('PAL','前庭东引铺地',(-685,-330,-601,-306),9)
    p.slab('YARD','东门外回车坪',p.rect('E_YARD'),9,.36)
    p.slab('YARD','落客步带',(-595.3,-322,-582,-318),9)
    for j,y in enumerate((-323,-317)):
        p.put('YARD',f'下车石标 {j+1}',(-585,y,9),(.6,.6,1.15),'round','白石','Solid',
              '01_DROP','在场边外，夹 I55 步行线，禁入车场')
    # 接回车坪东界的客道到达者沿坪外缘分时绕南，避免进到转弯包络。
    p.ss('VERGE','候行外沿',[p.paths['GUEST'][-1],(-535,-313,9),(-535,-295,9),
                           (-589,-295,9),(-589,-320,9)],3,'guest')


def north(p):
    fence(p,'SERVICE','杂役院',(-670,-519,-602,-440),16,dict(S=[(-636,4.2)]))
    for i,(name,x,y,w,d) in enumerate([('酒坊住舍',-652,-506,26,16),('庖厨住舍',-620,-506,26,16),
                                      ('器具间',-656,-459,18,14),('值房',-616,-459,18,14)]):
        house(p,'SERVICE',name,frame(x,y,w,d),16,{'S' if i<2 else 'N':[(x,3.6)]},f'01_B{i+1}')
        if i < 2:
            for j in range(5):
                simple_contents(p,'SERVICE',f'01_B{i+1}',16,[(name+f'床 {j+1}',x-9+j*4.5,y-3,2.4,4,.7,'seat')])
        else:
            simple_contents(p,'SERVICE',f'01_B{i+1}',16,[(name+'长案',x,y+2,8,1.4,.85,'desk')])
    # 杂役院院心 16，门槛 14。内 10 级与门外旧石磴连续，门墙脚作跌级。
    # 门槛按室外基准落到 +14，墙脚在坡段延至门槛两侧。
    for it in p.objects:
        if it.row['building']=='E_SERVICE' and ('杂役院S' in it.row['name'] or '杂役院·S' in it.row['name']):
            it.z -= 2
            it.row['world_cm'][2] -= 200
            it.row['local_m'][2] -= 2
    p.ss('Y_STEP','杂役内阶',[(-636,-450,16),(-636,-442,14),(-636,-440,14)],3.6,'supply')
    p.ss('LANE','两院共用便道',[(-706,-443,16),(-706,-434,13.8),(-667,-434,13.55),
                         (-636,-434,14-18/31)],3.2,'public')
    p.ss('DUTY','酒厨夹道',p.paths['SERVE'],3,'supply')
    p.ss('FRUIT','送果廊',p.paths['FRUIT'],3.5,'fruit')
    p.ss('PASS','备宴北廊',[(-708,-363,10),(-698,-363,10),(-678,-365,10.4),
                         (-636,-361,10),(-616,-361,10),(-610,-364,11)],3.6,'supply')
    p.ss('DINE','酒膳入席',[(-698,-363,10),(-698,-341,9),(-698,-332,9),(-698,-326,9),
                          (-700,-324,9),(-700,-321.8,9)],3.5,'supply')
    p.ss('AID','天厨援宴',p.paths['CHEF'][1:],3,'aid')
    p.ss('GAL','阁道',p.paths['GALLERY'][4:],4,'gallery')
    p.ss('AIDE','北廊下阶',[(-646,-361.95238,10.095238),(-646,-337,9),(-646,-320,9)],3.4,'guest')
    p.ss('MAID','侍女当值',[(-616,-356,10),(-616,-361,10)],3,'supply')
    for key,b,roof in [('LANE','POWER',False),('Y_STEP','SERVICE',False),('DUTY','SERVICE',False),
                       ('FRUIT','PAL',True),('PASS','PAL',True),('DINE','PAL',True),
                       ('AIDE','PAL',False),('GAL','PAL',True),('MAID','DORM',False)]:
        p.walk(b,key,'01_'+key,roof,1.2 if key=='GAL' else .24)
    # 南门外接口沿既有地形进入，卷棚柱避开 4 m 公共带。
    for i,x in enumerate(range(-786,-749,6)):
        for k,y in enumerate((-381.5,-376.5)):
            p.put('PAL',f'通廊明柱 {i*2+k+1}',(x,y,9.5),(.36,.36,5),'pillar','红桧',
                  'Cutout','01_FRUIT_WALL','分列公路两侧，柱间净 4640，不设扇闩')
    for i,(key,name,b) in enumerate([('KITCHEN','厨院取水','COOK'),('WINE','酒坊取水','WINE'),
                                      ('RINSE','下游洗瓮','WINE')]):
        x,y,z = p.pt(key)
        # 台外缘沿水南岸，净汛上留 0.35 m。高差由梯段接至作坊。
        edge = y+p.nodes[key]['width_m']/2
        top = p.nodes[key]['flood_m']+.35
        p.slab(b,name+'台',(x-2.25,edge,x+2.25,edge+3.6),top,.32,tag=key)
        p.ss('TAP'+str(i),name+'阶',[(x,edge+3.6,top),(x,-394.5,11)],3,'supply')
        p.walk(b,'TAP'+str(i),'01_'+key)
        if i<2:
            p.put(b,name+'汲水辘轳',(x+1.55,edge+.65,top),(.8,.85,1.56),'round','青铜榆木',
                  'Solid','01_DRAW','净桶向南，不走洗场')
        else:
            p.put('WINE','洗瓮沉渣槽',(x-1.74,edge+1.5,top),(.9,2.5,.72),'vat',
                  '石槽陶胆','Solid','01_RINSE','洗液落独槽，封底清运，不回引上游')
    # 临溪院围合。厨院东接 CHEF，不设落地阁道梯。
    fence(p,'WINE','酒坊墙',(-675,-394.5,-645,-370),11,
          dict(N=[(-653,3.5)],W=[(-382,3.6)],E=[(-382,3.6)],S=[(-660,3.6)]),'01_WINE',3.4)
    fence(p,'COOK','厨院墙',(-628,-394.5,-589,-370),11,
          dict(N=[(-600,3.6)],W=[(-382,3.6)],E=[(-385,3.6)],S=[(-616,3.6)]),'01_COOK',3.4)
    for i,(b, name, box, side, u) in enumerate([
        ('WINE','酿造间',(-673.5,-393,-658,-385),'S',-664),
        ('WINE','酒库',(-656,-392.2,-646.5,-385),'S',-653),
        ('WINE','果房',(-673.5,-379,-664,-371.5),'E',-375),
        ('COOK','灶房',(-626.5,-393,-610,-386.8),'S',-617),
        ('COOK','薪房',(-607,-392.15,-591,-387.5),'S',-600),
        ('COOK','备膳房',(-626.5,-379,-609.5,-372.2),'S',-616),
        ('COOK','食材库',(-606.5,-379,-591,-371.5),'N',-599)]):
        openings = {side:[(u,3.25)]}
        if name=='备膳房':
            openings['N']=[(u,3.25)]
        if name in ('酒库','薪房'):
            openings['N']=[(-653 if name=='酒库' else -600,3.25)]
        house(p,b,name,box,11,openings,f'01_R{i+1}',3.15,.7)
    simple_contents(p,'WINE','01',11,[('曲床',-668,-390,6.1,2.5,.92,'desk'),
             ('汲桶架',-660,-391,2.1,1.1,1.68),('封坛木架',-648,-389.45,1.3,4.3,2.45),
             ('果篮架',-671,-375.5,1.6,4,1.75),('压糟木榨',-671,-387.2,2,1.75,1.35)])
    for j in range(5):
        p.put('WINE',f'廊下大瓮 {j+1}',(-656+j*2.05,-374,11),(1.32,1.32,1.58),
              'vat','黑釉陶','Solid','01_PROPS','口盖可拆，北向取瓮')
    simple_contents(p,'COOK','01',11,[('三眼灶',-622,-391,5.6,2,1.34,'stove','灰砖铸铁'),
        ('汤釜',-613,-390,2,2,1.45,'round','青铜'),('柴垛',-594,-390,3,2.2,2.2),
        ('切配案',-622,-375.5,4.2,1.52,.94,'desk'),('试膳案',-612,-375.5,2.1,1.23,.96,'desk'),
        ('干料格架',-594,-375,1.2,5.25,2.45),('米瓮',-603,-374,1.65,1.65,1.72,'vat','白釉陶')])
    p.ss('WINERY','酒库入坊',[(-636,-382,10.4375),(-645,-382,11),(-675,-382,11),(-681,-382,11),
                          (-681,-394.5,11)],3,'supply')
    p.ss('COOKIN','援宴入厨',[(-636,-382,10.4375),(-628,-382,11),(-609,-382,11),
                            (-605,-385,11),(-589,-385,11)],3,'aid')
    p.ss('DISH','出备膳',[(-616,-382,11),(-616,-370,11),(-616,-368,10.9),(-620,-365,10.45),(-620,-361,10)],3,'supply')
    p.ss('JAR','出酒坊',[(-660,-382,11),(-660,-370,11),(-660,-363.286,10.229)],3,'supply')
    # 厨院接台穿通薪房净中，酒坊北入穿通酒库。
    for j, x in enumerate([-600,-653]):
        p.ss('DRAW'+str(j),'携桶入院',[(x,-394.5,11),(x,-382,11)],2.8,'supply')
    for i, x in enumerate((-683,-612)):
        p.put('PAL',f'北廊壁灯 {i+1}',(x,-364,14.95),(.4,.4,.42),'lamp','铜绢',
              'RoofShadow','01_PASS_ROOF','檐侧，避开廊中净空')


# ---- 园内三坡，林木按真实避让的三角行列放样，列尾均匀疏株 ----
PONDS = ['UPPER','MIDDLE','LOWER']
GROVES = [('后园','九千年','紫纹缃核',-585,-532),
          ('中园','六千年','层花甘实',-532,-458),
          ('前园','三千年','花微果小',-458,-391)]


def garden(p):
    l,n,r,s = p.rect('E_PEAR')
    require((n,s)==(GROVES[0][3],GROVES[-1][4]),'GARDEN_RANGE',(n,s))
    # 园墙依横坡分段落脚，园门与当值院门各自落锁。
    for face, x in [('西',l+.18),('东',r-.18)]:
        for j,(u,v,z) in enumerate([(-585,-553,22),(-553,-532,20),(-532,-510,18),
                                     (-510,-482,16),(-482,-478,16),(-478,-458,16),
                                     (-458,-433,13),(-433,-406,11),(-406,-391,10)]):
            if face=='东' and u==-482:
                continue
            p.put('PEAR',f'{face}墙 {j+1}',(x,(u+v)/2,z),(.36,v-u,3.3),'wall','黄土灰瓦',
                  'Cutout','01_WALL','高差处跌级，东侧门单开')
    for j,(a,b,y,z) in enumerate([(l,r,n+.18,24),(l,-842,s-.18,10),
                                 (-838,-792,s-.18,10),(-788,r,s-.18,10)]):
        p.put('PEAR','北墙' if not j else '南墙 '+str(j),((a+b)/2,y,z),(b-a,.36,3.3),
              'wall','夯土灰瓦','Cutout','01_WALL','南门以西过水，独留净 4 m 孔')
    p.put('PEAR','园墙西水眼过梁',(-840,-391.18,9.6),(4,.52,3.7),'lintel','青石',
          'Solid','01_WALL','梁下保留溪流，非人行门洞')
    for face,(x,y,z) in [('S',p.paths['FRUIT'][0]),('E',(r,-480,16))]:
        for j,sg in enumerate((-1,1)):
            p.put('PEAR',('南' if face=='S' else '东侧')+f'门第{j+1}扇',
                  (x+(sg if face=='S' else 0),y+(sg if face=='E' else 0),z),
                  (2,.12,3.8),'leaf','朱木抱钉','VisionBlocker','01_GATE',
                  '门净 3760，闭锁只断园内交通',0 if face=='S' else 90,tag=face)
    fence(p,'EARTH','土地院',(-775,-427,-749,-405),12,dict(S=[(-762,3.5)]))
    house(p,'EARTH','起居正房',frame(-762,-420,21,10),12,dict(S=[(-762,3.6)]),'01_MAIN',3.2)
    simple_contents(p,'EARTH','01_MAIN',12,[('土地卧榻',-769,-421,3.7,2,.75,'seat'),
                               ('门籍案',-757,-419,3.2,1.25,.88,'desk'),('衣柜',-754,-423,2,.8,2.1)])
    house(p,'FLOWER','花亭',frame(-791,-409,14,10),11,{},'01',3.45,1.4,
          ([-798,-794,-788,-784],[-414,-410.5,-407.5,-404]),True)
    simple_contents(p,'FLOWER','01',11,[('通报石案',-794,-409,2.6,1.4,.9,'desk','青石'),
                                       ('交篮小几',-787,-406,1.2,1.2,.84,'round','梓木')])
    fence(p,'ADMIN','管园馆',(-781.5,-478,-748.5,-456),16,
          dict(W=[(-461,3.6)],S=[(-765,3.6)],E=[(-461,3.6)]))
    for j,(name,x) in enumerate([('册籍房',-773),('仙吏值房',-757)]):
        house(p,'ADMIN',name,frame(x,-470,13,11),16,dict(S=[(x,3.6)]),f'01_R{j+1}')
        simple_contents(p,'ADMIN',f'01_R{j+1}',16,[(name+'书案',x,-471,4,1.45,.86,'desk'),
            (name+('·藏册架' if not j else '·暂宿榻'),x-4.25,-470,1.55,4,2.6 if not j else .72,
             'box' if not j else 'seat')])
    # 赏花楼居中潭西岸。东岸另搭水阁，桥在中潭北喉，观花台南临园路。
    house(p,'WATCH','赏花楼',frame(-859,-502,23,17),18,dict(E=[(-502,4)],S=[(-858,4)]),
          '01',2.24,1.4,([-870.5,-865,-861,-855,-851,-847.5],[-510.5,-505,-499,-493.5]),roof=False)
    for j,(a,b) in enumerate(PAIRS([(-870.5,-510.5),(-847.5,-510.5),(-847.5,-493.5),
                                     (-870.5,-493.5),(-870.5,-510.5)])):
        p.beam('WATCH',f'赏花楼下层环檐 {j+1}',a,b,2.8,23,2.24,'eave',
               '01_ROOF','RoofShadow','青筒瓦','仅在四周出檐，不封梯井')
    # 井口只在北侧梯身上方。下檐与上架落在四边，楼梯净空另核。
    for j, box in enumerate([(-869.5,-509.5,-848.5,-507),(-869.5,-501,-848.5,-494.5),
                             (-869.5,-507,-866.26,-501),(-854.74,-507,-848.5,-501)]):
        p.slab('WATCH',f'赏花楼上层廊板 {j+1}',box,23.4,.4,part='02_FLOOR')
    p.put('WATCH','楼上层出檐',(-859,-502,28.4),(23,17,4.82),'roof','黛瓦',
          'RoofShadow','02_ROOF','二层廊板开洞，北侧上楼')
    p.put('WATCH','观花楼梯',(-860.5,-505.5,18),(11.52,2.8,5.4),'stair','榆木','FloorMask',
          '01_STAIR','东起西登，36 × 150 / 320，入西回廊',180)
    p.slab('WATCH','观花台',(-869,-492,-847,-484),18,.56)
    simple_contents(p,'WATCH','01',18,[('望潭凭几',-852,-498,2.6,1.1,.85,'desk')])
    house(p,'PEAR','临泉亭',frame(-856,-536,10,8),22.4,{},'01_SPR',3,1,
          ([-861,-851],[-540,-532]),True)
    house(p,'PEAR','东岸水阁',frame(-788,-496,10,10),16.8,{},'01_LAKE',3.6,1,
          ([-793,-783],[-501,-491]),True)
    p.slab('PEAR','临水挑台',(-797.5,-500,-793,-492),16.8,.55)
    p.slab('PEAR','中潭北石桥',(-831,-519.8,-803,-516.2),19.8,.7)
    fence(p,'POWER','力士院',(-730.5,-516.5,-681.5,-443),16,
          dict(W=[(-480,4)],S=[(-706,4)]))
    for j,(title,x,y) in enumerate([('锄树',-717.5,-505),('修桃',-694.5,-505),
                                    ('运水',-717.5,-467),('打扫',-694.5,-467)]):
        house(p,'POWER',title+'力士舍',frame(x,y,19,14),16,
              {'S' if j<2 else 'N':[(x,3.6)]},f'01_R{j+1}')
        for sign in (-1,1):
            simple_contents(p,'POWER',f'01_R{j+1}',16,
                            [(title+('西榻' if sign<0 else '东榻'),x+sign*5,y,2.6,5.6,.65,'seat')])
    house(p,'POWER','农具水具竹篮库',frame(-706,-452,38,9),16,
          dict(N=[(-706,4)],S=[(-706,4)]),'01_TOOLS')
    for i, name in enumerate(('锄架','剪具格','净桶座','竹篮架')):
        simple_contents(p,'POWER','01_TOOLS',16,[(name,[-720,-713,-699,-692][i],-452,4,1.8,1.9)])
    p.ss('SLOPE','溪东园路',[(-790,-391,10),(-790,-403.7,11),(-790,-414.3,11),(-790,-418,11.36),(-783,-434,13),
                          (-788,-461,16),(-788,-475,16),(-786,-480,16),(-781,-480,16),(-778,-500,17.5),(-782,-518,19.2),
                          (-787,-545,21.8),(-796,-576,24)],3.6,'garden')
    for key,title,pts,width in [
        ('EARTH','土地守门',[(-790,-399,10.63),(-762,-399,11.8),(-762,-405,12)],3.2),
        ('BRANCH','力士入园',[(-706,-480,16),(-730.5,-480,16),(-737,-480,16),(-781,-480,16)],3.2),
        ('BOOK','册籍值守',[(-788,-461,16),(-781.5,-461,16),(-765,-461,16)],3.2),
        ('LAKE','东岸水阁',[(-778,-500,17.5),(-782.7,-496,16.8),(-795,-496,16.8)],3.2),
        ('BRIDGE','北喉石桥',[(-782,-518,19.2),(-803,-518,19.8),(-831,-518,19.8),
                              (-839,-518,19.2),(-840,-502,18),(-847.5,-502,18)],3.6),
        ('SPR','临泉支路',[(-839,-518,19.2),(-856,-528,21.89),(-856,-531.7,22.4),(-856,-536,22.4)],3),
        ('VIEW','登台',[(-858,-493.5,18),(-858,-489,18),(-840,-489,17.4),(-840,-502,18)],3),
        ('FRONT','下潭巡路',[(-790,-418,11.36),(-800,-418,11.6),(-823,-420,11.6),(-830,-424,11.6)],3)]:
        p.ss(key,title,pts,width,'garden')
    for key,(_,pts,w,k) in p.runs.items():
        if k=='garden':
            p.garden.append((pts,w))
            p.walk('PEAR',key,'01_'+key)
    for i,(a,b) in enumerate([((-852,-550),(-880,-546)),((-834,-550),(-802,-557)),
                              ((-819,-495),(-833,-495)),((-795,-494),(-754,-502)),
                              ((-852,-429),(-880,-426)),((-832,-429),(-811,-428))]):
        p.garden.append(([a,b],1.1))
        p.beam('PEAR',f'畦渠 {i+1}',a,b,1.1,p.pt(PONDS[i//2])[2]-.45,.45,'water',
               '01_RILL','Open','砌石水渠','潭侧分灌，末端止于畦内，路下套涵')
    plant(p)


def plant(p):
    """清册中根根有坐标。以冠投影同时让开水、道路、建筑、墙与临水台。"""
    closed = [p.rect('E_'+s) for s in ('FLOWER','ADMIN','EARTH','WATCH')]
    closed += [(-870,-493,-846,-483),(-862,-541,-850,-531),(-798,-502,-782,-490)]
    points = [p.pt(k) for k in p.reach('W6','SPRING','PEACH_SRC','CUL6')]
    lanes = [(a,b,w/2) for path,w in p.garden for a,b in PAIRS(path)]
    lanes += [(a,b,1.5) for a,b in PAIRS(points)]
    ponds = [(p.pt(k),p.nodes[k]['width_m']/2) for k in PONDS]
    left,_,right,_ = p.rect('E_PEAR')
    # 株距向下试到足额为止。利于后续调园路而不改株数。
    def free(q):
        return min([gap(q,box) for box in closed]+[dist(q,c)-r for c,r in ponds]+
                   [dseg(q,a,b)-w for a,b,w in lanes if inside(q,expand(aabb([a,b]),w+3))])
    for i,(title,age,fruit,top,bottom) in enumerate(GROVES):
        for pitch in (2.15,2.10,2.05,2.,1.95,1.9,1.85,1.80,1.75,1.7):
            rows = []
            dy = round(pitch*sqrt(3)/2,3)
            radius = min(.92,round((pitch-.12)/2,3))
            for j in range(1+floor((bottom-top-3.2)/dy)):
                y = round(top+1.6+j*dy,3)
                for k in range(ceil((right-left)/pitch)):
                    x = round(left+1.7+pitch*(k+(j%2)/2),3)
                    if x>right-1.7:
                        break
                    g = free((x,y))
                    if g>=radius+.34:
                        rows.append((x,y,g-radius))
            if len(rows)>=1200:
                break
        require(len(rows)>=1200,'PLANT_LIMIT',(title,len(rows)))
        keep = [rows[floor((j+.5)*len(rows)/1200)] for j in range(1200)]
        # 分坡插值落根。核心建筑另有平整台基，岸线与树根之间留挡坎。
        contours = [(-585,25.9),(-550,22.4),(-532,20.4),(-518,19.2),(-495,17),
                    (-480,16.5),(-458,15.8),(-429,11.8),(-409,11.1),(-391,10)]
        for j,(x,y,g) in enumerate(keep):
            z = next(a+(b-a)*(y-u)/(v-u) for (u,a),(v,b) in PAIRS(contours) if u<=y<=v)
            size = 2*radius
            item = p.put('PEAR',f'{title}·{fruit} {j+1:04d}',(x,y,z),(size,size,3.8+i*.22+(j%9)*.053),
                         'peach','桃木·'+fruit,'Cutout',f'01_GROVE{i+1}',
                         f'{age}一熟，冠幅按圆形直径，根颈落坡',yaw=(j*137+i*17)%360)
            p.trees.append(item)
        p.groves.append((title,age,fruit,pitch,radius,min(q[2] for q in keep)))


# ---- 独立层。以下几何均相对 E_DOU 的底心表达，西磴从总控折点反算。----
def D(p, u, v, h=0):
    return add(p.pt('E_DOU'),(u,v,h))


def dbox(p, box):
    return (*D(p,*box[:2])[:2],*D(p,*box[2:])[:2])


def local_gates(p, holes):
    x,y,_=p.pt('E_DOU')
    return {s:[(u+(x if s in 'NS' else y),w) for u,w in values]
            for s,values in holes.items()}


def local_cols(p, xs, ys):
    x,y,_=p.pt('E_DOU')
    return [x+i for i in xs],[y+i for i in ys]


DAN_X = [-18,-13,-7.6,-3,3,7.6,13,18]
DAN_Y = [-12,-7,-2,4,10,15,20]
TRIGRAM = [('坎','010'),('艮','001'),('震','100'),('巽','011'),
           ('离','101'),('坤','000'),('兑','110'),('乾','111')]


def dou(p):
    x,y,z = p.pt('E_DOU')
    l,w,h = p.land['E_DOU']['size_m']
    require((x,y,z,l,w,h)==(-1756,-1340,160,128,100,28) and
            p.paths['HIGH'][-1] == (x,y+w/2,z) == tuple(p.d['new_sites']['E_DOU']['reception_m']),
            'D_SITE',(x,y,z,l,w,h))
    def dh(title,bounds,holes,g,rh=3.5,e=1.15,cols=None,roof=True,base=True):
        house(p,'DOU',title,dbox(p,bounds),z,local_gates(p,holes),'01_'+g,rh,e,
              local_cols(p,*cols) if cols else None,roof=roof,base=base)
    def goods(g,rows):
        simple_contents(p,'DOU','01_'+g,z,[(a,x+u,y+v,*rest) for a,u,v,*rest in rows])
    fence(p,'DOU','崖台周墙',dbox(p,(-63.6,-49.6,63.6,49.6)),z,
          local_gates(p,dict(S=[(0,7)])),'01_OUT',3.8,False)
    dh('山门',(-10,39,10,48),dict(S=[(0,5.6)],N=[(0,5.6)]),'GATE',5.8,1.85,
       ([-10,-4,4,10],[39,48]))
    p.slab('DOU','南门引坪',dbox(p,(-11,37,11,50)),z,.34,part='01_GATE_FLOOR')
    # 出入口与前廊环通。听讲礼路、东炭路、西牧路从第一进分开。
    for key,title,xy,wide,kind in [
        ('DAO','听讲中道',[(0,50),(0,39),(0,33),(0,20),(0,10),(0,6)],4.4,'guest'),
        ('OUTER','山门外廊',[(-51,33),(-22,33),(0,33),(22,33),(51,33)],4,'supply'),
        ('CATTLE','西翼寻牛',[(-22,33),(-22,12),(-28,12),(-43,12),(-43,-19)],3.6,'inner'),
        ('HAY','牧草支廊',[(-43,12),(-51,12),(-51,3)],3.2,'inner'),
        ('FIRE','添炭东廊',[(22,33),(22,12),(22,-9),(22,-32),(16,-32),(9,-32)],3.6,'aid'),
        ('BOTTLE','丹库短廊',[(22,-32),(28,-32),(32,-32),(43,-32)],3.6,'aid'),
        ('WATCHER','值房出廊',[(22,-9),(28,-9),(32,-9),(42,-9)],3.6,'supply'),
        ('CHILD','童子入值',[(22,12),(28,12),(32,12),(42,12)],3.6,'supply'),
        ('QUIET','阁后连廊',[(-22,12),(-22,-16),(0,-16),(22,-16)],3.4,'supply'),
        ('LOTUS','坛侧过廊',[(0,-12),(0,-16),(0,-20),(0,-23)],3.4,'guest')]:
        p.ss(key,title,[D(p,u,v) for u,v in xy],wide,kind)
        if key!='DAO':
            p.walk('DOU',key,'01_'+key,True)
    dh('朱陵丹台',(-18,-12,18,20),dict(S=[(0,5.2)],N=[(0,4.3)],W=[(12.5,3.6)],E=[(12.5,3.6)]),
       'DAN',cols=(DAN_X,DAN_Y),roof=False)
    # 三层中空。二三层的廊板均按真洞分解，梯井不以全幅隐形板盖住。
    floors = [(-18,-12,18,-8),(-10.8,-8,18,-4),(-18,-8,-17.2,.76),
              (-10.8,-4,-7.2,.76),(-18,.76,-7.2,12),(7.2,-4,18,12),(-18,12,18,20)]
    p.work['floor'] = floors
    for i in range(3):
        base = z+5.4*i
        group = f'{i+1:02d}_DAN'
        if i:
            for j, box in enumerate(floors):
                p.slab('DOU',f'{i+1}层廊板 {j+1}',dbox(p,box),base,.4,part=group+'_FLOOR')
            for j,(a,b) in enumerate(PAIRS([(-7.2,-4),(7.2,-4),(7.2,12),(-7.2,12),(-7.2,-4)])):
                p.beam('DOU',f'{i+1}层井栏 {j+1}',D(p,*a),D(p,*b),.18,base,1.18,
                       'rail',group+'_WALL','Cutout','青铜木栏','挑空侧，禁止穿越')
            for j,(a,b) in enumerate(PAIRS([(-18,-12),(18,-12),(18,20),(-18,20),(-18,-12)])):
                p.beam('DOU',f'{i+1}层外槛 {j+1}',D(p,*a),D(p,*b),.32,base,1.15,
                       'rail',group+'_WALL','Cutout','丹漆栏杆','周廊外缘')
            for j,(u,v) in enumerate([(u,v) for u in DAN_X for v in DAN_Y
                                      if u in (-18,18) or v in (-12,20)]):
                p.put('DOU',f'{i+1}层檐柱 {j+1}',D(p,u,v,i*5.4),(.48,.48,5),
                      'pillar','丹漆木','Cutout',group+'_WALL','梁底 5000，逐层切换')
        if i<2:
            for j,(u,sign) in enumerate([(-15.6,-1),(-12.4,1)]):
                p.put('DOU',f'{i+1}层梯第{j+1}跑',(x+u,y-2.12,base+2.7*j),(5.76,2.8,2.7),
                      'stair','榆木踏面','FloorMask',group+'_STAIR',
                      '18 级，150 × 320，保留连续碰撞，半层平台换向',270 if sign<0 else 90)
            p.slab('DOU',f'{i+1}层折返平台',dbox(p,(-17,-8,-11,-5)),base+2.7,.32,
                   part=group+'_STAIR')
            for j,(a,b) in enumerate(PAIRS([(-20,-14),(20,-14),(20,22),(-20,22),(-20,-14)])):
                p.beam('DOU',f'{i+1}层挑檐 {j+1}',D(p,*a),D(p,*b),3.6,base+5,1.92,
                       'eave',group+'_ROOF','RoofShadow','黛瓦朱枋','立面分层，翼角上翘，不盖明间')
        else:
            p.put('DOU','朱陵丹台正脊飞檐',D(p,0,4,15.8),(43.6,39.6,8.8),'roof',
                  '青瓦贴金鸱吻','RoofShadow','03_DAN_ROOF','脊 +184.600，切顶时保留下投影')
    for i,(u,v) in enumerate([(-7.6,-4.5),(7.6,-4.5),(-7.6,12.5),(7.6,12.5)]):
        p.put('DOU',f'通高金柱 {i+1}',D(p,u,v),(.72,.72,15.8),'pillar',
              '楠木红髹','Cutout','01_DAN_WALL','避挑空边，柱贯三层')
    goods('DAN',[('太清道坛',0,0,10,6,.6,'altar','白玉石','坛南三阶，莲台同轴')])
    for i in range(3):
        p.put('DOU',f'坛南石级 {i+1}',D(p,0,4-i*.4),(4.8,.4,.15*(i+1)),'step',
              '白玉石','FloorMask','01_DAN_FLOOR','宽 4800，升坛末步接 +160.600')
    p.put('DOU','讲道莲台',D(p,0,0,.6),(4.8,4.8,1.35),'lotus','白玉鎏金','Solid',
          '01_DAN_PROPS','面南，双重仰莲，独立于丹房')
    for j,u in enumerate([-5,-2.7,2.7,5]):
        for k,v in enumerate([7.4,10.5,13.6]):
            goods('DAN',[(f'听讲蒲团 {3*j+k+1}',u,v,1.25,1.25,.22,'round','编蒲')])
    dh('八卦丹炉大堂',(-16,-44,16,-20),dict(E=[(-32,4.4)],S=[(0,4.4)]),'FIRE',5.2,1.6,
       ([-16,-10,-4,4,10,16],[-44,-39,-35,-29,-25,-20]),roof=False)
    for j,(a,b) in enumerate(PAIRS([(-16,-44),(16,-44),(16,-20),(-16,-20),(-16,-44)])):
        p.beam('DOU',f'丹房环檐 {j+1}',D(p,*a),D(p,*b),3.2,z+5,3.1,
               'eave','01_FIRE_ROOF','RoofShadow','青筒瓦','向内挑空，炉上收穹')
    goods('FIRE',[('八卦石炉座',0,-32,6.4,6.4,.68,'oct','玄武岩','八方平面，正南开炉'),
          ('添火位',-6.6,-32,1.7,2.4,.54,'stove','耐火石','从西侧送薪，开炉时退至线外'),
          ('加炭位',6.6,-32,1.7,2.4,.54,'stove','铸铁','从东廊入，不借讲堂'),
          ('炭箱',11,-40,3.6,2.4,1.25),('夹钳架',-11,-40,3.4,1.4,1.68),
          ('炉候漏刻',-12,-25,1.6,1.6,2.3,'round','青铜')])
    p.put('DOU','太清八卦炉身',D(p,0,-32,.68),(5.6,5.6,5.32),'kiln',
          '熏铜铁胎','Solid','01_FIRE_PROPS','烟颈 +166，南面炉门翻下 2400')
    p.put('DOU','南开炉门',D(p,0,-29.18,.86),(2.4,.22,2.4),'screen',
          '铁胎铜包','VisionBlocker','01_FIRE_DOOR','下翻，动作带至南 5.33 m，点火前合门')
    p.put('DOU','八角排烟穹顶',D(p,0,-32,5),(30,22,8.2),'dome','铜鳞瓦肋',
          'RoofShadow','01_FIRE_ROOF','中央挑空收至直径 3200 烟颈，随檐保影')
    p.put('DOU','烟颈风帽',D(p,0,-32,13.2),(3.2,3.2,3.1),'round','乌铜',
          'RoofShadow','01_FIRE_ROOF','顶 +176.30，避高阁正脊')
    for i,(trigram,_) in enumerate(TRIGRAM):
        a = pi*i/4+NORTH
        p.put('DOU',trigram+'位铜牌',D(p,3.65*cos(a),-32+3.65*sin(a),.012),
              (1.55,.66,.032),'trigram','铜嵌石','Open','01_FIRE_PROPS',
              '平面依后天方位，炉内巽位不推宫门朝向',45*i)
    for side,sg in [('东',1),('西',-1)]:
        box = (28,-46,60,28) if sg==1 else (-60,-46,-28,28)
        holes = {'W':[(-32,4.4),(-9,4.4),(12,4.4)]} if sg==1 else {'E':[(12,4.4)]}
        fence(p,'DOU',side+'偏院',dbox(p,box),z,local_gates(p,holes),
              '01_'+('EAST' if sg==1 else 'WEST'),3.2)
    dh('器物丹药库',(32,-43,57,-22),dict(W=[(-32,4.4)],S=[(44,3.6)]),'STORE')
    dh('二童值房',(32,-17,57,-1),dict(W=[(-9,4.4)],N=[(44,3.6)],S=[(44,3.6)]),'DUTY')
    dh('司火更衣房',(32,4,57,22),dict(W=[(12,4.4)],N=[(44,3.6)]),'CHANGE')
    goods('STORE',[('丹架',52,-32,2,13,3.4,'rack','楠木朱漆','器用合库，留前廊'),
                   ('玉瓶架',39,-39,6,2,1.6,'desk'),('葫芦托架',39,-26,5,2,1.5,'desk'),
                   ('验药石案',46,-38,4.5,1.8,.94,'desk','青石')])
    for i in range(4):
        for title,v,base,shape,mat,dia,height in [('净水玉瓶',-39,1.6,'round','温玉',.48,.88),
                                                 ('盛丹葫芦',-26,1.5,'vat','漆木',.62,1.06)]:
            p.put('DOU',f'{title} {i+1}',D(p,37.5+i,v,base),(dia,dia,height),shape,mat,
                  'Solid','01_STORE_PROPS','器具陈设位，不指定原典法宝现持')
    goods('DUTY',[('金角值案',38,-13,4,1.5,.9,'desk'),('银角值案',38,-5,4,1.5,.9,'desk'),
                  ('更次牌架',53,-10,1.3,7,2.6)])
    goods('CHANGE',[('东壁衣架',54,12,1.2,10,2.5),('换鞋榻',39,18,6,2,.68,'seat')])
    dh('青牛空栏',(-56,-41,-32,-19),dict(S=[(-43,5.6)]),'OX',4,1.5)
    dh('牧草棚',(-57,-10,-46,3),dict(S=[(-51,4)]),'HAY')
    goods('OX',[('空栏食槽',-52,-30,2.8,10,.9,'vat','青石','只留槽与系环，栏内空置'),
                ('系牛桩',-36,-35,.7,.7,1.65,'pillar'),('水槽',-44,-38,6,2,.86,'vat','青石')])
    goods('HAY',[('干草架',-54,-5,2.6,7,2.6),('叉具筒',-48,-7,1,1,1.65,'round')])
    # 镜头约束不作实体填充。边框四侧、崖下背板与自身受光分开。
    low,high = p.levels[DS]['bounds_m']
    box = low[:2]+high[:2]
    cb = p.portal['camera_bounds_xy_m']
    p.put('DOU','CameraBounds · 离恨天锚框',(*center(cb),low[2]),(cb[2]-cb[0],cb[3]-cb[1],high[2]-low[2]),
          'volume','镜头体','CameraBounds','00_BOUNDS','仅限锚点，半径 ≤ 18，禁止拾取')
    for j,(a,b) in enumerate(PAIRS(corners(expand(box,-.5))+[corners(expand(box,-.5))[0]])):
        p.beam('DOU','Gen Black · '+'北东南西'[j],a,b,1,low[2],high[2]-low[2],'volume',
               '00_SEAL','GenBlack','吸光黑','外缘互搭，封侧漏，不投向主层')
    p.put('DOU','Gen Black · 崖底',(*center(box),low[2]),(box[2]-box[0],box[3]-box[1],.5),
          'volume','吸光黑','GenBlack','00_SEAL','封底，镜头边界另设')


def elbow(p, key):
    path = p.paths[key]
    return path[-3:] if key=='CLOUD' else path[:3]


def uv_point(legs, u, v):
    a,t,b = legs
    return tuple(t[j]+u*(a[j]-t[j])/dist(a,t)+v*(b[j]-t[j])/dist(b,t) for j in range(2))


def cloud(p):
    rise,run = p.portal['flight_m']
    for key,b in [('CLOUD','CLOUD'),('HIGH','DOU')]:
        path = p.paths[key]
        legs = elbow(p,key)
        w = p.road[key]['width_m']
        ht = p.road[key]['clear_m']
        base = legs[1][2]
        half = w/2
        a1,a2 = p.portal['elbow_m']
        wall_t = p.portal['opaque_wall_m']
        group = '00_'+key
        for j,(a,c) in enumerate(PAIRS(path)):
            length_m = dist(a,c)
            rise_m = c[2]-a[2]
            if rise_m:
                steps = round(length_m/run)
                p.beam(b,f'{key} 第{j+1}折石阶',a,c,w,a[2],rise_m,'stair',group+'_FLOOR',
                       'FloorMask','錾面青石',f'{steps} 级，踢 {mm(rise)} 踏 {mm(run)}，整跑梯段，上口 {c[2]:+.3f}')
            else:
                p.beam(b,f'{key} 第{j+1}折平台',a,c,w,a[2]-.4,.4,'deck',group+'_FLOOR',
                       'FloorMask','錾面青石','同标高转角接合，禁止车驾')
        # 玄关的四周为实体，岩芯封内角，实墙上口与洞顶相交。u 指进口，v 指出口。
        def solid(title, box, height=ht, dz=0, part='WALL', shape='rockwall'):
            xy = [uv_point(legs,*q) for q in corners(box)]
            l,n,r,s = aabb(xy)
            return p.put(b,key+' '+title,((l+r)/2,(n+s)/2,base+dz),
                         (r-l,s-n,height),shape,'整岩封背','Solid',group+'_'+part,
                         'Collides With Camera，实墙实顶，不随屋面隐去',tag=key)
        t = half+wall_t
        p.slab(b,key+" 弯心整石",frame(*legs[1][:2],w,w),base,.4,part=group+"_FLOOR")
        solid('内角岩芯',(half,half,a1-half-wall_t if key=='CLOUD' else a1,a2))
        if key=='CLOUD':
            solid('进口岩隔',(a1-t,half,a1-half,a2))
            solid('外侧实墙',(-t,-t,a1+t,-half))
            solid('进口东挡',(a1+half,-half,a1+t,12))
            solid('外侧西墙',(-t,-half,-half,a2))
            solid('入门实顶',(a1-half,half,a1+half,12),1,ht,'CAP','cap')
            solid('横段实顶',(-half,-half,a1+half,half),1,ht,'CAP','cap')
            solid('接面实顶',(-half,half,half,a2),1,ht,'CAP','cap')
        else:
            solid('外侧实墙',(-t,-t,a1,-half))
            solid('外侧北墙',(-t,-half,-half,a2-half))
            solid('移交实顶',(-half,-half,a1,half),1,ht,'CAP','cap')
            solid('转角实顶',(-half,half,half,a2),1,ht,'CAP','cap')
        q = p.pt('I23') if key=='CLOUD' else p.pt('OTHER')
        # 门套分在移交面两侧，各占承接层 2500。侧石贴岩替换同位岩皮，不另缩洞。
        yy=q[1]+(1.25 if key=='CLOUD' else -1.25)
        for j,sg in enumerate((-1,1)):
            p.put(b,key+' 云门'+('西' if not j else '东')+'抱框石',(q[0]+sg*2.75,yy,q[2]),
                  (1.5,2.5,5),'rockwall','凿纹青岩','Solid',group+'_WALL',
                  '洞侧石与岩体布尔并集，禁透视',tag=key)
        p.put(b,key+' 云门压顶岩',(q[0],yy,q[2]+5),(7,2.5,3),'cap','整岩','Solid',
              group+'_CAP','厚 3000，洞顶 +5，单边取半，交接无槛',tag=key)
        # 实际移交面为 4×5，预载体向各层内侧延伸 6 m。
        p.put(b,key+' 预载与回退界',(q[0],q[1]+(3 if key=='CLOUD' else -3),q[2]),(4,6,5),
              'volume','逻辑触发','Open',group+'_PRE','整队过面切换，未就绪留在封闭段，回退撤销')


# ---- 施工校验：只以同一批实物、折点和截面计算。负例不依赖 Python assert 开关。----
def check_row(p, row):
    schema = p.d['object_schema']
    require(set(row)==set(schema['required'])==set(schema['properties']), 'FIELDS',row.get('id'))
    for k, spec in schema['properties'].items():
        v = row[k]
        if 'enum' in spec:
            require(v in spec['enum'],'ENUM',k)
        kind = spec.get('type')
        if kind=='string':
            require(isinstance(v,str) and v.strip() and re.fullmatch(spec.get('pattern',r'.+'),v),
                    'STRING',k)
        elif kind=='number':
            require(type(v) in (float,int) and spec['minimum']<=v<spec['exclusiveMaximum'],'NUMBER',k)
        elif kind=='array':
            require(type(v) is list and len(v)==3 and all(type(x) in (int,float) for x in v),'VECTOR',k)
    require(all(type(i) is int and i>0 for i in row['size_mm']),'SIZE',row['id'])
    b = p.land[row['building']]
    require(row['sublevel']==b['sublevel'] and row['zone']==b['zone'] and
            row['sheet'] in SHEETS and row['arch_style']==b['arch_style'] and
            row['id'].startswith(ZONE+'-'+row['building'][2:]+'-') and
            row['fade_group'].startswith(b['fade_group']+'_'), 'OBJECT_LAYER',row['id'])
    for u,v,w in zip(row['world_cm'],b['world_cm'],row['local_m']):
        require(exact(u,10)==exact(v,10)+exact(w),'OBJECT_MM',row['id'])


def verify_objects(p):
    seen = set()
    for it in p.objects:
        o = it.row
        check_row(p,o)
        require(o['id'] not in seen,'DUPLICATE',o['id'])
        seen.add(o['id'])
        lo,hi = p.levels[o['sublevel']]['bounds_m']
        if o['building']=='E_DOU' and not o['fade_group'].startswith('FG_TG_E_DOU_00_'):
            l,n,r,s = p.rect('E_DOU')
            lo, hi = (l,n,lo[2]),(r,s,p.pt('E_DOU')[2]+p.land['E_DOU']['size_m'][2])
        require(all(inside(q,expand((*lo[:2],*hi[:2]),.001)) for q in it.poly()) and
                lo[2]<=it.z and it.z+it.h<=hi[2]+EPS,'OBJECT_EXTENT',(o['id'],it.box,it.z+it.h))
        require(list(map(mm,(it.x,it.y,it.z)))==[exact(a,10) for a in o['world_cm']] and
                list(map(mm,(it.w,it.d,it.h)))==o['size_mm'] and it.yaw==o['yaw_deg'],
                'OBJECT_DRAW',o['id'])
    require(len(seen)>=120 and {o.row['building'] for o in p.objects}==set(p.land),
            'OBJECT_COVER',p.serial)
    lo,hi=p.d['architecture']['GAR']['clear_m']
    for b,name,box,z,cut,group in p.room:
        require(lo<=cut<=hi and cut==p.land['E_'+b].get('clear_m',5),'BEAM',name)
    require(all(w-2*t>=1.9 and h>=2.7 for _,_,_,_,_,w,t,h in p.door),'DOORS','逐扇净宽高')
    p.summary['rows']=len(seen)


def approaches(p):
    """路中心、有效口、来向和铺装逐件关联。已在院内铺就的面层不重复出件。"""
    specs=[('文昌客道','YARD','GUEST',1,1),('单车坡','YARD','COACH',2,2),
           ('西渡南岸接道','FERRY','FERRY',3,1),('天厨外援便路','COOK','CHEF',0,2)]
    for name,b,key,start,sheet in specs:
        route=p.road[key]
        for i,(a,c) in enumerate(PAIRS(p.paths[key][start:]),1):
            title=f'{name}·{i:02}'
            h=.32 if key=='COACH' else .24
            note=(f'{key}，沿轴 {csv(a)} 至 {csv(c)} m，铺面厚 {mm(h)}，'
                  '涵桥与场地相交处齐边接茬，不叠面')
            p.beam(b,title,a,c,route['width_m'],min(a[2],c[2])-h,h+abs(c[2]-a[2]),
                   'deck','01_'+key,'FloorMask','青石铺面',note,sheet=sheet)
    for key,b in [('VERGE','YARD'),('DISH','COOK'),('JAR','WINE'),
                  ('WINERY','WINE'),('COOKIN','COOK')]:
        # 院内只作导航线。室外有标高差的接段分别铺到底，室内续接各房地栿。
        title,path,width,_=p.runs[key]
        for i,(a,c) in enumerate(PAIRS(path),1):
            if key!='VERGE' and a[2]==c[2]:
                continue
            p.beam(b,f'{title}·接坡 {i}',a,c,width,min(a[2],c[2])-.2,.2+abs(c[2]-a[2]),
                   'deck','01_'+key,'FloorMask','錾面石','放样中心线 '+csv(a)+' → '+csv(c)+' m，随坡削接')
    for i,(a,c) in enumerate(PAIRS(p.runs['DAO'][1]),1):
        if i==1 or i==4 or i==5:
            continue
        p.beam('DOU',f'山门中道 {i}',a,c,4.4,a[2]-.24,.24,'deck','01_DAO','FloorMask',
               '青石','接外廊，贯山门与讲堂')
    p.slab('DOU','南门进深石槛',dbox(p,(-2.2,48.3,2.2,50)),160,.24,part='01_DAO')
    p.slab('PEAR','东岸水阁探水台',(-796.5,-499.2,-793.3,-492.8),16.8,.36,part='01_LAKE_FLOOR')
    for j,y in enumerate((-498.5,-493.5)):
        z=p.nodes['MIDDLE']['bed_m']
        p.put('PEAR',f'水阁台下石脚 {j+1}',(-795.8,y,z),(.54,.54,16.44-z),
              'pier','青石','Solid','01_LAKE_PIER','西挑端在中潭，脚顶抵台板，水在台下')
    # 南宴阁落在水内，北宴阁落在实岸。四跨两排柱脚与梁面完全相接。
    floor=next(it for it in base_items(p,'SFEAST') if it.shape=='floor')
    for j,y in enumerate([floor.y-6.6,floor.y+6.6]):
        for i in range(5):
            x=floor.x+(i-2)*5.1
            z=p.nodes['YAO']['bed_m']
            p.put('SFEAST',f'南宴阁水柱 {j+1}-{i+1}',(x,y,z),(.86,.86,floor.z-z),
                  'pier','青石','Solid','01_PIER','承阁底栿，二排五列，排距 13200、列距 5100')
    # 桥身过水部分双支点落床，岸上段由岸台承托。
    for j,x in enumerate((-686.5,-683.8)):
        for i,sign in enumerate((-1,1)):
            z=p.nodes['YAO']['bed_m']
            p.put('PAL',f'曲桥东出桥桩 {j+1}-{i+1}',(x,-267+sign*1.35,z),(.5,.5,9-.24-z),
                  'pier','石笼木桩','Solid','01_CROOK_PIER','起步排埋洲缘，次排入水，桥板下承托，贴岸转折处接石座')


def channel_outline(p,a,b):
    """入界前先沿来水法线齐切。同一轮廓供总平、放样记录和断面比对。"""
    def edge(k):
        w=p.nodes[k]
        r=1.5 if w.get('kind')=='pond' else w['width_m']/2
        upstream={'H09':'DRINK','H10':'GREEN_SRC','H01':'SOURCE'}.get(k)
        u,v=(p.pt(upstream),p.pt(k)) if upstream else (p.pt(a),p.pt(b))
        vx,vy=normal(u,v,r)
        return add(p.pt(k),(vx,vy)),add(p.pt(k),(-vx,-vy))
    right0,left0=edge(a)
    right1,left1=edge(b)
    return [right0,right1,left1,left0]


def join_check(p,move=None):
    """从实际下料件、斜裁边、河渠水面重建本片贴合面。接口净高同时按沿线构造复核。"""
    data={}
    def record(k,j,identifier,xy,z,base,high,left,right,ref):
        x,y=xy
        pts=[(x,y,z),(*left,base),(*right,base),(*right,high),(*left,high)]
        face=[tuple(map(mm,q)) for q in pts]
        target=p.sections[k][j]
        require(face==target,'AS_BUILT_MM',(k,identifier,face,target))
        dx,dy=face[2][0]-face[1][0],face[2][1]-face[1][1]
        a,b=map(p.pt,ref)
        d=dist(a,b)
        require(abs((b[0]-a[0])*dx+(b[1]-a[1])*dy)/d<=1 and
                (b[0]-a[0])*dy-(b[1]-a[1])*dx>0,'TANGENT',k)
        data.setdefault(k,[]).append(dict(item=identifier,world_mm=face,
                tangent_m=[round(b[0]-a[0],6),round(b[1]-a[1],6)]))
    def item(name):
        return next(it for it in p.objects if it.row['name']==name)
    # 按构件长向放样。平台 I55 从东往西接，故其局部 +X 是来向的反向。
    for k,j,name,position,sg,thick,top,road in [
        ('I03',0,'文昌客道·01',-1,1,.24,True,'GUEST'),
        ('I07',0,'单车坡·01',-1,1,.32,True,'COACH'),
        ('I08',0,'西磴·01',-1,1,.24,True,'WEST'),
        ('I09',0,'西渡南岸接道·01',1,1,.24,True,'FERRY'),
        ('I22',0,'西磴·01',1,1,.24,False,'WEST'),
        ('I23',0,'CLOUD 第7折平台',1,1,.4,True,'CLOUD'),
        ('I23',1,'HIGH 第1折平台',-1,1,.4,True,'HIGH'),
        ('I47',0,'单车坡·03',1,1,.32,True,'COACH'),
        ('I49',0,'西磴·02',1,1,.24,False,'WEST'),
        ('I55',0,'落客步带',1,-1,.2,True,'DROP')]:
        o=item(name)
        theta=radians(o.yaw)
        if move and k==move[0]:
            o=copy.copy(o)
            o.x+=move[1]
        def at(dy):
            return xyrot(o.x,o.y,theta,position*o.w/2,sg*dy)
        q=at(0)
        base=o.z+(o.h if top else thick)
        clear=p.ports[k]['clear_m']
        require(p.road[road]['clear_m']>=clear and p.road[road]['width_m']==o.d,'SECTION_SIZE',k)
        if k=='I23':
            cap=item(road+' 云门压顶岩')
            require(mm(cap.z)==mm(base+clear) and all(inside(t,cap.box) for t in (at(-2),at(2))),
                    'CLOUD_SOFFIT',road)
        record(k,j,o.row['id'],q,base,base,base+clear,at(-o.d/2),at(o.d/2),p.ports[k]['direction_refs'])
    o=item('阁道界内斜裁板')
    end=gal_head(p,p.road['GALLERY']['width_m'])
    top=o.z+o.h
    require(item('阁道界内斜裁檐').z+1>=top+p.road['GALLERY']['clear_m'],'I06_HEAD',top)
    record('I06',0,o.row['id'],lerp(end[-1],end[0],.5),top,top,top+p.road['GALLERY']['clear_m'],
           end[-1],end[0],['GAL_W','I06'])
    for k,a,b in [('H01','H01','FERRY'),('H02','SPLIT','H02'),('H04','SPLIT','H04'),
                  ('H09','H09','PEACH_W'),('H10','H10','GREEN_BR')]:
        outline=channel_outline(p,a,b)
        left,right=(outline[3],outline[0]) if a==k else (outline[2],outline[1])
        n=p.nodes[k]
        record(k,0,a+' / '+b,lerp(left,right,.5),p.pt(k)[2],n['bed_m'],n['flood_m']+.8,
               left,right,p.ports[k]['direction_refs'])
    require(set(data)==set(PORTS),'FACE_COUNT',list(data))
    p.work['as_built']=data

def verify_ports(p, ports):
    for k in PORTS:
        m=ports[k]
        a,b=map(p.pt,m['direction_refs'])
        dx,dy=map(mm,normal(a,b,m['width_m']/2))
        faces=[]
        for i,end in enumerate(m['ends']):
            origin=tuple(map(exact,p.d['sublevels'][end['sublevel']]['origin_m']))
            point=add(origin,end['local_mm'])
            target=m['target_m'] if i and k=='I23' else p.pt(k)
            require(point==tuple(map(exact,target)),'SEAM_MM',(k,i,point))
            x,y,z=point
            if m['kind']=='water':
                z=exact(p.nodes[k]['bed_m'])
            high=z+exact(m['clear_m'])
            face=[(x-dx,y-dy,z),(x+dx,y+dy,z),(x+dx,y+dy,high),(x-dx,y-dy,high)]
            actual=[add(origin,t) for t in end['section_local_mm']]
            require(face==actual,'SEAM_EDGE',(k,i,actual))
            faces.append([point]+face)
        shift=tuple(map(exact,m.get('translation_m',(0,0,0))))
        require([add(a,shift) for a in faces[0]]==faces[1], 'SEAM_MM',k)
        p.sections[k]=faces
    require({k for k in PORTS if p.ports[k]['kind']=='water'}=={'H01','H02','H04','H09','H10'},
            'WATER_FACE', PORTS)
    for key in ['COACH','GUEST','DAM','DROP','CHEF','FERRY','RIDGE','WEST','RING','FRUIT',
                'GALLERY','SERVE','CLOUD','HIGH']:
        for a,b in PAIRS(p.paths[key]):
            require(abs(grade(a,b))<=p.road[key]['grade_max_pct']+EPS,'GRADE',(key,a,b))


def water_test(p, crest, chain, mouths, head):
    n=p.nodes
    w=p.water['W3']['weir']
    base=p.pt('YAO')[2]
    flood=n['YAO']['flood_m']
    high=n['PLUNGE']['flood_m']
    gap_m=crest-high
    require(gap_m>=w['min_drop_to_flood_m'] and high<crest,'BACKWATER',gap_m)
    require(base==crest==p.pt('SILL')[2] and flood>n['SILL']['flood_m']>crest and
            max(0,base-crest)==0 and isclose(flood-crest,.6),'WEIR_MODE',crest)
    free=head-n['SILL']['flood_m']
    require(free>=w['min_freeboard_m'] and w['road_m']==p.pt('E_BR')[2]
            and head==w['road_m']-p.land['E_BR']['size_m'][2],'SOFFIT',free)
    require(chain.index('RINSE')>max(chain.index('WINE'),chain.index('KITCHEN')) and
            chain.index('KITCHEN')<chain.index('SERVANT')<chain.index('WINE'),'POLLUTION',chain)
    for path in [chain,p.reach('W3','BROOK','H09','YAO'),p.reach('W6','SPRING','PEACH_SRC','YAO'),
                 p.reach('W1','RIVER','H01','H02'),['SPLIT','H04']]:
        for a,b in PAIRS(path):
            require(p.pt(a)[2]>p.pt(b)[2] and n[a]['flood_m']>n[b]['flood_m'] and
                    n[a]['bed_m']<p.pt(a)[2], 'FLOW',(a,b))
    bank_gap=min(dist(p.pt(a),p.pt(b))-(n[a]['width_m']+n[b]['width_m'])/2
                 for a,b in itertools.combinations(mouths,2))
    require(len(set(mouths))==3 and bank_gap>=p.d['isolation']['separate_inlets_m'] and
            all(list(p.pt(a)[:2]) in p.pool for a in mouths),'MIX_INLET',bank_gap)
    for key,run in [('PEACH_W','RING'),('CUL6','RING'),('OLD_BR','RING'),('SERVANT','SERVE'),
                    ('FRUIT_BR','FRUIT'),('GREEN_BR','COACH')]:
        deck=next(t for t in p.paths[run] if dist(t,p.pt(key))<EPS)
        thick,minimum,_=p.d['hydraulic_crossings'][run+'/'+key]
        gap_h=deck[2]-thick-n[key]['flood_m']
        require(gap_h>=minimum-EPS,'BRIDGE_HEIGHT',key)
        p.work[key]=[deck[2],thick,gap_h]
    for i,isle in enumerate(ISLANDS):
        require(all(in_poly(q,p.pool) for q in isle),'ISLAND_EDGE',(i,isle))
        for other in ISLANDS[:i]:
            require(not overlap(aabb(isle),aabb(other)),'ISLAND_JOIN',i)
    require(in_poly(p.pt('E_SLEEP'),ISLANDS[3]) and in_poly(p.pt('E_PAV'),ISLANDS[3])
            and not in_poly(p.pt('E_LIGHT'),p.pool),'SLEEP','寝阁与光碧堂')
    for o in base_items(p,'SLEEP','PAV'):
        if o.shape in ('floor','wall','pillar'):
            require(all(in_poly(q,ISLANDS[3]) for q in o.poly()),'ISLAND_SUPPORT',o.row['id'])
    p.summary.update(drop=gap_m,free=free,inlet=bank_gap)


def ferry_test(p):
    f=p.d['bridges']['WEST']
    ship=p.d['navigation']
    channel=p.nodes['FERRY']
    path=p.paths['FERRY']
    depth=p.pt('FERRY')[2]-channel['bed_m']
    slopes=[]
    for lev in [p.pt('FERRY')[2],channel['flood_m']]:
        for a,b in [(path[0],path[1]),(path[3],path[2])]:
            require(dist(a,b)==f['landing_run_m'] and a[2]==f['bank_m'],'RAMP',a)
            slopes.append(100*abs(a[2]-lev-f['deck_above_water_m'])/dist(a,b))
    l,w,h=f['boat_m']
    require(dist(*path[1:3])==channel['width_m']==24 and max(slopes)<=f['grade_max_pct'] and
            f['berth_m'][0]-l>=2 and f['berth_m'][1]-w>=1 and f['corridor_m']>=max(l+2,ship['lane_m'])
            and f['ramp_width_m']>=2.8 and f['sky_m']>=max(h,ship['ship_lwh_m'][2])+ship['top_margin_m']
            and depth>=max(f['draft_m']+.5,ship['draft_m']+ship['bottom_margin_m']),
            'FERRY_LIMIT',slopes)
    require(ship['lane_m']>=ship['ship_lwh_m'][1]+2*ship['bank_margin_m'],'SHIP','通航净带')
    p.summary.update(ramps=slopes[::2],depth=depth,keel=depth-f['draft_m'])


def rays(p, key, legs, replacement=None):
    """对真实墙块作线段裁剪。正向与反向各 11×11。另验连续截面中点余深。"""
    width=p.road[key]['width_m']
    a,t,b=legs
    half=width/2
    if dist(a,t)<EPS or dist(t,b)<EPS:
        raise Invalid('SIGHT',key)
    walls=[o.box for o in p.objects if o.shape=='rockwall' and o.tag==key and o.z<=t[2]
           and o.z+o.h>=t[2]+p.road[key]['clear_m']]
    if replacement is not None:
        walls=replacement
    # 掠过墙面不是穿过实体。把射线相交测试内退 1 微米，避免共边端点假阳性。
    walls=[expand(box,-1e-6) for box in walls]
    approaches=[add(a,normal(a,t,half*(i/5-1))) for i in range(11)]
    departures=[add(b,normal(t,b,half*(i/5-1))) for i in range(11)]
    depth=inf
    hits=[]
    for s,g in [(approaches,departures),(departures,approaches)]:
        rays_hit=0
        for start,end in itertools.product(s,g):
            if any(intersects(start,end,box) for box in walls):
                rays_hit+=1
            mid=lerp(start,end,.5)
            depth=min(depth,dseg(mid,a,t)-half,dseg(mid,t,b)-half)
        hits.append(rays_hit)
    if replacement is not None:
        require(hits==[0,0],'STRAIGHT_TEST',(key,hits))
    require(hits==[121,121],'SIGHT',(key,hits))
    require(depth>=5-EPS,'SIGHT_DEPTH',(key,depth))
    lengths=p.portal['elbow_m']
    require([dist(a,t),dist(t,b)]==lengths==[16,16] and a[2]==t[2]==b[2] and
            sum((a[i]-t[i])*(b[i]-t[i]) for i in (0,1))==0 and
            depth>=p.portal['opaque_wall_m']>=1.2,'ELBOW',key)
    return depth,hits


def solid_corner(p,key,loss=0):
    # 两侧截面连续取点的弦中点集合在 [7,9]²。向外再扩 5 m 的方形必须处处有通高岩体。
    legs=elbow(p,key)
    r=p.road[key]['width_m']/2
    span=dist(*legs[:2])
    half=(span-r)/2
    lo,hi=half-5,(span+r)/2+5
    zone=aabb([uv_point(legs,*q) for q in corners((lo,lo,hi,hi))])
    rocks=[expand(it.box,-loss) for it in p.objects if it.tag==key and it.shape=='rockwall'
           and it.z<=legs[1][2] and it.z+it.h>=legs[1][2]+p.road[key]['clear_m']
           and it.row['camera_rule']=='Solid' and overlap(it.box,zone)]
    coords=[sorted({zone[i],zone[i+2]}|
            {c for rect in rocks for c in rect[i::2] if zone[i]<c<zone[i+2]}) for i in (0,1)]
    for (l,h),(n,b) in itertools.product(*[list(PAIRS(cs)) for cs in coords]):
        require(any(inside(((l+h)/2,(n+b)/2),rect) for rect in rocks),'CORE_GAP',(key,l,h,n,b))
    require(mm(half-r)==5000,'CORE_RESERVE',key)

def portal_test(p):
    d=p.portal
    cloud_end=p.paths['CLOUD'][-1]
    sky=p.paths['HIGH']
    shift=p.ports['I23']['translation_m']
    require(add(cloud_end,shift)==sky[0] and
            add(sky[0],[-q for q in shift])==cloud_end and
            p.paths['CLOUD'][-2][1]>cloud_end[1] and sky[1][1]<sky[0][1] and
            all(p.road[k]['width_m']==4 and p.road[k]['clear_m']==5 for k in ['CLOUD','HIGH']),
            'PORT_SHIFT',shift)
    counts=[]
    for key in ('CLOUD','HIGH'):
        p.work[key]=rays(p,key,elbow(p,key))
        solid_corner(p,key)
        rise,tread=d['flight_m']
        for a,b in PAIRS(p.paths[key]):
            if b[2]!=a[2]:
                count=round(dist(a,b)/tread)
                require(mm(dist(a,b))==mm(tread)*count and mm(b[2]-a[2])==mm(rise)*count,'STAIR',key)
                counts.append(count)
        # 洞内中线可带队通行，不能把横封的实墙误判为防穿帮成功。
        for a,b in PAIRS(elbow(p,key)):
            for it in p.objects:
                if it.shape=='rockwall' and it.tag==key:
                    require(segment_box(a,b,it.box)>=2-EPS,'TUNNEL_CLOSED',it.row['name'])
    require(counts==[80,100,100],'COUNT',counts)
    require(all(isclose(z1-z0,36*.15) for z0,z1 in PAIRS([160,165.4,170.8])),
            'DAN_RISERS','环廊升层')
    lo,hi=p.levels[DS]['bounds_m']
    cb=d['camera_bounds_xy_m']
    border=min(cb[0]-lo[0],cb[1]-lo[1],hi[0]-cb[2],hi[1]-cb[3])
    require(p.levels[DS]['mode']=='isolated' and not d['crossfade_visible'] and d['gen_black']
            and d['visible_sets']==[['A','B','C','D','E','F'],['EX']] and
            border>=d['camera_inset_m']>=22 and d['camera_radius_m']<=18 and
            sum(it.row['camera_rule']=='GenBlack' for it in p.objects)==5 and
            all(inside(q,cb) for q in sky+corners(p.rect('E_DOU'))),'CAMERA',cb)
    require(not any(overlap(r,(-7.2,-4,7.2,12)) or overlap(r,(-17,-8,-11,.76))
                    for r in p.work['floor']),'ATRIUM','明间、梯井')
    require(mm(36*.15)==5400 and mm(18*.32)==5760 and 5.4-.4>=4.6,'DAN_STAIR','回廊')
    p.summary.update(steps=counts,border=border)


def closed_test(p, barrier=None):
    # 两端门禁全部删除。按实测断面建图，不把未相接的投影交叉当作可换道节点。
    lines=[p.paths['GUEST'][:3],p.paths['DAM'],p.paths['WEST'][2:],
           p.paths['FERRY'],p.paths['RING']]
    locked=[o.box for o in p.objects if o.shape=='leaf' and o.row['sublevel']==YA]
    if barrier:
        locked.append(barrier)
    links=defaultdict(set)
    for pts in lines:
        for a,b in PAIRS(pts):
            if not any(segment_box(a,b,box)<.6 for box in locked):
                links[a].add(b)
                links[b].add(a)
    visited=set()
    stack=[p.pt('WEN_FORK')]
    while stack:
        node=stack.pop()
        if node in visited:
            continue
        visited.add(node)
        stack.extend(links[node]-visited)
    wanted=[p.pt(k) for k in ('I03','E_BR','I49','I09')]+p.paths['FERRY'][:2]+p.paths['RING']
    require(all(q in visited for q in wanted),'CLOSED_ROAD',[q for q in wanted if q not in visited])
    trace=lines[0]+lines[1][1:]+[lines[2][-1]]+[lines[3][1]]
    p.work['public']=trace
    p.summary['public']=length(trace)


def local_box_gap(a,b,o):
    """对全开门扇按保守内占厚度计算，其他构件转回本地矩形。"""
    if o.shape=='leaf':
        s=-1 if o.row['name'].endswith(('甲','西','1扇')) else 1
        forward=1 if o.tag in ('N','W') else -1
        if o.tag in ('N','S'):
            box=frame(o.x+s*o.w/2,o.y+forward*o.w/2,2*o.d,o.w)
        else:
            box=frame(o.x+forward*o.w/2,o.y+s*o.w/2,o.w,2*o.d)
        return segment_box(a,b,box)
    def tf(q):
        return xyrot(0,0,-radians(o.yaw),q[0]-o.x,q[1]-o.y)
    return segment_box(tf(a),tf(b),frame(0,0,o.w,o.d))


def verify_feet(p):
    kinds=set('wall pillar rail desk seat box screen round stove oct rockwall rack vat pier leaf rock altar'.split())
    obstacles=[it for it in p.objects if it.shape in kinds]
    for key,(name,path,wide,kind) in p.runs.items():
        closest=(inf,'')
        for a,b in PAIRS(path):
            broad=expand(aabb([a,b]),6)
            for o in obstacles:
                if o.z>=max(a[2],b[2])+2.7 or o.z+o.h<=min(a[2],b[2])+.04:
                    continue
                if not inside((o.x,o.y),expand(broad,max(o.d,o.w))):
                    continue
                closest=min(closest,(local_box_gap(a,b,o),o.row['name']))
        minimum = 2 if key=='PUBLIC' else 1.4
        usable = min(wide,closest[0]*2)
        require(usable>=2*minimum-EPS,'AISLE',(key,closest))
        p.work['clear_'+key]=(usable,closest[1])
    # 顶宽 1100、高 2100 的携物者。边长 1900 的扁担取转角包络圆。
    envelope=hypot(1.9,1.1)/2
    p.summary['carry']=min(p.work['clear_'+k][0]/2 for k in
                            ['DUTY','DISH','FRUIT','PASS','DINE','JAR','FIRE','BOTTLE'])-envelope
    require(p.summary['carry']>=.28,'LOAD',p.summary['carry'])
    for key in ('GUEST','QUEEN','DINE'):
        points=p.runs[key][1]
        box=p.rect('E_HALL')
        require(inside(points[-1],box),'HALL_ACCESS',key)
    for key in ('FIRE','CATTLE','BOTTLE'):
        for a,b in PAIRS(p.runs[key][1]):
            require(segment_box(a,b,dbox(p,(-18,-12,18,20)))>=1.8,'COURT_CROSS',key)
    # 开炉扇翻下后的南向最远点与南墙之间仍留退出带。
    furnace=next(o for o in p.objects if o.row['name']=='南开炉门')
    edge=furnace.y+furnace.d/2+furnace.h
    inner=D(p,0,-20.2)[1]
    require(inner-edge>6 and all(not overlap(dbox(p,(-3,-29,-3+6,-23.5)),o.box)
            for o in p.objects if o.row['name'] in ('添火位','加炭位','炭箱','夹钳架')),
            'FIRE_ARC',edge)
    p.summary['fire']=inner-edge


def coach_loop(p):
    v=p.d['vehicle']
    step=v['step_m']
    r=v['turn_radius_m']
    x,y,_=p.paths['COACH'][-1]
    heading=pi/2
    poses=[(x,y,heading)]
    for factor, sign in [(1,1),(5,-1),(1,1)]:
        length_m=pi*r*factor/3
        count=ceil(length_m/step)
        for j in range(count):
            a=heading+sign*length_m/count/r
            x+=sign*r*(sin(a)-sin(heading))
            y+=sign*r*(cos(heading)-cos(a))
            heading=a
            poses.append((x,y,heading))
    return poses


def outline(p, pose):
    v=p.d['vehicle']
    rear,front,h=v['rear_m'],v['front_m'],v['width_m']/2
    return [xyrot(*pose,u,w) for u,w in [(-rear,-h),(front,-h),(front,h),(-rear,h)]]


def coach_test(p, width, height):
    v=p.d['vehicle']
    path=p.paths['COACH'][2:]
    require(all(a[0]==path[0][0] and b[1]>a[1] for a,b in PAIRS(path)), 'DRIVE_LINE',path)
    pitch=max(abs(grade(a,b)) for a,b in PAIRS(path))/100
    require(pitch*100<=v['max_grade_pct'] and max(v['rear_m'],v['front_m'])*pitch<=v['pitch_allowance_m'],
            'PITCH',pitch)
    lat=(width-v['width_m'])/2
    above=height-v['height_m']-v['pitch_allowance_m']
    require(lat>=v['margin_m'],'NARROW',lat)
    require(above>=v['headroom_m'],'LOW',above)
    for sep in p.d['grade_separations']:
        if sep['route']=='GALLERY' and sep['over'] in ('CHEF','COACH'):
            def line_z(run):
                q=sep['xy_m']
                for a,b in PAIRS(p.paths[run]):
                    if dseg(q,a,b)<EPS:
                        return lerp(a,b,dist(a,q)/dist(a,b))[2]
                raise Invalid('CROSS',run)
            free=line_z('GALLERY')-line_z(sep['over'])-sep['thickness_m']
            require(free>=sep['min_clear_m'],'GAL_HEAD',sep)
            p.summary[sep['over']]=free
    require(any(dseg(q,a,b)<EPS and abs(lerp(a,b,dist(a,q)/dist(a,b))[2]-q[2])<EPS
                for a,b in PAIRS(path) for q in p.paths['CHEF']),
            'SHIFT','天厨与车道需分时')
    poses=coach_loop(p)
    rear,front,hw=v['rear_m'],v['front_m'],v['width_m']/2
    radius=hypot(max(rear,front),hw)
    err=v['step_m']*.5*(1+radius/v['turn_radius_m'])
    left,top,right,bottom=p.rect('E_YARD')
    x,y,_=path[-1]
    ring=[(x-width/2,y-12),(x+width/2,y-12),(x+width/2,top),(right,top),
          (right,bottom),(left,bottom),(left,top),(x-width/2,top)]
    require(in_poly(poses[0],ring) and dist(poses[0],poses[-1])<EPS and
            abs(sin(poses[-1][2])+1)<EPS,'LOOP_CLOSE',poses[-1])
    body=(-rear,-hw,front,hw)
    worst=(inf,)
    for i,(cx,cy,alpha) in enumerate(poses):
        def unrot(a):
            return xyrot(0,0,-alpha,a[0]-cx,a[1]-cy)
        for u,t in PAIRS(ring+[ring[0]]):
            if dseg((cx,cy),u,t)>radius+worst[0]:
                continue
            g=segment_box(unrot(u),unrot(t),body)
            if g<worst[0]:
                worst=(g,i,u,t)
    require(worst[0]-err>=v['margin_m'],'TURN',worst)
    # 直线双向取较长前悬。坡道清空礼车、援宴人员交叉的同高路口。
    reach=max(rear,front)
    sweep=(x-hw,path[0][1]-reach,x+hw,y+reach)
    for k,vv in p.land.items():
        if vv['kind'] in ('building','site','wall','gate'):
            require(not overlap(expand(sweep,v['margin_m']),p.rect(k)), 'CAR_BUILD',k)
    wait=next(row[1:] for row in p.d['chariot_controls']['COACH']['staging_m'] if row[0]=='E_YARD')
    require(wait[0]>=rear+front+2*v['margin_m'] and wait[1]>=2*hw+2*v['margin_m'],
            'STAGE',wait)
    # 踏凳在车身朝西的一侧。I55 是场边的步行交接线，不让车轴驶到线外。
    gate=p.pt('I55')
    i_stop=min((i for i,q in enumerate(poses) if q[0]<x and sin(q[2])>.7),
               key=lambda i:abs(xyrot(*poses[i],0,hw)[1]-gate[1]))
    foot=xyrot(*poses[i_stop],0,hw)
    require(left==gate[0] and abs(foot[1]-gate[1])<1.5 and foot[0]>left and
            all(inside(q,p.rect('E_YARD')) for q in outline(p,poses[i_stop])),'DROP',foot)
    p.work.update(poses=poses,ring=ring,hit=worst,stop=i_stop,foot=foot)
    p.summary.update(turn=worst[0]-err,sample=err,lat=lat,head=above,pitch=100*pitch,
                     poses=len(poses),drop_len=dist(foot,gate))


def check_trees(p):
    groups=Counter()
    grid=defaultdict(list)
    least=inf
    for t in p.trees:
        ix,iy=floor(t.x/3),floor(t.y/3)
        for j in (-1,0,1):
            for k in (-1,0,1):
                for c in grid[ix+j,iy+k]:
                    least=min(least,hypot(t.x-c.x,t.y-c.y)-(t.w+c.w)/2)
        grid[ix,iy].append(t)
        zone=next(title for title,_,_,n,s in GROVES if n<t.y<s)
        require(t.row['name'].startswith(zone),'TREE_ZONE',t.row['id'])
        groups[zone]+=1
    require(least>.1 and sorted(groups.values())==[1200]*3 and min(q[-1] for q in p.groves)>=.34,
            'TREE_COUNT',(groups,least))
    p.summary['crown']=least
    # 桥下最高点取中潭北喉上游一侧，按实桥全宽 3.6 m 的北缘算。
    a,b=p.pt('UPPER'),p.pt('MIDDLE')
    t=(-519.8-a[1])/(b[1]-a[1])
    water=lerp([p.nodes['UPPER']['flood_m']],[p.nodes['MIDDLE']['flood_m']],t)[0]
    # 两岸台地间局部抬拱：北喉标高和厚度从清册取，禁止把潭心标高代入。
    bridge=next(o for o in p.objects if o.row['name']=='中潭北石桥')
    p.summary['garden_free']=bridge.z-water
    require(bridge.z-water>=.6,'GARDEN_CLEAR',(bridge.z,water))


def flood_platforms(p,move=None):
    positions=[]
    for key in ['KITCHEN','WINE','RINSE']:
        it=next(o for o in p.objects if o.tag==key and o.shape=='floor')
        x=move if move is not None and key=='RINSE' else it.x
        positions.append((x,it))
    r=positions[-1]
    # 整台投影必须分开。流向从东往西，先核实实体相对次序，再对照各自岸线。
    require(all(a-ia.w/2>b+ib.w/2 for (a,ia),(b,ib) in PAIRS(positions)),'TAP_ORDER',positions)
    for x,o in positions:
        node=p.nodes[o.tag]
        xy=p.pt(o.tag)
        require(x==xy[0] and mm(o.box[1]-xy[1])==mm(node['width_m']/2) and
                mm(o.z+o.h-node['flood_m'])==350,'TAP_ANCHOR',o.row['id'])
    sediment=next(o for o in p.objects if o.row['name']=='洗瓮沉渣槽')
    require(all(inside(q,r[1].box) for q in sediment.poly()) and
            mm(sediment.z)==mm(r[1].z+r[1].h),'RINSE_BIN',sediment.row['id'])


def check_joins(p):
    """同时查分层、坡台、托底和受柱网限制的共享段。"""
    floors={'SLOPE':'花亭','SPR':'临泉亭','LAKE':'东岸水阁'}
    for key,name in floors.items():
        pad=next(o for o in p.objects if o.row['name']==name+'·地栿')
        for a,b in PAIRS(p.runs[key][1]):
            if intersects(a,b,expand(pad.box,-.001)):
                require(mm(a[2])==mm(b[2])==mm(pad.z+pad.h),'SLOPE_TRIP',(key,a,b))
    void=(-706,-327,-690,-313)
    low=[o for o in base_items(p,'HALL') if o.row['name'].startswith('宝阁下檐')]
    require(len(low)==4 and all(not overlap(o.box,void) for o in low)
            and sum(o.w*o.d for o in low)==30*28-16*14,'HALL_VOID','宝阁下檐')
    for it in (o for o in p.objects if o.shape=='pier'):
        if it.row['building']=='E_PAL':
            other=next(o for o in p.objects if o.row['name']=='曲桥·01')
        else:
            title={'E_TERRACE':'瑶台石面','E_SFEAST':'南宴阁·地栿','E_PEAR':'东岸水阁探水台'}[it.row['building']]
            other=next(o for o in p.objects if o.row['name']==title)
        require(all(inside(q,other.box) for q in it.poly()) and mm(it.z+it.h)==mm(other.z),
                'PILE',it.row['id'])
    a,b=p.paths['FRUIT'][1:3]
    base=next(o for o in p.objects if o.row['name']=='环池路·04')
    roof=next(o for o in p.objects if o.row['name']=='送果廊廊顶·02')
    columns=[o for o in p.objects if o.row['name'].startswith('通廊明柱')]
    throat=min(2*segment_box(a,b,o.box) for o in columns)
    require([a,b]==p.paths['RING'][3:5] and dist(a,b)==42 and len(columns)==14 and
            mm(throat)==4640 and base.d==4 and base.w==42 and mm(base.z+base.h)==mm(a[2]) and
            mm(roof.z-a[2])==5000 and all(inside(q,expand(roof.box,.001)) for o in columns for q in o.poly())
            and not any(o.row['name']=='送果廊·02' for o in p.objects),'SHARED_LANE',throat)
    # 从各支路端点反投影到接线，在三维而非只有平面上对接。
    joins=[('LANE',-1,'DUTY'),('Y_STEP',-1,'DUTY'),('DUTY',-1,'PASS'),('FRUIT',-1,'PASS'),
           ('DINE',0,'PASS'),('DISH',-1,'PASS'),('JAR',-1,'PASS'),('WINERY',0,'DUTY'),
           ('COOKIN',0,'DUTY'),('AID',-1,'COOKIN'),('GAL',-1,'PASS'),('AIDE',0,'PASS'),
           ('MAID',-1,'PASS'),('CROOK',-1,'QUEEN'),('INNER',-1,'QUEEN'),('VERGE',-1,'GUEST'),
           ('COURT',0,'GUEST'),('HBACK',-1,'QUEEN'),('BRANCH',-1,'SLOPE'),('BRIDGE',0,'SLOPE'),
           ('VIEW',-1,'BRIDGE'),('SPR',0,'BRIDGE'),('LAKE',0,'SLOPE'),('BOOK',0,'SLOPE'),
           ('FRONT',0,'SLOPE'),('EARTH',0,'SLOPE'),('HAY',0,'CATTLE'),('CATTLE',0,'OUTER'),
           ('FIRE',0,'OUTER'),('WATCHER',0,'FIRE'),('CHILD',0,'FIRE'),('BOTTLE',0,'FIRE'),
           ('QUIET',0,'CATTLE'),('QUIET',-1,'FIRE')]
    for branch,end,run in joins:
        pt=p.runs[branch][1][end]
        require(any(dseg(pt,a,b)<.001 and abs(pt[2]-lerp(a,b,dist(a,pt)/dist(a,b))[2])<.001
                    for a,b in PAIRS(p.runs[run][1])), 'JOIN_XYZ',(branch,pt,run))
    p.summary['joins']=len(joins)


def check_verge(p):
    v=p.d['vehicle']
    r=v['width_m']/2
    body=(-v['rear_m'],-r,v['front_m'],r)
    pts,w=p.runs['VERGE'][1:3]
    min_g=inf
    for pose in p.work['poses']:
        local=[xyrot(0,0,-pose[2],q[0]-pose[0],q[1]-pose[1]) for q in pts]
        min_g=min(min_g,min(segment_box(a,b,body) for a,b in PAIRS(local)))
    clearance=min_g-w/2-p.summary['sample']
    require(clearance>=v['margin_m'],'VERGE',clearance)
    p.summary['verge']=clearance
    # 阁道的中心断面之外，把整个矩形车道和天厨路裁到投影内，再验最小净高。
    over=p.runs['GAL'][1]
    for run in ('COACH','CHEF'):
        minimum=inf
        for i,(a,b) in enumerate(PAIRS(over)):
            poly=gal_head(p,4) if not i else strip(a,b,2)
            for c,d in PAIRS(p.paths[run]):
                theta=atan2(d[1]-c[1],d[0]-c[0])
                half=p.road[run]['width_m']/2
                proj=[xyrot(0,0,-theta,x-c[0],y-c[1]) for x,y in poly]
                for s,u in clip_poly(proj,(0,-half,dist(c,d),half)):
                    q=xyrot(*c[:2],theta,s,u)
                    z=lerp(a,b,dist(a,nearest(q,a,b))/dist(a,b))[2]
                    gap_m=z-1.2-lerp(c,d,s/dist(c,d))[2]
                    minimum=min(minimum,gap_m)
        require(p.road[run]['clear_m']<=minimum<inf,'OVERPASS',run)
        p.summary['full_'+run]=minimum

def verify(p):
    chain=p.reach('W5','GREEN','H10','YAO')
    mouths=['NW_IN','P_IN','NE_IN']
    w=p.water['W3']['weir']
    width=min(p.road['COACH']['width_m'],p.ports['I07']['width_m'],p.ports['I47']['width_m'])
    height=min(p.road['COACH']['clear_m'],p.ports['I07']['clear_m'],p.ports['I47']['clear_m'])
    verify_ports(p,p.ports)
    join_check(p)
    verify_objects(p)
    water_test(p,w['crest_m'],chain,mouths,w['soffit_m'])
    scan_bridges(p)
    ferry_test(p)
    portal_test(p)
    closed_test(p)
    verify_feet(p)
    check_trees(p)
    check_doors(p)
    check_storage(p)
    coach_test(p,width,height)
    check_verge(p)
    flood_platforms(p)
    check_joins(p)
    def reject(label,expected,func,*args):
        try:
            func(*args)
        except Invalid as e:
            require(e.code==expected,'WRONG_FAILURE',(expected,str(e)))
            p.failures.append((label,expected))
        else:
            raise Invalid('MUTATION_ESCAPED',label)
    reject('I07 单车坡面层中心偏移 1 mm','AS_BUILT_MM',join_check,p,('I07',.001))
    ports=copy.deepcopy(p.ports)
    ports['I07']['ends'][1]['local_mm'][0]+=1
    reject('I07 中心东移 1 mm','SEAM_MM',verify_ports,p,ports)
    ports=copy.deepcopy(p.ports)
    ports['H04']['ends'][0]['section_local_mm'][2][2]+=1
    reject('H04 一侧洞顶抬高 1 mm','SEAM_EDGE',verify_ports,p,ports)
    for key in ('CLOUD','HIGH'):
        a,t,b=elbow(p,key)
        # 把入口拉到出口反向延长线上，通廊不再有挡在视线中的内角实体。
        straight=[tuple(2*t[i]-b[i] for i in range(3)),t,b]
        # 负例重建两片平行侧壁，把原 L 廊角背一并撤走。
        side=[]
        for sign in (-1,1):
            delta=normal(straight[0],b,sign*(p.road[key]['width_m']+p.portal['opaque_wall_m'])/2)
            side.append(aabb(strip(add(straight[0],delta),add(b,delta),p.portal['opaque_wall_m']/2)))
        reject(key+' 直筒玄关前后向各漏 121 线','SIGHT',rays,p,key,straight,side)
    reject('云门岩芯各边内缩 1 mm 留缝','CORE_GAP',solid_corner,p,'CLOUD',.001)
    reject('坎降到落潭汛水下 10 mm','BACKWATER',water_test,p,
           p.nodes['PLUNGE']['flood_m']-.01,chain,mouths,w['soffit_m'])
    reject('环池旧桥首段缩回 4 m','WET_EDGE',scan_bridges,p,('OLD_BR',4))
    reject('车道石涵北段缩回 5.5 m','WET_EDGE',scan_bridges,p,('GREEN_BR',5.5))
    reject('桥底压至 +6.90 m','SOFFIT',water_test,p,w['crest_m'],chain,mouths,6.9)
    moved=list(chain)
    moved.remove('RINSE')
    moved.insert(moved.index('KITCHEN'),'RINSE')
    reject('洗瓮移至厨台上游','POLLUTION',water_test,p,w['crest_m'],moved,mouths,w['soffit_m'])
    reject('仅将洗瓮台实物移到厨院以东','TAP_ORDER',flood_platforms,p,p.pt('KITCHEN')[0]+6)
    reject('园泉误接西涧口','MIX_INLET',water_test,p,w['crest_m'],chain,
           ['NW_IN','NW_IN','NE_IN'],w['soffit_m'])
    reject('双闭门后再横封石桥','CLOSED_ROAD',closed_test,p,frame(*p.pt('E_BR')[:2],1,6))
    reject('车道喉口收至 4.0 m','NARROW',coach_test,p,4,height)
    reject('阁下限高降至 5.60 m','LOW',coach_test,p,width,5.6)
    obj=next(o.row for o in p.objects if o.row['name']=='讲道莲台')
    reject('莲台错落主层','OBJECT_LAYER',check_row,p,dict(obj,sublevel=YA))
    wrong=copy.deepcopy(obj)
    wrong['local_m'][1]+=.001
    reject('莲台局部 Y 偏 1 mm','OBJECT_MM',check_row,p,wrong)


# ---- 毫米图纸。所有点直接落到纸上，无运行时缩放文字、白片盖线或外引字体。----
INK='#163c40'
DARK='#102f34'
PALE='#577476'
RULE='#92aaa3'
GRID='#bacac3'
BG='#f7f5ec'
PAPER='#fffdf6'
BONE='#e6ebdf'
RED='#aa392b'
OCHRE='#996020'
GOLD='#bf8c42'
RUST='#c8703c'
FLESH='#fbebd5'
STONE='#ddded0'
WOOD='#efd7ac'
WATER='#b9e0dc'
BLUE='#0e6583'
SEA='#207e7a'
GREEN='#47714e'
FOAM='#e1f1ec'
PLUM='#74547b'
ROSE='#f3dad0'
TINT='#ebf0e0'
GROVE_INK=['#665079','#a4423b','#a56523']
GROVE_FILL=['#e7dfe7','#f6dfd5','#f6eacb']
COLORS=dict(guest=OCHRE,inner=PLUM,public=GREEN,supply=RED,fruit=RED,
            aid=BLUE,gallery=PLUM,garden=OCHRE,deck=PALE)


def fmt(x):
    return f'{x:.3f}'.rstrip('0').rstrip('.') or '0'


def xylist(pts):
    return ' '.join(f'{fmt(x)},{fmt(y)}' for x,y in pts)


def text_width(s,size,bold=False):
    # 中文字面按全角，拉丁窄字、标点另给略有冗余的估算。交付还须 Edge 实测。
    return sum(1.015 if ord(c)>255 else .37 if c in ' .,:ilI|\'!/' else .95 if c in 'MW@'
               else .66 if c in '0123456789-' else .76 for c in s)*size*(1.018 if bold else 1)


class Space:
    def __init__(self):
        self.lines=defaultdict(list)
        self.words=defaultdict(list)

    @staticmethod
    def squares(b):
        for i in range(floor(b[0]/36),floor(b[2]/36)+1):
            for j in range(floor(b[1]/36),floor(b[3]/36)+1):
                yield i,j

    def segment(self,a,b,w):
        for k in self.squares(expand(aabb([a,b]),w/2)):
            self.lines[k].append((a,b,w))

    def word(self,bb):
        for k in self.squares(bb):
            self.words[k].append(bb)

    def free(self,bb):
        for k in self.squares(bb):
            if any(overlap(bb,q) for q in self.words[k]):
                return False
            if any(intersects(a,b,expand(bb,w/2)) for a,b,w in self.lines[k]):
                return False
        return True


class Paper:
    def __init__(self,p,idx,W,H,title,subtitle,series):
        self.p,self.id,self.w,self.h=p,SHEETS[idx-1],W,H
        self.content=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}mm" height="{H}mm" '
                      f'viewBox="0 0 {W} {H}" role="img" aria-labelledby="ttl desc" '
                      'font-family="Microsoft YaHei, SimHei, sans-serif" stroke-linejoin="round" '
                      'stroke-linecap="round">',
                      f'<title id="ttl">{self.id}　{title}</title><desc id="desc">{subtitle}。'
                      f'K8 天宫 / GAR，母版 {p.hash[:12]}。</desc>']
        info={'zone':ZONE,'sheet':self.id,'contract':p.hash,
              'sublevels':[YA,DS] if idx==4 else [YA],
              'unit':'mm','datum':'base-centre','positive_xy':'East, South'}
        if idx==1:
            info['seam_order']=['center','left_low','right_low','right_high','left_high']
            info['faces_world_mm']=p.sections
            info['as_built']=p.work['as_built']
            info['oblique_crossings_m']=p.work['spans']
            info['islands_world_mm']=[[[mm(x),mm(y)] for x,y in q] for q in ISLANDS]
            info['shore_world_mm']=[[mm(x),mm(y)] for x,y in p.pool]
        if idx==4:
            info['elbows_world_mm']={k:[list(map(mm,q)) for q in elbow(p,k)] for k in ['CLOUD','HIGH']}
            info['I23_delta_mm']=list(map(mm,p.ports['I23']['translation_m']))
            info['portal']=p.portal
        self.content.append('<metadata>'+html.escape(json.dumps(info,ensure_ascii=False),quote=False)+'</metadata>')
        self.space=Space()
        self.frames=[]
        self.section='board'
        self.bound=(0,0,W,H)
        self.queue=[]
        self.polyrect((0,0,W,H),BG)
        self.polyrect((10,10,W-10,H-10),'none',INK,1.2,'frame')
        self.polyrect((15,15,W-15,H-15),'none',GOLD,.38,'frame')
        self.start('title',(15,15,W-15,103))
        self.polyrect((21,21,89,89),RED)
        self.text(55,53,'天宫',25,PAPER,'middle',True)
        self.text(110,44,title,27,DARK,'start',True)
        self.text(112,79,subtitle,11,PALE)
        self.text(W-580,44,'K8     /     02     建筑施工图',13,INK,'start',True)
        self.text(W-580,78,series,10,PALE)
        self.polyrect((W-261,21,W-21,89),INK)
        self.text(W-141,53,self.id,26,PAPER,'middle',True)
        self.end()
        self.start('stamp',(16,H-69,W-16,H-15))
        self.line([(23,H-65),(W-23,H-65)],INK,.95,'frame')
        self.text(32,H-39,'K8   /   钟山天庭     西北苑囿     ·     TG-E     02',11,INK,'start',True)
        self.text(W*.31,H-39,'上北下南    +X 东    +Y 南    +Z 上     /     平面尺寸 mm     标高与坐标 m     纸面 100% 读比例',9,PALE)
        self.text(W-34,H-39,f'{W} × {H} mm     /     {p.d["contract_version"]}     {p.hash[:12]}     /     {idx:02}   共 04',10,INK,'end',True)
        self.end()

    def start(self,key,bb):
        self.bound=bb
        self.section=key
        require(all(inside(q,(0,0,self.w,self.h)) for q in corners(bb)), 'PANEL_BOUNDS',key)
        for k,other in self.frames:
            require(not overlap(bb,other),'PANEL_INTERSECT',(k,key))
        self.frames.append((key,bb))
        self.content.append(f'<g id="{self.id}-{key}" data-panel="{csv(bb," ")}">')

    def panel(self,key,bb,title,scale='',north=False):
        self.start(key,bb)
        l,n,r,s=bb
        self.polyrect(bb,PAPER,RULE,.6,'frame')
        self.polyrect((l,n,r,n+39),BONE)
        self.polyrect((l,n,l+41,n+39),INK)
        self.text(l+20,n+18.5,key,14,PAPER,'middle',True)
        self.text(l+55,n+18.5,title,12.8,INK,'start',True)
        if north:
            x=r-25
            self.poly([(x,n+5),(x+7,n+33),(x,n+26),(x-7,n+33)],INK)
            self.poly([(x,n+9),(x,n+24),(x-4,n+29)],PAPER)
            self.text(x-18,n+19,'北',8.2,INK,'end',True)
        if scale:
            self.text(r-(71 if north else 15),n+19,scale,9.4,RED,'end',True)
        self.line([(l,n+39),(r,n+39)],RULE,.5,'frame')

    def end(self):
        for x,y,label,size,color,dx,dy,bold in self.queue:
            self.place(x,y,label,size,color,dx,dy,bold)
        self.queue=[]
        self.content.append('</g>')

    def finish(self):
        svg='\n'.join(self.content+['</svg>'])+'\n'
        root=ET.fromstring(svg)
        require(len(list(root.iter('{http://www.w3.org/2000/svg}text')))>80,'EMPTY_SHEET',self.id)
        return svg

    def record(self,pts,stroke,w,role):
        if not stroke or stroke=='none':
            return ''
        for a,b in PAIRS(pts):
            self.space.segment(a,b,w)
        return f' stroke="{stroke}" stroke-width="{fmt(w)}" data-check="{role}"'

    def polyrect(self,box,fill='none',stroke=None,w=.6,role='building',extra=''):
        x,y,r,b=box
        require(r>x and b>y,'RECT',(self.section,box))
        pts=corners(box)
        attr=self.record(pts+[pts[0]],stroke,w,role)
        self.content.append(f'<rect x="{fmt(x)}" y="{fmt(y)}" width="{fmt(r-x)}" '
                            f'height="{fmt(b-y)}" fill="{fill}"{attr}{extra}/>')

    def poly(self,pts,fill='none',stroke=None,w=.65,role='building',extra=''):
        attr=self.record(pts+[pts[0]],stroke,w,role)
        self.content.append(f'<polygon points="{xylist(pts)}" fill="{fill}"{attr}{extra}/>')

    def line(self,pts,color=INK,w=.6,role='detail',dash=''):
        attr=self.record(pts,color,w,role)
        marker=f' stroke-dasharray="{dash}"' if dash else ''
        self.content.append(f'<polyline points="{xylist(pts)}" fill="none"{attr}{marker}/>')

    def arrow(self,a,b,color=INK,w=.88,tip=4,role='movement'):
        self.line([a,b],color,w,role)
        angle=atan2(b[1]-a[1],b[0]-a[0])
        self.poly([b,xyrot(*b,angle,-tip,-tip*.49),xyrot(*b,angle,-tip,tip*.49)],color,color,.18,role)

    def text(self,x,y,s,size=7,color=INK,align='start',bold=False):
        label=html.escape(str(s))
        b=' font-weight="700"' if bold else ''
        self.content.append(f'<text x="{fmt(x)}" y="{fmt(y+.325*size)}" fill="{color}" '
                            f'font-size="{fmt(size)}" text-anchor="{align}"{b}>{label}</text>')
        width=text_width(str(s),size,bold)
        shift={'start':.5,'middle':0,'end':-.5}[align]*width
        self.space.word(frame(x+shift,y,width+size*.3,size*1.76))

    def place(self,x,y,label,size,color,dx,dy,bold):
        # 有限范围内择空，找不到必须重排，不漏标、不用遮罩遮掉图线。
        for scale in [1,.9,.8,.7]:
            fs=size*scale
            w,h=text_width(label,fs,bold)+fs*.55,fs*1.85
            step=max(1.6,min(5,fs*.52))
            nx,ny=ceil(dx/step),ceil(dy/step)
            limit=expand(self.bound,-3)
            for m in range(max(nx,ny)+1):
                for j in range(-min(m,ny),min(m,ny)+1):
                    if abs(j)==m:
                        xx=range(-min(m,nx),min(m,nx)+1)
                    else:
                        xx=(-m,m) if m<=nx else ()
                    for i in xx:
                        cx,cy=x+i*step,y+j*step
                        bb=frame(cx,cy,w,h)
                        if (inside(bb[:2],limit) and inside(bb[2:],limit)
                                and cy>self.bound[1]+42+h/2 and self.space.free(bb)):
                            self.text(cx,cy,label,fs,color,'middle',bold)
                            return
        raise Invalid('LABEL_SPACE',(self.id,self.section,x,y,label,size,dx,dy))

    def label(self,x,y,s,size=8,color=INK,dx=34,dy=22,bold=True):
        self.queue.append((x,y,str(s),size,color,dx,dy,bold))

    def scale(self,x,y,unit,count,span):
        # x,y 为起点和基线，span 是每格的实际米数。
        for i in range(count):
            a=x+i*unit
            self.polyrect((a,y-5,a+unit,y),INK if i%2==0 else PAPER,INK,.45,'scale')
        for j in (0,1,count):
            self.text(x+j*unit,y+9,num(j*span)+(' m' if j==count else ''),6,INK,'middle')

    def key(self,x,y,color,txt,fs=7.6):
        self.line([(x,y),(x+19,y)],color,2.2,'legend')
        self.text(x+26,y,txt,fs,INK,'start',True)

    def table(self,x,y,widths,rows,rh=19,fs=7,highlight=(),right=(),colors=None):
        w=sum(widths)
        for i,row in enumerate(rows):
            top=y+i*rh
            fill=INK if not i else FLESH if i in highlight else (TINT if i%2==0 else PAPER)
            self.polyrect((x,top,x+w,top+rh),fill)
            at=x
            require(len(row)==len(widths),'COLUMNS',row)
            for j,(room,value) in enumerate(zip(widths,row)):
                txt=str(value)
                bold=not i or not j or i in highlight
                sz=min(fs,fs*(room-7)/max(1,text_width(txt,fs,bold)))
                require(sz>=4.1,'TABLE_FONT',(txt,sz,room))
                color=(colors or {}).get((i,j),PAPER if not i else RED if i in highlight else INK)
                self.text(at+(room-4 if j in right else 4),top+rh*.47,txt,sz,color,
                          'end' if j in right else 'start',bold)
                at+=room
        self.polyrect((x,y,x+w,y+rh*len(rows)),'none',RULE,.38,'frame')

    def note(self,x,y,title,lines,fs=8,skip=17,color=RED):
        self.text(x,y,title,fs*1.27,color,'start',True)
        for j,line in enumerate(lines):
            self.text(x,y+skip*(j+1)+3,line,fs,INK)


class View:
    """平面投影。offset 为所选米制坐标落在纸上的确切位置。"""
    def __init__(self,s,x,y,ref,scale=100):
        self.s,self.x,self.y,self.ox,self.oy,self.k=s,x,y,ref[0],ref[1],1000/scale

    def q(self,pt):
        return self.x+(pt[0]-self.ox)*self.k,self.y+(pt[1]-self.oy)*self.k

    def box(self,bb):
        return (*self.q(bb[:2]),*self.q(bb[2:]))

    def rect(self,box,*a,**kw):
        self.s.polyrect(self.box(box),*a,**kw)

    def line(self,pts,*a,**kw):
        self.s.line([self.q(q) for q in pts],*a,**kw)

    def poly(self,pts,*a,**kw):
        self.s.poly([self.q(q) for q in pts],*a,**kw)

    def mark(self,pt,name,size=8,color=INK,dx=32,dy=23,bold=True):
        self.s.label(*self.q(pt),name,size,color,dx,dy,bold)

    def dimx(self,pts,y,ref=None,fs=6):
        xs=[self.q((a,0))[0] for a in pts]
        yy=self.q((0,y))[1]
        self.s.line([(xs[0]-3,yy),(xs[-1]+3,yy)],PALE,.36,'dimension')
        for x in xs:
            other=self.q((0,ref))[1] if ref is not None else yy+5
            self.s.line([(x,yy-4),(x,other)],PALE,.32,'dimension')
            self.s.line([(x-1.7,yy+1.7),(x+1.7,yy-1.7)],INK,.72,'dimension')
        for i,(a,b) in enumerate(PAIRS(xs)):
            label=str(mm(pts[i+1]-pts[i]))
            font=min(fs,(b-a-3)/3.6)
            self.s.label((a+b)/2,yy-fs*1.23,label,font,INK,min(39,max(0,(b-a)*.5-font*2)),0,False)

    def dimy(self,pts,x,ref=None,fs=6):
        ys=[self.q((0,a))[1] for a in pts]
        xx=self.q((x,0))[0]
        self.s.line([(xx,ys[0]-3),(xx,ys[-1]+3)],PALE,.36,'dimension')
        for y in ys:
            other=self.q((ref,0))[0] if ref is not None else xx+5
            self.s.line([(xx-4,y),(other,y)],PALE,.32,'dimension')
            self.s.line([(xx-1.7,y+1.7),(xx+1.7,y-1.7)],INK,.72,'dimension')
        for i,(a,b) in enumerate(PAIRS(ys)):
            label=str(mm(pts[i+1]-pts[i]))
            font=min(fs,(b-a-2)/1.85)
            self.s.label(xx-5-text_width(label,font)/2,(a+b)/2,label,font,INK,0,
                         min(40,max(0,(b-a)*.5-font)),False)

    def grid(self,xs,ys,offset=2.5,fs=6,show=True,west=None):
        # 编号从西向东，字母自北向南。尺寸界线止于轴端。
        x0,y0=xs[0],ys[0]
        k=self.k
        for j,values in enumerate([xs,ys]):
            for i,u in enumerate(values):
                a=(u,y0) if not j else (x0,u)
                b=(u,ys[-1]+offset*.4) if not j else (xs[-1]+offset*.4,u)
                cx,cy=self.q(a)
                rr=fs*1.12
                start=(cx,cy-offset*k-rr*2) if not j else (cx-(west or offset)*k-rr*2,cy)
                end=(start[0],start[1]+rr) if not j else (start[0]+rr,start[1])
                self.s.poly(ellipse(start,rr,rr,20),PAPER,PALE,.46,'axis')
                self.s.text(*start,str(i+1) if not j else chr(65+i),fs,INK,'middle',True)
                self.s.line([end,self.q(b if show else a)],RULE,.32,'axis','7 2 1 2')
        self.dimx(xs,y0-offset*.54,None,fs*.93)
        self.dimy(ys,xs[-1]+3.65 if west else x0-offset*.54,None,fs*.93)

    def section(self,code,a,b,vertical=False):
        for pos,sign in ((a,1),(b,-1)):
            x,y=self.q(pos)
            if vertical:
                pts=[(x+6,y),(x,y),(x,y+sign*12)]
                loc=(x-9,y)
            else:
                pts=[(x,y-6),(x,y),(x+sign*12,y)]
                loc=(x,y+10)
            self.s.line(pts,RED,1.26,'section')
            self.s.text(*loc,code,7,RED,'middle',True)

    def path(self,pts,w,fill=WOOD,border=None,sw=.48):
        for a,b in PAIRS(pts):
            self.poly(strip(a,b,w/2),fill)
        for q in pts[1:-1]:
            self.poly(ellipse(q,w/2,w/2,14),fill)
        if border:
            for a,b in PAIRS(pts):
                for sign in (1,-1):
                    v=normal(a,b,w/2*sign)
                    self.line([add(a,v),add(b,v)],border,sw,'road')

    def trace(self,pts,color=RED,w=1.25,step=65,dash=''):
        self.line(pts,color,w,'movement',dash)
        for a,b in PAIRS(pts):
            d=dist(a,b)*self.k
            if d<11:
                continue
            count=max(1,int(d/step))
            for i in range(count):
                t=(i+.55)/count
                self.s.arrow(self.q(lerp(a,b,t-.07/count)),self.q(lerp(a,b,t)),color,w,
                             min(8,max(3.4,w*4.4)))

    def river(self,p,keys,ponds=True,arrows=True):
        for a,b in PAIRS(keys):
            points=channel_outline(p,a,b)
            self.poly(points,WATER)
            self.line(points[:2],SEA,.55,'water')
            self.line(points[2:],SEA,.55,'water')
        if ponds:
            for key in keys:
                if p.nodes[key].get('kind')=='pond':
                    r=p.nodes[key]['width_m']/2
                    self.poly(ellipse(p.pt(key),r,r,48),WATER,SEA,.88,'water')
        if arrows:
            self.trace([p.pt(k) for k in keys],BLUE,max(.7,self.k*.105),120,'5 3')


def show_item(v,it,fine=True):
    s=v.s
    row=it.row
    shape=it.shape
    if shape in ('volume','terrain','lintel','deck','pier','abutment','lamp','cap','dome','eave','water'):
        return
    extra=f' data-object="{row["id"]}"'
    points=it.poly()
    c=(it.x,it.y)
    angle=radians(it.yaw)
    def loc(u,w):
        return xyrot(*c,angle,u,w)
    if it.tag=='I06':
        points=gal_head(s.p,5.6 if shape=='roof' else 4)
    if shape=='floor':
        v.poly(points,'#f4edda',RULE,.46,'building',extra)
    elif shape=='bridge':
        v.poly(points,'#f8e6c6',OCHRE,.65,'building',extra)
    elif shape=='roof':
        v.poly(points,'none',GOLD,.45,'projection',extra+' stroke-dasharray="6 3"')
    elif shape in ('wall','rail','rockwall'):
        v.poly(points,INK if shape=='wall' else '#486164' if shape=='rockwall' else GOLD,
               DARK,.73 if fine else .56,'building',extra)
    elif shape=='leaf':
        sign=-1 if row['name'].endswith(('甲','西','1扇')) else 1
        a=1 if it.tag in ('N','W') else -1
        u,l=it.x,it.y
        if it.tag in ('N','S'):
            pivot=(u+sign*it.w/2,l)
            arc=[(pivot[0]-sign*it.w*cos(i*pi/24),l+a*it.w*sin(i*pi/24)) for i in range(13)]
        else:
            pivot=(u,l+sign*it.w/2)
            arc=[(u+a*it.w*sin(i*pi/24),pivot[1]-sign*it.w*cos(i*pi/24)) for i in range(13)]
        v.line([pivot,arc[-1]],RED,max(1.2,it.d*v.k),'door')
        v.line([pivot]+arc,RUST,.42,'door','2 1.5')
    elif shape=='pillar':
        v.poly(points,STONE,INK,.5,'building',extra)
        v.poly(ellipse(c,it.w*.42,it.d*.42,14),RED,DARK,.42,'building')
    elif shape=='peach':
        j=int(row['fade_group'][-1])-1
        v.poly(ellipse(c,it.w/2,it.d/2,10,angle),GROVE_FILL[j],GROVE_INK[j],.35,'orchard',extra)
        v.poly(ellipse(c,.133,.133,6,angle),GROVE_INK[j])
    elif shape in ('round','vat','oct','lotus','kiln','tree'):
        count=8 if shape in ('kiln','oct') else 18
        col=GREEN if shape=='tree' else RED if shape in ('kiln','lotus') else OCHRE
        if shape=='lotus':
            for i in range(16):
                a=pi*i/8
                v.poly([xyrot(*c,a,x,y) for x,y in [(1,0),(1.6,-.43),(2.4,0),(1.6,.43)]],
                       ROSE,RED,.57,'fixture')
        # 炉座、炉身的 6400 / 5600 为对边尺寸，外接圆半径须按半角反算。
        factor=1/cos(pi/8) if count==8 else 1
        v.poly(ellipse(c,it.w*factor/2,it.d*factor/2,count,pi/8),'#d4e2c8' if shape=='tree' else
               'none' if shape=='lotus' else '#f6e1bf',col,.8,'fixture',extra)
        v.poly(ellipse(c,it.w*.34*factor,it.d*.34*factor,count,pi/8),'none',col,.42,'fixture')
    elif shape=='stair':
        v.poly(points,STONE,INK,.65,'building',extra)
        count=round(it.h/.15)
        for i in range(1,count):
            x=it.w*(i/count-.5)
            v.line([loc(x,-it.d/2),loc(x,it.d/2)],PALE,.35,'stair')
        s.arrow(v.q(loc(-.38*it.w,0)),v.q(loc(.38*it.w,0)),RED,.85,4.6)
    elif shape=='trigram':
        v.poly(points,FLESH,OCHRE,.45,'fixture',extra)
        pattern=TRIGRAM[round(it.yaw/45)][1]
        for j,ch in enumerate(pattern):
            for a,b in ([(-.62,.62)] if ch=='1' else [(-.62,-.12),(.12,.62)]):
                v.line([loc(a,(1-j)*.19),loc(b,(1-j)*.19)],INK,.095*v.k,'fixture')
    else:
        v.poly(points,ROSE if shape in ('seat','screen','stove') else WOOD,
               RED if shape in ('seat','screen') else OCHRE,.64,'fixture',extra)
        if fine and min(it.d,it.w)*v.k>8:
            v.poly([loc(*q) for q in corners(expand(frame(0,0,it.w,it.d),-.14))],
                   'none',OCHRE,.34,'fixture')


def layer(v,items,floors=True,roofs=True,scope=None):
    def priority(o):
        return {'floor':0,'bridge':1,'roof':2,'wall':3,'altar':4,'screen':6,
                'leaf':8,'pillar':9,'vat':10,'round':11,'kiln':11,'lotus':11}.get(o.shape,5)
    for it in sorted(items,key=priority):
        if not floors and it.shape=='floor' or not roofs and it.shape=='roof':
            continue
        if scope and not all(inside(pt,scope) for pt in it.poly()):
            continue
        show_item(v,it)


def base_items(p,*keys):
    names={'E_'+q for q in keys}
    return [it for it in p.objects if it.row['building'] in names]


def pool_map(v,p):
    v.poly(p.pool,WATER,BLUE,1.1,'water')
    for j,poly in enumerate(ISLANDS):
        v.poly(poly,'#d6e2c4',GREEN,.9,'bank')
        if j<3:
            l,n,r,s=aabb(poly)
            for i in range(3):
                x,y=l+(r-l)*(.32+.17*i),(n+s)/2
                v.poly(ellipse((x,y),1.25,1.25,8),GREEN)


def local_grid(v, box, step, fs=6):
    x,n,r,b=box
    for i in range(ceil(x/step)*step,int(r)+1,step):
        v.line([(i,n),(i,b)],GRID,.28,'grid','4 3')
        a,c=v.q((i,n))
        v.s.text(a,c-10,str(i),fs,PALE,'middle')
    for i in range(ceil(n/step)*step,int(b)+1,step):
        v.line([(x,i),(r,i)],GRID,.28,'grid','4 3')
        a,c=v.q((x,i))
        v.s.text(a-9,c,str(i),fs,PALE,'end')
    v.rect(box,'none',INK,.85,'frame')


def tick_height(s,x,y,z,txt='',side=1,color=INK,fs=6.6,dx=42):
    s.line([(x,y),(x+side*4,y-6),(x+side*9,y),(x+side*dx,y)],color,.42,'level')
    s.text(x+side*11,y-6.4,txt+f'{z:+.2f}',fs,color,'start' if side>0 else 'end',True)


def profile(s,x,y,points,ks,kv,low,high,labels,colors=(OCHRE,RED),extras=None,fs=6.4):
    """x 为起点，y 为低值网格线。按实际平距展开，不按节点个数均分。"""
    chain=[0.]
    for a,b in PAIRS(points):
        chain.append(chain[-1]+dist(a,b))
    xs=[x+u*ks for u in chain]
    def Y(z):
        return y-(z-low)*kv
    for z in (low,(low+high)/2,high):
        s.line([(x,Y(z)),(xs[-1],Y(z))],GRID,.35,'profile','3 2')
        s.text(x-6,Y(z),f'{z:+.1f}',fs,PALE,'end')
    if extras:
        for values,col,dash in extras:
            s.line([(xx,Y(v)) for xx,v in zip(xs,values)],col,.85,'profile',dash)
    for j,(xx,pt) in enumerate(zip(xs,points)):
        yy=Y(pt[2])
        if abs(yy-y)>EPS:
            s.line([(xx,y),(xx,yy)],RULE,.38,'profile','2 2')
        if labels[j]:
            s.label(xx,yy-11,labels[j],fs,colors[1],25,20)
    s.line([(xx,Y(pt[2])) for xx,pt in zip(xs,points)],colors[0],1.35,'profile')
    return xs,Y


def north_map(s,p):
    s.panel('01',(25,108,1545,1358),'瑶池全域放样    /    主箱庭  560 × 450 m     ·     坐标网 50 m','1∶400',True)
    v=View(s,86,185,(-1060,-610),400)
    extent=p.levels[YA]['rects_xy_m'][0]
    v.rect(extent,'#eff0df')
    # 支峰等高折线随山肩入水。分区底色置于尺寸线以下。
    ridge=[(-1060,-610),(-980,-610),(-986,-475),(-998,-420),(-987,-349),
           (-958,-338),(-927,-311),(-894,-302),(-933,-278),(-983,-262),(-1060,-235)]
    v.poly(ridge,'#d4dfc8',GREEN,.68,'bank')
    for i in (1,2,3):
        v.line([(a-8*i,b) for a,b in ridge[1:-1]],'#98ac88',.46,'bank')
    for name in ['E_PEAR','E_PAL','E_POWER','E_SERVICE','E_YARD']:
        v.rect(p.rect(name),FLESH if name!='E_PEAR' else TINT,PALE,.68,'boundary',' stroke-dasharray="5 2"')
    for i,(_,_,_,n,b) in enumerate(GROVES):
        v.rect((-886,n+1,-738,b-1),GROVE_FILL[i])
    pool_map(v,p)
    local_grid(v,extent,50)
    # 由对接节点到对接节点画水面，入湖口止笔，不把 YAO 质心误作陆上明渠。
    for g,name,a,b in [('W1','RIVER','H01','H02'),('W3','BROOK','H09','NW_IN'),
                       ('W5','GREEN','H10','NE_IN'),('W6','SPRING','PEACH_SRC','P_IN')]:
        v.river(p,p.reach(g,name,a,b))
    v.river(p,['SPLIT','H04'])
    v.path([p.pt('SILL'),p.pt('PLUNGE')],8,WATER,BLUE)
    v.trace([p.pt('SILL'),p.pt('PLUNGE')],BLUE,1.4)
    for key,slice0 in [('WEST',2),('RIDGE',0),('GUEST',1),('DAM',0),('FERRY',0),
                       ('RING',0),('SERVE',0),('CLOUD',0),('COACH',2),('GALLERY',4),
                       ('FRUIT',0),('DROP',0),('CHEF',0)]:
        pts=p.paths[key][slice0:]
        if key=='FERRY':
            for q in (pts[:2],pts[2:]):
                v.path(q,3,WOOD,OCHRE)
            v.line(pts[1:3],RED,1.2,'movement','5 2')
            continue
        col={'COACH':OCHRE,'FRUIT':RED,'SERVE':RED,'CHEF':BLUE,'GALLERY':PLUM}.get(key,PALE)
        if key=='GALLERY':
            v.poly(gal_head(p,4),PAPER,PLUM,.62,'road')
            v.path(pts[1:],4,PAPER,PLUM)
        elif key=='CLOUD':
            v.path(pts,4,FLESH,INK)
        else:
            v.path(pts,p.road[key]['width_m'],FLESH,col)
        if key in ('COACH','FRUIT','SERVE','CHEF','GALLERY','CLOUD','RIDGE'):
            v.trace(pts,col,1.15,96,'6 2' if key=='GALLERY' else '')
    for k in ('CROOK','PAVIL','QUEEN','LANE','SLOPE','BRANCH','BRIDGE','SPR','FRONT','PASS',
              'N_T','S_T','DINE','GUEST','FEAST_N','FEAST_S'):
        _,pts,w,kind=p.runs[k]
        v.line(pts,COLORS[kind],1.4,'road')
    for k,item in p.land.items():
        if k in ['E_DOU','E_PEAR','E_PAL','E_SERVICE','E_POWER','E_YARD']:
            continue
        bb=p.rect(k)
        if k=='E_FERRY':
            v.rect(bb,'none',BLUE,.65,'building',' stroke-dasharray="4 2"')
            continue
        v.rect(bb,PAPER if k!='E_TERRACE' else WOOD,INK,.85,'building',f' data-landmark="{k}"')
        if item['kind']=='building':
            v.rect(expand(bb,-1.25),'none',GOLD,.45,'projection')
    v.trace(p.work['public'][1:],GREEN,2.45,105)
    v.trace(p.paths['RING'],GREEN,1.4,96,'5 2')
    v.trace(p.paths['WEST'][4:-1],GREEN,1.4,85,'5 2')
    for key in PORTS:
        pt=p.pt(key)
        edges=p.sections[key][0][1:3]
        c=BLUE if key[0]=='H' else RED
        v.line([tuple(t/1000 for t in a) for a in edges],c,1.74,'seam')
        v.rect(frame(*pt[:2],2.6,2.6),PAPER,c,.9,'seam')
    for k,ox,oy in [('I08',-9,7),('I07',-10,6),('I06',-11,-6),('I03',-10,-7),
                    ('I09',-11,-5),('H10',-12,6),('H09',-11,6),('H01',8,-15),
                    ('H02',-10,11),('H04',-8,-9),('I22',10,-5),('I23',-7,-9),
                    ('I49',-10,6),('I47',9,3),('I55',-8,8)]:
        x,y,_=p.pt(k)
        v.mark((x+ox,y+oy),k,8.4,BLUE if k[0]=='H' else RED,21,16)
    for x,y,label,fs,col in [
        (-815,-322,'瑶  池   +6.00',16,BLUE),(-815,-249,'南   湾',12,SEA),
        (-962,-269,'西磴下渡',9,INK),(-1025,-571,'西磴折返  ·  004',9,RED),
        (-1009,-443,'劲草山东麓',11,GREEN),(-937,-322,'弇山  +27',9,INK),
        (-942,-294,'古槐  /  刻石',8,GREEN),(-747,-282,'斜列三洲',9,GREEN),
        (-699,-267,'寝阁',7.6,INK),(-673,-282,'光碧堂',6.5,INK),
        (-720,-321,'瑶台',7,INK),(-700,-320,'宝阁',7.2,INK),
        (-718,-348,'北宴阁',6.7,INK),(-728,-293,'南宴阁',6.7,INK),
        (-618,-281,'七仙女院',7,INK),(-613,-346,'侍女院',7,INK),
        (-620,-383,'小庖厨',7,INK),(-660,-382,'酒坊',7,INK),
        (-650,-312,'瑶池宫  002',10,RED),(-556,-305,'回车坪',7.5,INK),
        (-885,-338,'西北口 W3',8,BLUE),(-827,-351,'北口 W6',8,BLUE),
        (-770,-337,'东北口 W5',8,BLUE),(-942,-482,'饮马塘南涧',8.4,BLUE),
        (-663,-422,'翠水  ←  两取一洗',8.4,BLUE),(-804,-565,'蟠桃园  003',12,RED),
        (-866,-561,'后园',9,PLUM),(-861,-480,'中园',9,RED),(-866,-414,'前园',9,OCHRE),
        (-766,-467,'管园馆',7.2,INK),(-762,-416,'土地院',7,INK),
        (-857,-502,'赏花楼',7,INK),(-707,-466,'力士院',9,INK),
        (-624,-469,'杂役院',9,INK),(-665,-532,'北接御马监南坡',9,GREEN),
        (-529,-513,'独泉南下',8,BLUE),(-574,-518,'单车坡 4.4%',9,OCHRE),
        (-531,-404,'阁道上跨',9,PLUM),(-603,-255,'文昌来客折南',9,GREEN),
        (-528,-241,'南堤岔',8,GREEN),(-764,-208,'闭园通行   向西',10,GREEN),
        (-733,-185,'天河干流   W1',11,BLUE),(-827,-215,'坎上石桥',8,INK),
        (-853,-181,'落潭',8,BLUE),(-981,-189,'西渡',9.4,INK),
        (-537,-209,'分水',8,BLUE),(-765,-439,'花亭守门',7,INK),
        (-816,-538,'上潭',7.4,BLUE),(-807,-495,'中潭',7.4,BLUE),(-842,-429,'下潭',7.4,BLUE)]:
        v.mark((x,y),label,fs,col,40 if fs>8 else 24,24 if fs>8 else 17)
    s.scale(95,1335,62.5,4,25)
    for j,(color,txt) in enumerate([(GREEN,'闭园公共路'),(BLUE,'水流方向'),(RED,'送果与备宴'),(PLUM,'架空阁道'),
                                    (OCHRE,'御马监礼车'),(INK,'建筑包络')]):
        s.key(410+j*179,1336,color,txt,8.3)
    s.end()


def ports_panel(s,p):
    s.panel('02',(1560,108,2205,611),'交接断面    /    15 口','m')
    rows=[['接面','名称','X  /  Y  /  Z','宽 × 净高','底 → 顶']]
    for k in PORTS:
        m=p.ports[k]
        face=p.sections[k][0]
        rows.append([k,m['name'],csv(p.pt(k),' / '),csv([m['width_m'],m['clear_m']],' × '),
                    f'{num(face[1][2]/1000)} → {num(face[3][2]/1000)}'])
    s.table(1578,163,[65,140,190,103,112],rows,23,8.7,[7,10,13])
    s.note(1582,555,'水口 Z 为常水，断面从渠底量起',[
        'I23 对端 (−1740, −1220, +145)     ·     仅在封闭段平移，详 004 / 04。',
        '左右边按来向法线放样。四角、两侧层原点及邻段坡折点详手册。'],7.9,16)
    s.end()


def public_panel(s,p):
    s.panel('03',(1560,625,2205,1358),'文昌至西渡    /    关门复核','横 1∶1000   竖 1∶100')
    trace=p.work['public']
    profile(s,1597,824,trace,1,10,-1,10,
            ['文昌岔','','','堤东','南堤','','桥心','西肩','','渡板'],(GREEN,GREEN),fs=7.2)
    rows=[['位置','X','Y','完成面','累计平距','本段坡度']]
    for i,(q,name) in enumerate(zip(trace,['文昌岔','I03','南堤岔','东端','湾南','桥东','桥心','西肩','北岸','浮端'])):
        rows.append([name,*[num(a) for a in q],num(length(trace[:i+1])),f'{grade(trace[i-1],q):+.3f}%' if i else '—'])
    s.table(1580,866,[103,85,87,94,112,124],rows,21,8,[7,9])
    s.note(1580,1126,'西肩下渡用石级，末端转为浮动跳板',[
        '宫、园、曲桥内门同时落闩。从文昌岔经石桥，不借回车坪或园内通道。',
        '台阶沿既有 15.811 m 斜向平距下降 8 m，50 级，踏 316.23，踢 160。',
        '公共路净 4000，弇山支路净 3000。北岸跳板净 3000，登船后禁车。'],8.7,21)
    s.line([(1580,1216),(2185,1216)],RULE,.5,'frame')
    pts=p.paths['RIDGE']
    profile(s,1609,1330,pts,5,1000/240,8,28,['肩 +9','+21','+27','古槐'],(GOLD,INK),fs=6.8)
    s.note(2046,1249,'弇山支路',[
        '横 1∶200    竖 1∶240',
        f'平距 {length(pts):.2f} m',
        f'最陡 {max(grade(a,b) for a,b in PAIRS(pts)):.2f}%'],7.5,18)
    s.end()


def dam_panel(s,p):
    s.panel('04',(25,1373,754,2018),'西南石坎    /    沿水与过桥剖面','1∶100  /  1∶50')
    x=83
    y=1570
    def q(a,z):
        return (x+a*10,y-z*10)
    pool=p.pt('YAO')[2]
    fall=p.nodes['SILL']['flood_m']
    lip=22
    w=p.water['W3']['weir']
    s.text(48,1435,'A—A    北  →  南     /     石坎越水入天河    1∶100',9.4,RED,'start',True)
    ground=[(0,1.5),(9,1.5),(15,4.3),(19.9,6),(24.1,6),(25,5.7),(26,-1),
            (38,-2.8),(45,-3.8),(60,-3.8)]
    s.poly([q(*a) for a in ground+[(60,-5),(0,-5)]],STONE,INK,.75,'section')
    s.poly([q(*a) for a in [(0,6),(19.9,6),(15,4.3),(9,1.5),(0,1.5)]],WATER)
    s.poly([q(*a) for a in [(26,-.6),(60,-.6),(60,-3.8),(45,-3.8),(38,-2.8),(26,-1)]],WATER)
    s.poly([q(*a) for a in [(0,6.6),(14,6.6),(22,6.48),(24.1,6.48),(26.8,5.3),(28.8,1.6),
            (30,-.12),(27,-.12),(25.1,5.5),(24.1,6),(0,6)]],'#8cbfc7')
    s.line([q(0,pool),q(lip,pool)],BLUE,.82,'water')
    s.line([q(0,6.6),q(14,6.6),q(lip,fall),q(24.1,fall),q(26.8,5.3),q(28.8,1.6),q(30,-.12),
            q(60,-.12)],BLUE,.82,'water','4 2')
    s.polyrect((*q(19.5,8.6),*q(24.5,7.6)),INK)
    for u in (19.66,24.34):
        s.polyrect((*q(u-.14,9.7),*q(u+.14,8.6)),GOLD,INK,.46,'section')
    tick_height(s,*q(7,6.6),6.6,'汛 ',1,BLUE)
    tick_height(s,*q(24.5,8.6),8.6,'桥面 ',1,INK)
    tick_height(s,*q(45,-.12),-.12,'落潭汛 ',1,BLUE)
    s.text(121,1527,'常 +6.00',7.2,BLUE)
    s.text(420,1511,'坎顶 +6.00   →   落潭汛 −0.12',9,INK,'start',True)
    s.text(420,1535,'两水界差  6120    /    岩唇跌水',8.8,RED)
    s.text(139,1598,'湖底 +1.50',7.4,PALE)
    s.text(487,1635,'落潭常 −0.60    槽底 −3.80',7.7,BLUE)
    s.text(52,1657,'B—B    西  →  东     /     净跨与岩坎    1∶50',9.4,RED,'start',True)
    v=View(s,95,1740,(0,0),50)
    v.rect((0,0,18,1),INK)
    for a in (0,15):
        v.rect((a,1,a+3,5.6),STONE,INK,1,'section')
    v.rect((3,2.6,15,5.6),'#cfc2a4',INK,.8,'section')
    v.rect((5,2.12,13,2.6),WATER,BLUE,.45,'water')
    v.dimx([0,3,15,18],-1,0,7)
    v.dimx([0,18],-2.1,None,7)
    v.dimx([5,13],4.5,None,7)
    s.text(275,1772,'桥腹 +7.60    /    净 1120',7.7,BLUE,'middle',True)
    s.note(492,1692,'双工况控制',[
        '常水齐坎顶，停泄。',
        '汛水 +6.60，坎上 +6.48。',
        '桥下净 1.12 ≥ 0.60。',
        '石翼只展宽引道。',
        '梁底与桥台均不下探。',
        '防倒灌限于契约汛位。'],8.4,21)
    s.text(50,1880,'C    东引道斜接    /    平面 1∶80',9.4,RED,'start',True)
    v=View(s,94,1908,(-867,-228.5),80)
    v.rect(p.rect('E_BR'),STONE,INK,.56)
    v.poly([(-858,-223.5),(-849,-223.5),(-849,-223.5+90/33)],STONE,INK,.52)
    for it in base_items(p,'BR'):
        if '栏' in it.row['name']:
            show_item(v,it)
    mid=p.pt('E_BR')
    v.trace([(-849,-226+90/33),mid,(-867,-226)],GREEN,1.7)
    s.note(494,1894,'桥外延伸三角翼',[
        '板宽 5000，栏内净 4400。',
        '斜边按 10 / 33 放线。',
        '东端南展 2727。',
        '两侧各守通行半宽 2000。'],8.1,19)
    s.end()


def ferry_panel(s,p):
    s.panel('05',(769,1373,1488,2018),'西渡   /   浮板、泊位与过船分时','1∶100')
    # 长向展开，纸面从左向右为南。北向单列说明。
    s.text(794,1440,'D    北岸  →  南岸    /    平面顺河岸展开，纸面向右为南',8.6,RED,'start',True)
    v=View(s,819,1483,(0,-10),100)
    v.rect((0,-10,56,10),TINT)
    v.rect((16,-10,40,10),WATER,BLUE,.67,'water')
    v.rect((24,-10,32,10),FOAM,SEA,.6,'water',' stroke-dasharray="4 2"')
    for l in (0,40):
        v.rect((l,-1.5,l+16,1.5),WOOD,OCHRE,.68)
        for i in range(1,16):
            v.line([(l+i,-1.5),(l+i,1.5)],GOLD,.32,'detail')
    for i,l in enumerate((16,30)):
        v.rect((l,-2,l+10,2),'none',INK,.5,'building',' stroke-dasharray="4 2"')
        a=l+(2.5 if i else 0)
        v.poly([(a,0),(a+.9,-1.3),(a+6.6,-1.3),(a+7.5,0),(a+6.6,1.3),(a+.9,1.3)],
               FLESH if not i else 'none',RED,.8,'vessel')
    v.rect((26.3,-8.5,29.7,1.5),'none',BLUE,.65,'vessel',' stroke-dasharray="3 2"')
    v.dimx([0,16,40,56],-12,-10,7.25)
    v.dimx([24,32],7,None,7.2)
    v.mark((8,-5.5),'北跳板  3000',8.2)
    v.mark((48,-5.5),'南跳板  3000',8.2)
    v.mark((8,5),'浮端 +0.120',8,BLUE)
    v.mark((48,5),'汛位 +0.640',8,BLUE)
    v.mark((20,4),'舢板',7.6,RED)
    v.mark((36,4),'对岸泊位',7.2,RED)
    s.text(794,1710,'E—E    岸铰 +0.600    /    甲板随水位变幅 520',9.4,RED,'start',True)
    q=lambda x,z:(819+10*x,1790-10*z)
    s.poly([q(0,.6),q(16,.12),q(16,-3.6),q(40,-3.6),q(40,.12),q(56,.6),q(56,-5),q(0,-5)],
           STONE,INK,.68,'section')
    s.polyrect((*q(16,-.48),*q(40,-3.6)),WATER)
    for level,c in [(-.48,BLUE),(.04,SEA)]:
        s.line([q(16,level),q(40,level)],c,.56,'water','4 2')
        for a,b in [(0,16),(56,40)]:
            s.line([q(a,.6),q(b,level+.6)],RED if c==SEA else INK,.85,'section')
    s.poly([q(16,.12),q(23.5,.12),q(22.5,-1.08),q(17,-1.08)],WOOD,OCHRE,.7,'vessel')
    tick_height(s,*q(0,.6),.6,'',1,INK)
    tick_height(s,*q(40,.64),.64,'',-1,RED)
    s.text(1090,1756,'常 −0.480     汛 +0.040',8.2,BLUE,'middle',True)
    s.table(794,1860,[105,159,143,257],[
        ['工况','尺度 m','验算','控制动作'],
        ['常水','16 / 3','坡 3.00%','舢板吃水 0.60，龙骨下余 2.52'],
        ['汛水','16 / 3','坡 0.25%','浮端高于岸铰 40 mm'],
        ['摆渡','7.5 × 2.6 × 2.7','泊位 10 × 4','闭过船带，舷外不留固定缆'],
        ['通航','10 × 3.4 × 3.2','净带 8','渡船停泊，净空 7，航槽宽 24']],23,8.7)
    s.scale(815,1994,50,4,5)
    s.text(1454,1995,'航向沿天河向东    /    渡向南北',8,INK,'end')
    s.end()


def hydrology_panel(s,p):
    s.panel('06',(1503,1373,2205,2018),'三道独立入池口    /    纵剖展开','横 1∶500    竖 1∶100')
    for i,(title,g,run,start,end) in enumerate([
        ('饮马塘南涧  /  西北岸','W3','BROOK','H09','NW_IN'),
        ('蟠桃园山泉  /  北岸','W6','SPRING','PEACH_SRC','P_IN'),
        ('翠水  /  东北岸','W5','GREEN','H10','NE_IN')]):
        yy=(1554,1796,1981)[i]
        keys=p.reach(g,run,start,end)
        s.text(1526,[1435,1572,1818][i],g+'   '+title,9.2,RED,'start',True)
        maxz=[13,25,19][i]
        pts=[p.pt(k) for k in keys]
        # W5 较长，单独采用横向 1∶700。
        ks=1000/700 if i==2 else 2
        if i==2:
            s.text(2181,1818,'本行横 1∶700',7.5,RED,'end',True)
        labels=([f'{a}  {num(p.pt(k)[2])}' for a,k in zip(
            (['H09','西独涵','池口'] if i==0 else
             ['泉','上潭','中潭','下潭','独涵','池口'] if i==1 else
             ['H10','车涵','厨','小桥','酒','洗','旧桥','果廊','池口']),keys)])
        profile(s,1557,yy,pts,ks,10,5,maxz,labels,(BLUE,INK),
                [([p.nodes[k]['flood_m'] for k in keys],SEA,'4 2'),
                 ([p.nodes[k]['bed_m'] for k in keys],OCHRE,'')],6.3)
    s.key(1849,1435,BLUE,'常水',7)
    s.key(1947,1435,SEA,'汛水',7)
    s.key(2045,1435,OCHRE,'渠底',7)
    s.text(2178,2002,f'三口岸际最小距离 {p.summary["inlet"]:.3f} m    /    入池后同面 +6.00',7.9,INK,'end',True)
    s.end()


def bridge_drawings(s,p):
    for index,(key,name,x0,x1) in enumerate([
            ('OLD_BR','环池旧桥',25,655),('GREEN_BR','车道石涵',670,1305)]):
        s.panel(str(10+index),(x0,2460,x1,3090),name+'    /    翠水斜交实幅','1∶80',True)
        pair=p.work['spans'][key]
        t=pair[0]['start']
        pts=[q for o in p.objects if o.tag==key and o.shape=='bridge' for q in o.poly()]
        mid=center(aabb(pts))
        area=frame(*mid,28,32)
        view=View(s,x0+205,2757,mid,80)
        view.rect(area,'#f3f0e3',RULE,.36,'boundary')
        water=[]
        for a,b in PAIRS(pair[0]['stream']):
            stream=clip_poly(channel_outline(p,a,b),area)
            water.append(stream)
            view.poly(stream,WATER,SEA,.5,'water')
        for o in p.objects:
            if o.tag==key and o.shape=='bridge':
                view.poly(o.poly(),'#efe3cd',OCHRE,.87,'building',
                          f' data-object="{o.row["id"]}" fill-opacity=".54"')
        for o in p.objects:
            if o.shape=='abutment' and o.tag==key:
                view.poly(o.poly(),INK,INK,.6,'building',f' data-object="{o.row["id"]}"')
        for poly in water:
            view.poly(poly,'none',BLUE,.61,'water',' stroke-dasharray="4 2"')
        view.trace([pair[0]['end'],t,pair[1]['end']],RED,1.28)
        for j,g in enumerate(pair):
            pt=g['worst'][2]
            view.poly(ellipse(pt,.27,.27,16),RED,PAPER,.58,'fixture')
            view.mark(lerp(t,g['end'],.7),'甲乙'[j],8.2,INK,28,27)
        run=CROSSINGS[key][0]
        x=x0+406
        s.note(x,2569,run+'    /    '+key,[
            f'板宽 {mm(2*pair[0]["half"])}    板厚 {mm(pair[0]["thick"])}',
            '黑带为端座，各长 600。',
            '青虚线为水口投影。',
            '红点为各半幅最低余高。'],8,21)
        for j,g in enumerate(pair):
            _,clear,_,road,flood=g['worst']
            s.note(x,2728+134*j,'甲乙'[j]+f'段  ·  长 {mm(g["span"])}',[
                f'最远涉水 {g["far"]:.3f} m',
                f'板底 {road-g["thick"]:+.3f}',
                f'汛水 {flood:+.3f}',
                f'余高 {clear*1000:.1f} mm'],8,18)
        s.scale(x0+43,3020,50,4,4)
        s.text(x0+43,3064,f'中心 ({csv(t)}) m     /     甲段逆路线，乙段顺路线。',8.1,INK,'start',True)
        s.end()
    s.panel('12',(1320,2460,2205,3090),'六处过水构造    /    汛位叠合与台座退距','mm')
    rows=[['断面','段','板长','涉水最远','座前余程','板底 Z','汛水 Z','净高','要求']]
    for key,(run,*_) in CROSSINGS.items():
        for j,g in enumerate(p.work['spans'][key]):
            _,clear,_,road,flood=g['worst']
            rows.append([key,'甲乙'[j],mm(g['span']),f'{g["far"]*1000:.1f}',f'{g["back"]*1000:.1f}',
                         f'{1000*(road-g["thick"]):.1f}',f'{1000*flood:.1f}',f'{clear*1000:.1f}',
                         mm(p.d['hydraulic_crossings'][run+'/'+key][1])])
    s.table(1350,2536,[127,55,72,107,105,97,91,91,77],rows,27,8.3,
            highlight=(5,6,11,12),right=(2,3,4,5,6,7,8))
    s.note(1353,2938,'不利点取整幅交叠边界，含两侧各 300 的板边',[
        '甲乙各从中心向外量。水带按渠宽展开，弯点补齐扇角。将水带裁进桥板，逐个顶点按道路坡度与汛水坡度求差。',
        '座前余程 = 板长 − 端座 600 − 最远涉水投影。按轴向量取。板底、汛水高程与净高取同一不利点。',
        '最窄在车道石涵乙段。板厚按实厚，清册高度另计纵坡升差。甲乙端座均须在水投影以外。'],8.9,27)
    s.end()

def sheet1(p):
    s=Paper(p,1,2230,3180,'瑶池全湖、弇山与西渡','池岸 · 三口 · 南堤石桥与坎瀑 · 闭园绕行',
            'GAR     /     L_TG_YaoChi     /     水工总平')
    north_map(s,p)
    ports_panel(s,p)
    public_panel(s,p)
    dam_panel(s,p)
    ferry_panel(s,p)
    hydrology_panel(s,p)
    lake_details(s,p)
    bridge_drawings(s,p)
    return s.finish()


# ---- Edge 自审。直接读取原生 SVG，所有显式描边均入空间索引，不移动或删减元素。----
AUDIT_JS = r"""
addEventListener('load',async()=>{
 await document.fonts.ready;
 const svg=document.querySelector('svg'), view=svg.viewBox.baseVal;
 const errors={clips:[],overlaps:[],lines:[],empty:[],outside:[],unknown:[]};
 const roles={},cells=new Map(),boxes=[],texts=Array.from(svg.querySelectorAll('text'));
 const fits=(r,b)=>r[0]>=b[0]-.002&&r[1]>=b[1]-.002&&r[2]<=b[2]+.002&&r[3]<=b[3]+.002;
 const overlap=(a,b)=>a[0]<b[2]&&a[2]>b[0]&&a[1]<b[3]&&a[3]>b[1];
 const bounds=(el)=>{
   const owner=el.closest('g[data-panel]');
   return owner?owner.dataset.panel.split(' ').map(Number):[0,0,view.width,view.height]
 };
 function indices(b,each){
    for(let x=Math.floor(b[0]/40);x<=Math.floor(b[2]/40);x++)
     for(let y=Math.floor(b[1]/40);y<=Math.floor(b[3]/40);y++)each(x*4096+y)
 }
 function hits(p,q,r,w){
   let a=0,b=1;
   for(let i=0;i<2;i++){
     let d=q[i]-p[i],m=r[i]-w,n=r[i+2]+w;
     if(!d){if(p[i]<m||p[i]>n)return false;continue}
     let t=(m-p[i])/d,u=(n-p[i])/d;
     a=Math.max(a,Math.min(t,u));b=Math.min(b,Math.max(t,u));
     if(a>b)return false;
   }
   return true;
 }
 let segments=0,shapes=0;
 for(const el of svg.querySelectorAll('rect,line,path,polyline,polygon,circle,ellipse,use')){
    shapes++;
    const c=getComputedStyle(el),role=el.dataset.check,bb=bounds(el);
    const {x,y,width:w,height:h}=el.getBBox();
    if(!fits([x,y,x+w,y+h],bb))errors.outside.push([el.closest('g')?.id,role,x,y,x+w,y+h,bb]);
    if(c.stroke==='none')continue;
    if(!role||!['rect','polyline','polygon'].includes(el.tagName)){
      errors.unknown.push(el.outerHTML.slice(0,120));continue
    }
    let pts=el.tagName==='rect'?[[x,y],[x+w,y],[x+w,y+h],[x,y+h],[x,y]]:
                Array.from(el.points,q=>[q.x,q.y]);
    if(el.tagName==='polygon')pts.push(pts[0]);
    let t=parseFloat(c.strokeWidth)/2;
    for(let i=1;i<pts.length;i++){
       let a=pts[i-1],b=pts[i];
       let entry=[a,b,t,role,el.dataset.object||''];
       indices([Math.min(a[0],b[0])-t,Math.min(a[1],b[1])-t,
                Math.max(a[0],b[0])+t,Math.max(a[1],b[1])+t],k=>{
         if(!cells.has(k))cells.set(k,[]);cells.get(k).push(entry)
       });
       segments++;roles[role]=1+(roles[role]||0)
    }
 }
 for(const el of texts){
   const {x,y,width:w,height:h}=el.getBBox(),r=[x,y,x+w,y+h];
   const c=getComputedStyle(el),s=el.textContent,b=bounds(el);
   if(!s.trim()||!el.getComputedTextLength()||el.getBoundingClientRect().height<1||
         c.visibility!=='visible'||!Number(c.opacity)||c.display==='none')errors.empty.push(s);
   if(!fits(r,b)||!fits(r,[0,0,view.width,view.height]))errors.clips.push([s,r,b]);
   for(const [other,a] of boxes)if(overlap(r,a))errors.overlaps.push([s,other,r,a]);
   const found=new Set();
   indices(r,k=>{for(const entry of cells.get(k)||[])found.add(entry)});
   for(const [a,d,t,role,item] of found)if(hits(a,d,r,t))errors.lines.push([s,r,role,a,d,item]);
   boxes.push([s,r])
 }
 const res={texts:boxes.length,segments,shapes,roles,fonts:document.fonts.status,ua:navigator.userAgent,diagnostics:{}};
 for(const [k,v] of Object.entries(errors)){res[k]=v.length;if(v.length)res.diagnostics[k]=v.slice(0,18)}
 const pre=document.createElement('pre');pre.id='result';pre.textContent=JSON.stringify(res);
 document.body.replaceChildren(pre)
});
"""


def edge_path():
    paths=[os.environ.get('EDGE_PATH'),shutil.which('msedge')]
    for key in ('ProgramFiles(x86)','ProgramFiles','LOCALAPPDATA'):
        if os.environ.get(key):
            paths.append(str(Path(os.environ[key])/'Microsoft/Edge/Application/msedge.exe'))
    for path in paths:
        if path and Path(path).is_file():
            return path
    raise FileNotFoundError('设置 EDGE_PATH 指向 Microsoft Edge 后运行 --edge')


def browser(folder,page,*flags):
    proc=subprocess.run([edge_path(),'--headless=new','--disable-gpu','--no-first-run','--hide-scrollbars',
                         '--no-default-browser-check','--disable-extensions','--disable-background-networking',
                         '--force-device-scale-factor=1','--user-data-dir='+str(folder/'profile'),
                         *flags,page.as_uri()],stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                         creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0),timeout=165)
    require(proc.returncode==0,'EDGE_PROCESS',proc.stderr[-700:].decode('utf8','replace'))
    return proc.stdout.decode('utf8','replace')


def read_dom(path,page):
    source=browser(path,page,'--window-size=1440,900','--virtual-time-budget=4500','--dump-dom')
    block=re.search(r'<pre id="result">(.*?)</pre>',source,re.S)
    require(block,'DOM',source[-450:])
    return json.loads(html.unescape(block[1]))


def edge_test(svg,key,raster=True):
    root=ET.fromstring(svg)
    W,H=[ceil(float(root.attrib[k][:-2])*96/25.4) for k in ('width','height')]
    with tempfile.TemporaryDirectory(prefix='K8-TGE-') as tmp:
        path=Path(tmp)
        htmlfile=path/'measure.html'
        htmlfile.write_text('<!doctype html><meta charset="utf-8"><style>body{margin:0}</style><body>'
                            +svg+'<script>'+AUDIT_JS+'</script>',encoding='utf8')
        data=read_dom(path,htmlfile)
        require('Edg/' in data['ua'] and data['texts']==len(list(root.iter('{http://www.w3.org/2000/svg}text')))
                and data['roles']['building'] and data['fonts']=='loaded','EDGE_ALL',data)
        require(not data['diagnostics'],'EDGE_QA',(key,data))
        if raster:
            src=path/(key+'.svg')
            png=path/(key+'.png')
            src.write_bytes(svg.encode('utf8'))
            browser(path,src,f'--window-size={W},{H}','--screenshot='+str(png))
            with png.open('rb') as file:
                hdr=file.read(24)
            require(hdr[:8]==b'\x89PNG\r\n\x1a\n' and struct.unpack('>II',hdr[16:24])==(W,H)
                    and png.stat().st_size>120000,'PNG',(key,W,H))
    require(not path.exists(),'TEMP',path)
    return dict(data,width=W,height=H)


# ---- 揭顶通用工具。仅裁切进入分图的参照要素，文字一律留在完整图框内。----
def clip_poly(poly,box):
    pts=[q[:2] for q in poly]
    for j,lim in enumerate(box):
        k=j%2
        new=[]
        if not pts:
            break
        for a,b in PAIRS(pts+[pts[0]]):
            ok1=(a[k]>=lim) if j<2 else (a[k]<=lim)
            ok2=(b[k]>=lim) if j<2 else (b[k]<=lim)
            if ok1:
                new.append(a)
            if ok1!=ok2:
                new.append(lerp(a,b,(lim-a[k])/(b[k]-a[k])))
        pts=new
    return pts


def draw_runs(v,p,keys,phase,ext=None):
    for key in keys:
        title,pts,w,kind=p.runs[key]
        chain=[]
        for a,b in PAIRS(pts):
            if not ext:
                chain=[pts]
                break
            lo,hi=0,1
            for i in range(2):
                diff=b[i]-a[i]
                if abs(diff)<EPS:
                    if not ext[i]<=a[i]<=ext[i+2]:
                        hi=-1
                    continue
                t,u=(ext[i]-a[i])/diff,(ext[i+2]-a[i])/diff
                lo,hi=max(lo,min(t,u)),min(hi,max(t,u))
            if hi>lo:
                chain.append([lerp(a,b,lo),lerp(a,b,hi)])
        for line in chain:
            if phase=='under':
                v.path(line,w,FOAM if kind=='aid' else '#f0e4ed' if kind=='inner' else
                       '#eee4cc' if kind=='public' else '#f8e5c4',
                       GOLD if kind!='gallery' else PLUM)
            else:
                v.trace(line,COLORS[kind],max(1.1,.14*v.k),115,'7 2' if kind in ('inner','gallery') else '')


def garden_tree(v,x,y,r):
    v.poly(ellipse((x,y),r,r,11),'#dbe6cc','#809b73',.45,'plant')
    v.poly(ellipse((x-.27*r,y-.27*r),r*.47,r*.42,8),'#c1d3ad')
    v.poly(ellipse((x+.18*r,y+.27*r),r*.46,r*.5,8),'#acc19c')
    v.poly(ellipse((x,y),r*.115,r*.115,8),GREEN)


def platforms(s,p):
    s.panel('01',(25,108,2260,2105),'瑶池别宫   /   揭顶总平   ·   东门至三阁、南湾与翠水北廊','1∶100',True)
    v=View(s,100,203,(-794,-420))
    ext=(-794,-420,-582,-237)
    v.rect(ext,'#f6f3e7')
    v.poly(clip_poly(p.pool,ext),WATER,SEA,1,'water')
    for j,poly in enumerate(ISLANDS):
        clipped=clip_poly(poly,ext)
        if clipped:
            v.poly(clipped,'#dde7cb',GREEN,.88,'bank')
    for x,y,r in [(-767,-312,1.3),(-762,-312,1.38),(-783,-302,1.45),(-777,-302,1.35),
                  (-713.2,-270,1.3),(-715.5,-261,1.4),(-714,-257,1.85),(-710,-255,1.45),
                  (-694,-256.4,1.25),(-621,-279,1.5),(-611,-279,1.45),(-630,-279,1.6),
                  (-668,-304,1.45),(-659,-304,1.9),(-653,-304,1.6),(-634,-302,2.4),
                  (-628,-302,1.78),(-674,-336,2.7),(-666,-336,2.5),(-619,-306,2.1),
                  (-612,-306,2.4),(-642,-274,1.55),(-664,-271,1.75),(-670,-271,1.7),
                  (-672,-387,1),(-648,-374,1),(-640,-400,1.6),(-630,-401,1.5)]:
        garden_tree(v,x,y,r)
    # 北缘翠水。厨台以东为两图间余段，仍按同一条主线续画。
    keys=p.reach('W5','GREEN','KITCHEN','NE_IN')
    a=p.pt('KITCHEN')
    east=lerp(a,p.pt('GREEN_BR'),10/36)
    v.path([east,a],3,WATER,SEA)
    v.trace([east,a],BLUE)
    v.river(p,keys)
    v.path(p.paths['RING'][3:],4,'#e7efdd',GREEN)
    v.line(p.paths['RING'][3:],GREEN,1.12,'movement','6 3')
    routes='FRUIT DUTY PASS DINE AID GAL AIDE MAID TAP0 TAP1 TAP2 WINERY COOKIN DISH JAR DRAW0 DRAW1 GUEST QUEEN CROOK PAVIL INNER COURT HBACK FEAST_N FEAST_S N_T S_T'.split()
    draw_runs(v,p,routes,'under',ext)
    selected=[o for o in p.objects if o.row['sheet']==SHEETS[1] and o.row['building']!='E_YARD']
    layer(v,selected,scope=expand(ext,2))
    draw_runs(v,p,routes,'above',ext)
    # 各门的开向、主柱、内轴及拟建篱垣均与局部图复用。
    for k in ('E_WINE','E_COOK','E_DORM','E_LIGHT','E_SEVEN','E_SLEEP','E_NFEAST','E_SFEAST'):
        bb=p.rect(k)
        x,n,r,b=bb
        v.dimx([x,r],b+1.9,None,5.9)
    v.dimx([-675.5,-644.5,-629,-589],-398.3,None,7.2)
    v.dimx([-749,-715,-713,-683],-337.1,None,6.8)
    v.dimy([-334,-306],-678,None,6.4)
    for a,b,txt,sz,col in [
        (-779,-401,'园南门外   /   003',11,RED),(-763,-386,'环池路 4000  ·  通廊无闩',9,GREEN),
        (-751,-372,'送果廊 3500',9,RED),(-728,-387,'果廊跨溪',8.5,BLUE),
        (-718,-404,'环池旧桥',8.7,GREEN),(-693,-414,'翠水   W5   ←   下游',10.5,BLUE),
        (-681,-399,'洗瓮场',8,BLUE),(-653,-404,'酒台',7,BLUE),(-600,-404,'厨台',7,BLUE),
        (-630,-415,'北接杂役院',8,RED),(-642,-412,'小桥',8,RED),
        (-667,-387,'酿酒坊',7.8,INK),(-649,-387,'酒库',7.7,INK),(-668,-374,'果房',7.6,INK),
        (-652,-377,'酒瓮',7,RED),(-640,-376,'夹道',7.8,RED),(-616,-391,'灶房',7.6,INK),
        (-598,-390,'薪房',7.5,INK),(-615,-377,'备膳房',7.3,INK),(-599,-375,'食材库',8.2,INK),
        (-601,-382,'天厨从东侧入',7.7,BLUE),(-695,-370,'收果  /  廊西端',8.3,RED),
        (-665,-358,'北廊  ·  酒膳向西',9.1,RED),(-615,-366,'阁道止于北廊',7.7,PLUM),
        (-615,-340,'普通侍女院',8.2,INK),(-631,-351,'西舍',7.6,INK),(-606,-348,'东舍',7.6,INK),
        (-651,-341,'下阶',7.8,OCHRE),(-703,-340,'北门',7.8,RED),(-716,-344,'北宴阁',9.3,INK),
        (-732,-293,'南宴阁',9.3,INK),(-737,-321,'瑶  台',15,RED),
        (-702,-320,'宝阁   主宴',9.4,RED),(-649,-325,'前庭  +9.00',12.4,OCHRE),
        (-600,-330,'东门',9,INK),(-589,-315,'I55 落客',7,RED),
        (-667,-311,'赴宴向西',9.4,OCHRE),(-692,-302,'南门',8.1,PLUM),
        (-665,-297,'南院门',7.5,OCHRE),(-681,-288,'内廊',7.6,PLUM),
        (-686,-282,'内门',7.7,PLUM),(-661,-282,'光碧堂',10,INK),(-651,-295,'堂后廊',7.5,PLUM),
        (-618,-281,'七仙女院   /   共庭',9.2,INK),(-619,-275,'公厅',8.5,INK),
        (-643,-288,'西门',7.6,PLUM),(-625,-267,'白环树',8.2,GREEN),
        (-670,-268,'曲桥  3600',9,PLUM),(-699,-267,'寝阁',10,INK),
        (-729,-259,'洲西南小亭',8,INK),(-702,-250,'寝阁洲',9.5,GREEN),
        (-747,-265,'南    湾',16,BLUE),(-769,-295,'瑶台前三洲  ·  全景见 001',9.5,BLUE),
        (-768,-328,'西望弇山',10,BLUE),(-774,-345,'瑶  池   +6.00',13,BLUE)]:
        v.mark((a,b),txt,sz,col,40 if sz>=9 else 25,28 if sz>=9 else 21)
    for j,x in enumerate(SEVEN_X):
        v.mark((x,-289),f'室 {j+1}',6.5,INK,8,9)
    for i,(a,b,text) in enumerate([(-742,-415,'闭门后，环池路留在院墙外'),
                                   (-621,-253,'侍女分住两院，来往各循自门'),
                                   (-621,-246,'九凤丹霞扆与碧玉盆详 05')]):
        v.mark((a,b),text,8.4,PALE,38,17,False)
    s.scale(105,2074,50,4,5)
    for j,(color,text) in enumerate([(OCHRE,'来宾  /  东门'),(RED,'送膳与采桃  /  北门'),
                (PLUM,'王母  /  南门'),(BLUE,'天厨援宴  /  取水'),(GREEN,'环池公路'),
                (INK,'实墙剖线'),(GOLD,'屋檐投影')]):
        s.key(368+265*j,2075,color,text,8.9)
    s.end()


def service_panel(s,p):
    s.panel('02',(2276,108,3075,1050),'翠水北岸    /   杂役院','1∶100',True)
    v=View(s,2338,199,(-671,-520))
    v.rect(p.rect('E_SERVICE'),TINT)
    items=base_items(p,'SERVICE')
    layer(v,items,scope=(-673,-521,-599,-438))
    v.dimx([-671,-636,-601],-523,None,7)
    v.dimy([-520,-440],-673,None,7)
    v.dimx([-665,-639,-633,-607],-494,None)
    v.line([(-636,-488),(-636,-450)],RED,1.2,'movement','6 3')
    for i in range(11):
        v.line([(-637.8,-450+.8*i),(-634.2,-450+.8*i)],INK,.55,'stair')
    v.trace(p.runs['Y_STEP'][1],RED,1.25)
    for pt,txt in [((-652,-503),'酒坊住舍'),((-620,-503),'庖厨住舍'),
                   ((-658,-463),'器具间'),((-616,-463),'值房'),
                   ((-647,-479),'共用庭院   +16.00'),((-624,-445),'南门  +14.00'),
                   ((-648,-445),'西接共用便道')]:
        v.mark(pt,txt,9.6,INK,31,18)
    s.scale(2345,1023,50,3,5)
    s.text(3053,1027,'南下过小桥至酒厨夹道    ·    见 01',8,RED,'end',True)
    s.end()


def car_panel(s,p):
    s.panel('03',(2276,1065,3075,1750),'东门外回车坪    /    实车扫掠','1∶100',True)
    v=View(s,2405,1190,(-582,-344))
    ring=p.work['ring']
    v.poly(ring,TINT,INK,1.15,'building')
    v.rect((-563,-344,-557,-332),'none',GOLD,.8,'projection',' stroke-dasharray="5 2"')
    poses,stop=p.work['poses'],p.work['stop']
    best,idx,edge0,edge1=p.work['hit']
    # 连续扫掠用各边角的短带包覆，另叠所有 1762 个实际姿态的并集。
    for pos in poses:
        v.poly(outline(p,pos),'#beded3')
    for j in range(0,len(poses),48):
        v.poly(outline(p,poses[j]),'none','#619786',.43,'vehicle')
    v.line(poses,SEA,1.2,'movement')
    for j in (62,300,693,1040,1407,1710):
        s.arrow(v.q(poses[j-5]),v.q(poses[j]),SEA,1.3,6)
    for i,col in [(stop,OCHRE),(idx,RED)]:
        pos=poses[i]
        v.poly(outline(p,pos),FLESH if col==OCHRE else ROSE,col,1.36,'vehicle')
        v.line([xyrot(*pos,-2,0),xyrot(*pos,4,0)],col,1.6,'vehicle')
        s.arrow(v.q(xyrot(*pos,-.25,0)),v.q(xyrot(*pos,4,0)),col,1.4,7.6)
    v.line([edge0,edge1],RED,1.5,'dimension')
    v.trace([p.work['foot'],p.pt('I55'),(-591,-320)],OCHRE,1.8)
    v.line([(-582,-322),(-582,-318)],RED,1.8,'seam')
    v.line([(-563,-337),(-557,-337)],RED,1.4,'seam')
    v.dimx([-582,-538],-295,None,7.3)
    v.dimy([-344,-298],-584,None,7.3)
    v.mark((-575,-337),'I47  单放',8.2,RED)
    v.mark((-587,-315),'I55  落客',7.8,OCHRE)
    v.mark((-560,-316),'R 12000',9.6,INK)
    v.mark((-560,-312),'原坡返回',8.2,GREEN)
    v.mark((-571,-330),'净退 2015',7.6,RED)
    s.note(2872,1170,'礼车 + 四骏外廓',[
        '前悬 5500    后悬 3500',
        '宽 3200    高 4800',
        'R12   右左右复曲线',
        '转角 60° / 300° / 60°',
        f'{len(poses)} 姿态，步长 ≤ 50',
        '曲率误差扣 36.934 mm',
        f'第 {idx+1} 姿态余 {p.summary["turn"]:.3f} m'],8.2,21)
    s.note(2872,1374,'落客才开放步带',[
        f'第 {stop+1} 姿态停车',
        '西侧下客至 I55',
        f'步行 {p.summary["drop_len"]:.3f} m',
        '落客后清场再起步',
        '坡内不交会，不穿宫门'],8.2,21)
    s.key(2873,1531,RED,'最窄姿态',8.1)
    s.key(2873,1553,OCHRE,'落客姿态',8.1)
    s.key(2873,1575,SEA,'车轴轨迹',8.1)
    s.key(2873,1597,INK,'净边界',8.1)
    s.scale(2881,1650,30,4,3)
    s.text(2304,1710,'北端咽喉净宽 6000     /     I47 放车线与候车带分时     /     青色为车驾实外廓并集',8,INK,'start',True)
    s.end()


def approach_panel(s,p):
    s.panel('04',(2276,1765,3075,2105),'监南单车坡与地面膳道','横 1∶400    竖 1∶100')
    path=p.paths['COACH'][2:]
    profile(s,2336,2016,path,2.5,10,8,25,['I07 +20.00','石涵 +12.74','坡脚','I47'],(OCHRE,INK),fs=7.8)
    for y,z,title,col in [(-412,24,'阁道 +24.00',PLUM),(-385,10.1,'膳道 +10.10',BLUE)]:
        x=2336+2.5*(y+610)
        h=2016-10*(z-8)
        s.polyrect((x-5,h,x+5,h+12 if col==PLUM else h+2),col)
        s.label(x-21,h-18,title,7.8,col,42,25)
        if y==-412:
            s.line([(x,h+12),(x,2016-10*(11.288-8))],PLUM,.7,'dimension','4 2')
            s.label(x+37,h+55,'净 11512',7.5,PLUM)
    s.text(2300,2054,'X −560  单向下行    ·    坡 4.40%    ·    扣俯仰后余高 1250    ·    侧余各 1400',8.8,INK,'start',True)
    s.text(2300,2080,'天厨走地面，Y −385 与礼车同高须错时。X −578 过阁道下，实净 6567。',8.6,BLUE)
    s.end()


def hall_panel(s,p):
    s.panel('05',(25,2120,1495,3055),'宝阁与瑶台    /    西向临池，剖切索引 A、B','1∶50',True)
    v=View(s,105,2344,(-749,-332),50)
    v.rect((-751,-334,-715,-306),WATER)
    v.rect((-713,-334,-683,-306),BONE)
    layer(v,[o for o in base_items(p,'TERRACE','HALL') if o.shape=='floor'])
    v.grid(HALL_X,HALL_Y,3.8,7.5,west=1.8)
    v.dimx([-749,-715,-713,-683],-338.6,None,7.6)
    v.dimx([-749,-683],-339.85,None,7.6)
    v.dimy([-328,-312],-749.85,None,6.8)
    v.dimx([-749,-732,-728,-715],-309.7,None,7)
    v.dimx([-713,-683],-303.6,None,7)
    v.dimy([-334,-306],-679.95,None,6.75)
    layer(v,base_items(p,'HALL','TERRACE'),floors=False)
    for key in ('FEAST_N','FEAST_S','N_T','S_T','QUEEN','DINE','GUEST'):
        draw_runs(v,p,[key],'above',(-749,-334,-683,-306))
    v.section('A',(-751.5,-320),(-681.8,-320))
    v.section('B',(-698,-335.6),(-698,-304.5),True)
    v.mark((-735,-321),'瑶  台',19,RED,64,45)
    v.mark((-735,-318.5),'完成面  +9.000',9.7,BLUE,58,42)
    v.mark((-744,-324),'临水  /  弇山',10,BLUE,38,34)
    for a,b,t in [(-706,-320,'明间挑空'),(-697.4,-322.7,'碧玉盆'),(-695.4,-318.2,'主座'),
                  (-692,-320,'九凤丹霞扆'),(-687.6,-325.3,'前庭来宾'),(-705,-329.4,'北席'),
                  (-705,-310.3,'南席'),(-702,-324.4,'北侧门送膳'),(-702,-315.8,'王母入席'),
                  (-721,-330,'北折廊'),(-723,-310.8,'南折廊'),(-732,-333,'向北宴阁'),(-733,-308,'向南宴阁')]:
        v.mark((a,b),t,8.4,INK,34,26)
    s.note(60,2945,'主阁梁下 5000，双扇各厚 120',[
        '东西门洞 5200，开尽净 4960。南北门洞 4400，净 4160。内金柱径 640。',
        '客从扆后两侧绕席，王母从南门入。北廊酒膳不借前庭，西面通瑶台。'],9.1,23)
    s.scale(1154,2987,50,5,2.5)
    s.end()


class Elev:
    """立剖同尺度，基线向上为正。檐口折线、斗栱、檩、枋、柱脚分绘。"""
    def __init__(self,s,x,y,scale):
        self.s,self.x,self.y,self.k=s,x,y,1000/scale
        self.v=View(s,x,y,(0,0),scale)

    def q(self,u,z):
        return self.x+u*self.k,self.y-z*self.k

    def bar(self,x0,z0,x1,z1,fill=INK,stroke=INK,w=.6):
        self.s.polyrect((*self.q(x0,z1),*self.q(x1,z0)),fill,stroke,w,'section')

    def path(self,pts,color=INK,w=.58,dash=''):
        self.s.line([self.q(*pt) for pt in pts],color,w,'section',dash)

    def poly(self,pts,fill=WOOD,stroke=INK,w=.62):
        self.s.poly([self.q(*pt) for pt in pts],fill,stroke,w,'section')

    def base(self,left,right):
        self.bar(left,-.4,right,0,STONE)
        self.path([(left-1,-.4),(right+1,-.4)],INK,1)
        for i in range(ceil((right-left)*.5)):
            u=left+2*i
            self.path([(u,-.4),(u+.4,0)],PALE,.32)

    def column(self,u,z0,z1,w=.48):
        self.bar(u-w*.5,z0,u+w*.5,z1,RED,INK,.47)
        self.bar(u-w*.85,z0,u+w*.85,z0+.18,STONE,INK,.42)
        self.bar(u-w*.64,z0+.18,u+w*.64,z0+.35,GOLD,INK,.36)
        for i in range(3):
            a=w*(.7+.35*i)
            self.bar(u-a,z1+.14*i,u+a,z1+.14*(i+1),GOLD if i!=1 else RED,INK,.42)

    def lintels(self,width,z=5):
        half=width/2
        self.bar(-half-.5,z,half+.5,z+.28,RED)
        self.bar(-half-.9,z+.34,half+.9,z+.61,WOOD)
        self.bar(-half-1.16,z+.65,half+1.16,z+.83,INK)

    def windows(self,grid,z=0,open_middle=False):
        for i,(a,b) in enumerate(PAIRS(grid)):
            if open_middle and a<0<b:
                continue
            cnt=max(2,round((b-a)/1.35))
            for j in range(cnt):
                x=a+(b-a)*j/cnt+.12
                r=a+(b-a)*(j+1)/cnt-.12
                self.bar(x,z+.24,r,z+4.66,FLESH,OCHRE,.47)
                self.bar(x+.1,z+.4,r-.1,z+1.4,WOOD,OCHRE,.35)
                for k in range(1,4):
                    self.path([(x+(r-x)*k/4,z+1.5),(x+(r-x)*k/4,z+4.5)],OCHRE,.31)
                for k in range(4):
                    self.path([(x,z+1.62+k*.91),(r,z+1.62+k*.91)],OCHRE,.3)

    def roof(self,width,z,top,hip=.44,cut=False,opening=False):
        r=width/2
        peak=r*hip
        side=[(r,z+1.3),(r*.91,z+1),(r*.78,z+1.08),
              (r*.66,z+(top-z)*.4),(peak,top-.4)]
        if top-z<3.2:
            side=[(r,z+1.05),(r*.87,z+.78),(r*.68,z+.92),(peak,top-.22)]
        edge=[(-x,y) for x,y in side]+list(reversed(side))
        if cut:
            for sign in (-1,1):
                sidecut=[(sign*x,y) for x,y in side]
                self.poly(sidecut+[(sign*x,y-.34) for x,y in reversed(side)],INK)
                for x,y in sidecut[1:-1]:
                    self.s.poly(ellipse(self.q(x,y-.43),.13*self.k,.13*self.k,12),WOOD,INK,.37,'section')
                self.path([(sign*r*.45,z+.8),(sign*peak,top-.45)],OCHRE,.83)
            if not opening:
                self.path([(-peak,top-.4),(peak,top-.4)],INK,1.5)
        else:
            self.poly(edge+[ (r*.92,z+.65),(-r*.92,z+.65) ],'#446967',DARK,.9)
            count=round(width*1.25)
            for i in range(1,count):
                t=2*i/count-1
                u=r*t
                self.path([(u,z+.67+.42*abs(t)**9),(peak*t,top-.4)],'#98aca0',.35)
            self.path([(-r,z+1.26),(-r*.91,z+.8),(0,z+.57),(r*.91,z+.8),(r,z+1.26)],GOLD,1.05)
        if not opening:
            self.bar(-peak-.36,top-.4,peak+.36,top-.19,GOLD)
        for sign in (-1,1):
            q=sign*peak
            self.poly([(q,top-.4),(q+.81*sign,top),(q+.71*sign,top-.54),(q,top-.7)],GOLD,INK,.46)

    def datum(self,u,z,world,side=1,label='',fs=6):
        tick_height(self.s,*self.q(u,z),z+world,label,side,INK,fs)

    def label(self,u,z,txt,fs=7.3,col=INK,dx=24,dy=18):
        self.s.label(*self.q(u,z),txt,fs,col,dx,dy)

    def dim(self,grid,z=-1.65,fs=6.4):
        self.v.dimx(grid,-z,None,fs)


def hall_frame(e,grid,facade=False,section=True):
    span=grid[-1]-grid[0]
    e.base(-span/2-2,span/2+2)
    if facade:
        e.windows(grid,open_middle=True)
    for u in (grid if facade else [grid[0],grid[-1]]):
        e.column(u,0,5)
    for sign in (1,-1):
        e.column((8 if span==26 else 7.5)*sign,0 if not facade else 5,9.4,.64)
    # 宝阁下檐刻意断开明间，剖切面有梁托，无实心夹层。
    for sign in (-1,1):
        a,b=sorted([sign*(span/2-5.3),sign*(span/2+1)])
        e.bar(a,5,b,5.42,RED)
    if facade:
        e.lintels(span)
    e.roof(span+4,5,10.45,hip=(16 if span==26 else 14)/(span+4),cut=section,opening=section)
    e.lintels(span-10,9.4)
    e.roof(span-6,9.4,16,cut=section)
    e.dim(grid)


def hall_sections(s,p):
    s.panel('06',(1510,2120,3075,3055),'宝阁    /    A—A 纵剖、B—B 横剖与临池西立面','1∶50')
    e=Elev(s,2647,2498,50)
    s.text(1539,2188,'A—A     西  →  东    从瑶台栏头到前庭',10.4,RED,'start',True)
    hall_frame(e,[u+698 for u in HALL_X])
    e.bar(-51,-.55,-17,0,STONE)
    e.bar(-17,-.44,-13,0,WOOD)
    e.bar(-51,0,-50.72,1.15,STONE)
    for obj in base_items(p,'TERRACE'):
        if obj.shape=='pier' and obj.y>-320:
            u=obj.x-p.pt('E_HALL')[0]
            e.bar(u-obj.w/2,obj.z-9,u+obj.w/2,obj.z+obj.h-9,STONE)
    e.path([(-52,-7.5),(-17,-7.5)],OCHRE,.96)
    e.label(-37.4,-6.45,'池床 +1.500',7.6,OCHRE)
    e.path([(-52,-3),(-17,-3)],BLUE,.93)
    e.path([(-52,-2.4),(-17,-2.4)],SEA,.53,'5 2')
    e.bar(-.4,0,1.1,.82,WOOD)
    e.poly([(-.22,.82),(.92,.82),(.98,1.25),(-.28,1.25)],'#66b9a5')
    e.bar(2.29,0,3.71,.77,WOOD)
    e.bar(3.5,.77,3.71,1.58,RED)
    e.bar(4.47,0,4.83,3.45,RED)
    e.dim([-51,-17],2.8,8)
    e.datum(-48,0,9,1,'瑶台 ')
    e.datum(15,5,9)
    e.datum(15,9.4,9)
    e.datum(7.7,16,9)
    e.label(-30,1.6,'面西望弇山   /   栏高 1150',8,GREEN)
    e.label(-35,-1.5,'常 +6.00      汛 +6.60',7.5,BLUE)
    e.label(-1.5,3.1,'净 5000',7.5,RED)
    e.label(7.7,2.4,'丹霞扆',7.2,RED)
    s.note(1544,2252,'A 轴节点    /    满堂无顶板',[
        '台面至常水 3000，汛期仍高 2400。石墩落湖床 +1.50。',
        '上檐脊 +25.00。下檐分组隐藏，保留挑空与真实阴影。',
        '座西为碧玉盆，扆高 3450。宾客经扆北折入，不走南门。'],9.2,23)
    s.line([(1534,2653),(3047,2653)],RULE,.68,'frame')
    s.text(1541,2661,'临池西立面     /     五开间  24000',9,RED,'start',True)
    s.text(2324,2661,'B—B     北  →  南    /    两侧设席',9,RED,'start',True)
    grid=[u+320 for u in HALL_Y]
    for i,at in enumerate([1885,2669]):
        e=Elev(s,at,3005,50)
        hall_frame(e,grid,not i,bool(i))
        if i:
            for sign in (-1,1):
                e.bar(6*sign-.575,0,6*sign+.575,.78,WOOD)
                e.bar(7.25*sign-.385,0,7.25*sign+.385,.18,RED)
            e.label(0,3,'中堂挑空',9.5,RED)
            e.datum(14.4,5,9)
            e.datum(14.4,0,9)
        else:
            e.datum(14.4,5,9)
            e.datum(14.4,0,9)
    s.end()


def supply_panel(s,p):
    s.panel('07',(25,3070,1520,3527),'翠水纵剖   /   厨、酒分台，污洗在下游','横 1∶100    竖 1∶50')
    keys=p.reach('W5','GREEN','KITCHEN','FRUIT_BR')
    pts=[p.pt(q) for q in keys]
    xs,Y=profile(
        s,101,3301,pts,10,20,6,11.5,[f'{num(q[2])}' for q in pts],
        (BLUE,BLUE),[([p.nodes[k]['bed_m'] for k in keys],OCHRE,''),
                     ([p.nodes[k]['flood_m'] for k in keys],SEA,'4 2')],7.6)
    rows=['厨院取水','杂役小桥','酒坊取水','洗瓮场','环池旧桥','送果廊']
    for i,(u,k) in enumerate(zip(xs,keys)):
        s.text(u,3153,rows[i],8.7,RED if i==3 else INK,'middle',True)
        s.text(u,3327,k,7.7,INK,'middle',True)
        if k in p.work:
            z,t,_=p.work[k]
            s.polyrect((u-16,Y(z),u+16,Y(z-t)),INK)
        else:
            z=p.nodes[k]['flood_m']+.35
            s.polyrect((u-18,Y(z),u+18,Y(z-.32)),GOLD)
    s.key(72,3367,BLUE,'常水',8.8)
    s.key(214,3367,SEA,'汛水',8.8)
    s.key(360,3367,OCHRE,'渠底',8.8)
    s.text(550,3367,'取水台顶高于汛位 350    /    洗液入封底沉渣槽，净桶和污瓮不共台',8.6,INK,'start',True)
    s.table(57,3401,[169,208,208,208,208,210,218],[
        ['控制 m',*rows],
        ['台顶或桥面',*[num(p.work[k][0] if k in p.work else p.nodes[k]['flood_m']+.35) for k in keys]],
        ['常水 / 汛水',*[csv([p.pt(k)[2],p.nodes[k]['flood_m']],' / ') for k in keys]],
        ['净空 / 台上余高',*[num(p.work[k][2] if k in p.work else .35) for k in keys]]],24,8.9)
    s.end()


def node_panel(s,p):
    s.panel('08',(1535,3070,3075,3527),'器物放样   /   九凤丹霞扆、碧玉盆与曲桥内门','1∶20    /    1∶60')
    e=Elev(s,1752,3400,20)
    s.text(1571,3153,'扆    /    西向正投影   1∶20',9.7,RED,'start',True)
    e.bar(-2.7,0,2.7,3.45,RED)
    e.bar(-2.56,.13,2.56,3.32,'#d58c4e',GOLD)
    for j in range(-4,5):
        x=j*.544
        z=3.13-.072*abs(j)
        e.poly([(x-.24,.46),(x-.2,z-.58),(x,z),(x+.2,z-.58),(x+.24,.46)],RED,GOLD,.95)
        e.path([(x,.48),(x-.14,1.58),(x+.12,2.12),(x,z-.12)],WOOD,1.42)
    e.dim([-2.7,2.7],-.55,7.5)
    e.v.dimy([-3.45,0],-3.08,None,7.1)
    s.text(1752,3486,'5400 × 360 × 3450     ·     九翎背架',8.3,INK,'middle',True)
    e=Elev(s,2144,3400,20)
    s.text(2020,3153,'盆与承案    /    1∶20',9.7,RED,'start',True)
    e.bar(-1.475,.61,1.475,.82,WOOD)
    for a in (-1.28,1.28):
        e.bar(a-.07,0,a+.07,.61,RED)
    e.poly([(-.63,1.25),(-.56,.98),(-.4,.82),(.4,.82),(.56,.98),(.63,1.25)],'#75c6b1',INK)
    e.path([(-.55,1.25),(-.48,1.04),(-.35,.92),(.35,.92),(.48,1.04),(.55,1.25)],SEA,.7)
    e.dim([-1.475,1.475],-.55,7.4)
    e.dim([-.63,.63],1.84,7.4)
    e.s.poly(ellipse(e.q(0,3.25),31.5,31.5,48),FOAM,INK,.74,'fixture')
    e.s.poly(ellipse(e.q(0,3.25),27.5,27.5,48),'#71bbaa',SEA,.55,'fixture')
    s.text(2144,3486,'盆口净 1100    ·    台面 +9.820',8.3,INK,'middle',True)
    v=View(s,2580,3204,(-681,-283),60)
    s.text(2381,3133,'内门与曲桥    /    1∶60',9.7,RED,'start',True)
    v.path([(-681,-284.5),(-681,-273),(-677,-273),(-677,-267),(-689,-267)],3.6,WOOD,OCHRE)
    for it in base_items(p,'PAL'):
        if it.row['name'].startswith('内门闩'):
            show_item(v,it)
    v.trace([(-689,-267),(-677,-267),(-677,-273),(-681,-273),(-681,-284.5)],PLUM,1.42)
    v.dimx([-683,-679],-285.25,None,6)
    s.note(2740,3208,'内门收桥以北',[
        '双扇内开，原洞 4000。',
        '开尽扣双扇，净 3760。',
        '桥面净 3600，等高 +9。',
        '转角同宽搭接，不设突槛。',
        '王母北折，西行入南门。'],8.6,23)
    s.end()


def landing_details(s,p):
    s.panel('09',(25,3542,1025,4110),'南宴阁    /    水下支承与落床剖面','1∶80',True)
    v=View(s,295,3814,p.pt('E_SFEAST'),80)
    floor=next(o for o in base_items(p,'SFEAST') if o.shape=='floor')
    piers=[o for o in base_items(p,'SFEAST') if o.shape=='pier']
    xs=sorted({o.x for o in piers})
    ys=sorted({o.y for o in piers})
    v.rect(expand(floor.box,1),FOAM)
    v.rect(floor.box,'none',PALE,.71,'projection',' stroke-dasharray="6 3"')
    v.grid(xs,ys,4,7.1)
    for it in piers:
        v.poly(it.poly(),STONE,INK,.9,'building',f' data-object="{it.row["id"]}"')
        v.rect(expand(it.box,-.21),INK)
    v.section('D',(-743.7,ys[-1]),(-716.3,ys[-1]))
    v.dimx([floor.box[0],floor.box[2]],-281.8,None,8)
    v.mark((-732.55,-293),'栿底 +8.720',7.2,INK,21,28)
    e=Elev(s,761,3847,80)
    e.bar(-11.8,-.28,11.8,0,STONE)
    e.bar(-11.7,0,-11.3,5,RED)
    e.bar(11.3,0,11.7,5,RED)
    e.lintels(23)
    e.roof(25.9,5,9.75,cut=True)
    e.path([(-14,-7.5),(14,-7.5)],OCHRE,1.05)
    for o in piers:
        if o.y==ys[-1]:
            a=o.x+730
            e.bar(a-o.w/2,o.z-9,a+o.w/2,o.z+o.h-9,STONE)
    for z,c in [(-3,BLUE),(-2.4,SEA)]:
        e.path([(-14,z),(14,z)],c,.95,'4 3' if c==SEA else '')
    e.datum(12.6,0,9)
    e.datum(14.2,-7.5,9)
    e.datum(12.6,5,9)
    e.label(0,2.4,'净 5000',8.4,INK)
    e.dim([x+730 for x in xs],-9.65,7.6)
    s.text(761,3644,'D—D     /     南排柱 · 朝北看',9.2,RED,'middle',True)
    s.note(73,4005,'两排五列    /    石柱 860 × 860 × 7220',[
        '底面 +1.500，柱顶承地栿。图中虚线为底栿投影。',
        '北排接折廊与登台廊，上面层同为 +9.000。'],8.9,23)
    s.key(560,4014,BLUE,'常水 +6.000',8.6)
    s.key(720,4014,SEA,'汛水 +6.600',8.6)
    s.scale(562,4073,62.5,4,5)
    s.end()

    s.panel('10',(1040,3542,2022,4110),'送果廊    /    共路四十二米与独立水跨','1∶50',True)
    a,b=p.paths['FRUIT'][1:3]
    v=View(s,1110,3723,a,50)
    rows=[it for it in base_items(p,'PAL') if it.row['name'].startswith('通廊明柱')]
    v.path([a,b],4,TINT,GREEN,.9)
    v.rect((a[0],a[1]-3.15,b[0],b[1]+3.15),'none',GOLD,.76,'projection',' stroke-dasharray="5 3"')
    v.dimx([a[0]]+sorted(set(o.x for o in rows))+[b[0]],-383.8,None,7.6)
    v.dimy([-381,-377],-746.3,None,7)
    for it in rows:
        show_item(v,it)
    v.trace([a,b],RED,1.2,86)
    v.line([(-790,-379.95),(-748,-379.95)],GREEN,.94,'movement','6 3')
    v.section('E',(-774,-383),(-774,-375),True)
    v.mark((-783,-378.1),'园南门接入',8,RED,12,16)
    v.mark((-761,-378.1),'向东至翠水',8,BLUE,24,16)
    s.text(1219,3844,'E—E    /    共用廊横断面',9.2,RED,'middle',True)
    e=Elev(s,1224,4031,50)
    e.bar(-2.9,-.24,2.9,0,STONE)
    for sign in (-1,1):
        e.column(sign*2.5,0,5,.36)
    e.bar(-2.8,5,2.8,5.35,RED)
    e.roof(6.3,5,6.8,cut=True)
    e.dim([-2.32,2.32],-1.2,7.4)
    e.label(0,2.6,'净 5000',8,RED)
    e.datum(3.55,0,9.5)
    e.datum(3.55,5,9.5)
    s.text(1556,3844,'翠水    /    FRUIT_BR 中心净高',9.2,RED,'middle',True)
    e=Elev(s,1556,3955,50)
    z,t,free=p.work['FRUIT_BR']
    n=p.nodes['FRUIT_BR']
    e.bar(-5,-t,4,0,STONE)
    for u in (-4.7,3.7):
        e.bar(u-.3,n['bed_m']-z,u+.3,-t,STONE)
    r=n['width_m']/2
    e.bar(-r,n['bed_m']-z,r,p.pt('FRUIT_BR')[2]-z,WATER,BLUE)
    e.path([(-r,n['flood_m']-z),(r,n['flood_m']-z)],SEA,1,'4 2')
    e.dim([-r,r],n['bed_m']-z-.95,7.3)
    for x,h in ((4.2,0),(4.2,-t),(4.2,n['flood_m']-z),(4.2,p.pt('FRUIT_BR')[2]-z)):
        e.datum(x,h,z)
    s.note(1752,3852,'分段留净',[
        '敞廊柱轴相距 5000，径 360。',
        '柱间 4640，公共带保持 4000。',
        '送果通带 3500，共面无闩。',
        '东端出廊，另从果廊桥跨水。',
        '两侧旧路不借园门与宫门。',
        f'桥厚 {mm(t)}，汛期余高 {mm(free)}。'],8.5,24)
    s.scale(1753,4071,40,4,2)
    s.end()

    s.panel('11',(2037,3542,3075,4110),'东门候行    /    场外绕行与停稳后落客','1∶100',True)
    v=View(s,2109,3644,(-603,-333),100)
    v.rect((-582,-335,-538,-298),TINT)
    v.line([(-582,-335),(-582,-298),(-538,-298),(-538,-335)],INK,.86,'boundary')
    v.line([(-582,-335),(-538,-335)],RULE,.6,'projection','4 3')
    pts=p.paths['GUEST'][1:]
    pts=[(-513,-300,8)]+pts[1:]
    v.path(pts,7,FLESH,PALE)
    v.path(p.runs['VERGE'][1],3,WOOD,OCHRE)
    v.path(p.paths['DROP'],4,FLESH,OCHRE)
    layer(v,base_items(p,'GATE'))
    for o in base_items(p,'YARD'):
        if o.shape=='round':
            show_item(v,o)
    pos=p.work['poses'][p.work['stop']]
    v.poly(outline(p,pos),FLESH,OCHRE,1.1,'vehicle')
    v.trace([p.work['foot'],p.pt('I55'),(-596,-320)],OCHRE,1.7)
    v.trace(pts,RED,1.35)
    v.trace(p.runs['VERGE'][1],RED,1.35)
    v.line([(-582,-322),(-582,-318)],RED,1.8,'seam')
    v.trace([(-524,-307),(-524,-289)],GREEN,1.46)
    v.dimx([-598,-582],-329,None,7.7)
    for x,y,t,col in [(-593,-324.5,'东门',INK),(-585,-316,'I55',OCHRE),
                      (-552,-315,'场内停稳再下客',INK),(-571,-333,'北接回车场 03',GREEN),
                      (-585,-304,'步道绕行',RED),(-562,-300,'场界',INK),
                      (-527,-319,'文昌来客',RED),(-517,-293,'南堤',GREEN)]:
        v.mark((x,y),t,8.3,col,32,18)
    s.text(2077,4067,'场外步道 3000，沿东、南两边绕行后接东门外步带。    /    落客的短线只在车辆停稳时开放。',9,INK,'start',True)
    s.scale(2637,4066,50,4,5)
    s.end()

def sheet2(p):
    s=Paper(p,2,3100,4200,'瑶池别宫、宝阁与北廊','三阁分席 · 内廊与曲桥 · 两院分户 · 送果送膳 · 回车落客',
            'GAR     /     L_TG_YaoChi     /     临水阁榭')
    platforms(s,p)
    service_panel(s,p)
    car_panel(s,p)
    approach_panel(s,p)
    hall_panel(s,p)
    hall_sections(s,p)
    supply_panel(s,p)
    node_panel(s,p)
    landing_details(s,p)
    return s.finish()


# ---- 蟠桃园。总平上的每株树都可由 data-object 回到相应树号。----
def orchard_panel(s,p):
    s.panel('01',(25,108,2895,3006),'蟠桃园全园放样    /    坡地三园、三潭与东墙外力士院','1∶80',True)
    v=View(s,156,226,(-887,-585),80)
    for j,(title,age,fruit,n,b) in enumerate(GROVES):
        v.rect((-887,n,-737,b),['#f4eff4','#fff1ec','#fdf5df'][j])
        h=(n+b)/2
        u,cy=v.q((-887,h))
        color=GROVE_INK[j]
        s.polyrect((39,cy-88,90,cy+88),color)
        for i,ch in enumerate(title):
            s.text(64,cy-61+29*i,ch,19,PAPER,'middle',True)
        for i,ch in enumerate(age+'熟'):
            s.text(64,cy+2+i*17,ch,10,PAPER,'middle')
        s.text(64,cy+71,'1200',9.2,PAPER,'middle',True)
    for y in (-532,-458):
        v.line([(-887,y),(-737,y)],RED,.83,'boundary','7 2')
    v.rect(p.rect('E_POWER'),TINT,PALE,.6,'boundary')
    v.dimx([-887,-737],-589.4,None,8.8)
    v.dimx([-887,-840,-790,-737],-587,None,7.4)
    v.dimy([-585,-532,-458,-391],-889.2,None,7.8)
    v.dimx([-731,-681],-519.4,None,7.8)
    v.dimy([-517,-443],-732.3,None,7)
    v.dimx([-730.5,-706,-681.5],-440.8,None,7)
    s.text(1088,214,'北墙外  /  林带隔御马监共用草场',7.3,GREEN,'middle',True)
    # 西侧 H09 在墙外 29 m，留给 001。南墙外果廊与北岸公共带同标高。
    keys=p.reach('W6','SPRING','PEACH_SRC','P_IN')
    v.river(p,keys[:-1])
    v.path([p.pt('CUL6'),(-840,-370)],3,WATER,SEA)
    v.trace([p.pt('CUL6'),(-840,-370)],BLUE,1.6)
    for i,q in enumerate(('UPPER','MIDDLE','LOWER')):
        pt=p.pt(q)
        r=p.nodes[q]['width_m']/2
        for sign in (-1,1):
            v.line([(pt[0]+r*cos(a),pt[1]+r*sin(a)) for a in
                    [sign*(.08+j*.029) for j in range(24)]],BLUE,.71,'water')
    for k in (o for o in base_items(p,'PEAR') if o.shape=='water'):
        v.poly(k.poly(),WATER,SEA,.6,'water')
    garden_keys=[key for key,q in p.runs.items() if q[3]=='garden']
    draw_runs(v,p,garden_keys,'under')
    v.path([(-706,-443),(-706,-434),(-675,-434)],3.2,WOOD,GOLD)
    v.trace([(-706,-443),(-706,-434),(-675,-434)],GREEN,1.2)
    v.path([(-892,-379.684),*p.paths['RING'][2:6]],4,'#e2edd9',GREEN)
    v.trace([(-892,-379.684),*p.paths['RING'][2:6]],GREEN,1.53,100,'8 3')
    v.trace(p.paths['FRUIT'][:4],RED,1.48)
    for o in p.trees:
        show_item(v,o)
    items=[o for o in p.objects if (o.row['sheet']==SHEETS[2] or o.tag=='CUL6') and
           o.shape!='peach' and not o.row['fade_group'].startswith('FG_TG_E_WATCH_02')]
    layer(v,items,scope=(-891,-589,-674,-369))
    draw_runs(v,p,garden_keys,'above')
    # 留出专用图例，不在密植区抽删树号。
    for a,b,t,fs,col in [
            (-843,-547,'上潭  +21.00',10,BLUE),(-807,-490,'中潭  +15.00',11,BLUE),
            (-842,-425,'下潭  +10.00',10,BLUE),(-855,-535,'临泉亭',8.5,INK),
            (-860,-500,'赏花楼',11,RED),(-854,-486,'观花台',9.8,INK),
            (-788,-498,'水阁',8.3,INK),(-815,-518,'石桥  +19.80',8,INK),
            (-765,-459,'管园馆  ·  当值',9.5,RED),(-773,-467,'册籍房',8,INK),
            (-756,-468,'仙吏值房',8,INK),(-765,-410,'土地独院',9.3,RED),
            (-762,-420,'起居正房',9,INK),(-793,-406,'花亭',8,RED),
            (-792,-387,'南门  +10',9.1,RED),(-756,-383,'送果东行',9.4,RED),
            (-843,-385,'园泉独涵',9.6,BLUE),(-870,-373,'西接 I49    /    环池路不断',9,GREEN),
            (-827,-373,'北岸入池  W6',9,BLUE),(-704,-489,'力士院  +16.00',12,RED),
            (-718,-501,'锄树力士',9.7,INK),(-694,-501,'修桃力士',9.7,INK),
            (-717,-463,'运水力士',9.7,INK),(-695,-463,'打扫力士',9.7,INK),
            (-707,-450,'农具 · 水具 · 竹篮库',8.4,INK),(-725,-485,'院西门',8.2,RED),
            (-736,-485,'东侧门',8.2,RED),(-695,-439,'东去杂役院',8.5,GREEN)]:
        v.mark((a,b),t,fs,col,44 if fs>=9 else 32,29 if fs>=9 else 24)
    # 北泉与各林的放样索引置于界外，标高、净宽和单件位姿由同一批记录反查。
    s.text(2110,214,'W6    后园独泉至北岸',14.5,RED,'start',True)
    rows=[['断面','世界 X / Y','常水','汛水','底标高','宽度']]
    for key in keys:
        q=p.pt(key)
        n=p.nodes[key]
        rows.append([n['name'],csv(q[:2],' / '),num(q[2]),num(n['flood_m']),num(n['bed_m']),num(n['width_m'])])
    s.table(2110,256,[173,170,99,99,104,100],rows,35,11.2,[2,3,4])
    s.note(2110,549,'西北泉源  (−882, −578, +25)',[
        '上潭南侧设临泉亭。中潭西上赏花楼，东接水阁。',
        '中潭北喉架石桥。下潭西支灌前园，余水走南门西涵。',
        '饮马塘出水在西墙外，绝不进三潭或洗瓮场。'],10.5,25)
    s.table(2110,668,[105,122,146,106,113,153],[
        ['分林','熟期','所植','株数','株距','冠外最小余量']]+[[a,b,c,'1200',str(mm(d)),f'{e*1000:.1f} mm'] for a,b,c,d,r,e in p.groves],32,10.6)
    s.note(2110,839,'逐株放样  /  3600 株',[
        '三角行列，冠径 1840。疏行绕开墙基、渠边、园路与房屋。',
        '冠幅为施工工作值，换树模须重跑树冠、采收与净路复核。',
        '圆冠中心为树根。图上每株绑定独立清册号。'],10.3,25)
    s.text(2110,982,'东墙外  /  两院分户，各有南门',11.5,INK,'start',True)
    # 右下：西门验算和送果交接。与共用便道之间留足图距。
    s.text(2124,2249,'守门、点册与交篮',14.2,RED,'start',True)
    s.table(2124,2298,[155,183,380],[
        ['当值','出入口','行程'],
        ['土地','南门内东侧','起居正房 → 院南门 → 花亭'],
        ['管园仙官','中园西出','值房 → 园路 → 石桥与楼台'],
        ['四类力士','院西门','东侧门入园，分赴三片桃林'],
        ['七衣仙女','园南门','通报 → 采收 → 东行送果廊'],
        ['杂役','自家南门','经小桥到北廊，见 002 / 01']],36,10.7,[3])
    s.note(2448,2562,'双闭门时  /  路权保持',[
        '南门闭锁只止入园。下面公共带净 4000，送果廊净 3500。',
        '园泉由南门西侧过涵。过桥向西仍通西磴下段 I49。'],10,26)
    # 北泉定位：不掩盖实植点。
    v.line([(-887,-578),(-882,-578),(-882,-585)],SEA,.88,'dimension','3 2')
    v.rect(frame(-882,-578,1.7,1.7),BLUE,INK,.55,'water')
    peach_grade(s,p)
    s.scale(160,2962,62.5,4,5)
    for i,(c,t) in enumerate([(BLUE,'山泉流向'),(GREEN,'公共路'),(OCHRE,'园内巡路'),(RED,'送果廊'),(INK,'实墙'),
                              (GROVE_INK[0],'后园'),(GROVE_INK[1],'中园'),(GROVE_INK[2],'前园')]):
        s.key(561+i*278,2964,c,t,10)
    s.end()


def spring_panel(s,p):
    s.panel('02',(25,3020,1515,3492),'泉眼至瑶池   /   三潭、石桥与南涵同线展剖','横 1∶200   竖 1∶80')
    keys=p.reach('W6','SPRING','PEACH_SRC','P_IN')
    pts=[p.pt(q) for q in keys]
    xs,Y=profile(s,93,3414,pts,5,12.5,4,26,
                 ['西北泉 +25','上潭 +21','中潭 +15','下潭 +10','南涵 +7.40','北口 +6.80'],
                 (BLUE,INK),[([p.nodes[k]['bed_m'] for k in keys],OCHRE,''),
                              ([p.nodes[k]['flood_m'] for k in keys],SEA,'4 2')],8.8)
    for i,pt in enumerate(pts):
        s.text(xs[i],3444,f'K {length(pts[:i+1]):.1f}',8.3,PALE,'middle')
    x=xs[1]+(xs[2]-xs[1])*32/55
    s.polyrect((x-11,Y(19.8),x+11,Y(19.1)),INK)
    s.label(x+53,Y(19.8)-24,'桥面 +19.80',8.3)
    s.polyrect((xs[4]-12,Y(9.5),xs[4]+12,Y(8.7)),INK)
    s.label(xs[4]-43,Y(9.5)-21,'涵顶 +9.50',8.3)
    s.key(802,3110,BLUE,'常水',8.8)
    s.key(970,3110,SEA,'汛水',8.8)
    s.key(1130,3110,OCHRE,'渠底',8.8)
    s.note(911,3164,'池口以后同湖面',[
        '末端 +6.80 跌入常水 +6.00。',
        '瑶池汛位 +6.60，园泉口汛位 +7.20。',
        '桥北缘高水 +18.305，桥腹 +19.100。'],8.9,19)
    s.text(55,3472,'K 为泉眼起算累计平距 m     /     潭心间取控制坡，潭内水面按各潭节点整平，跌水收在两潭之间',8.4,PALE)
    s.end()


def garden_arch(s,p):
    s.panel('03',(1530,3020,2895,3492),'赏花楼    /    上层平面、南立面及东西剖','1∶80')
    v=View(s,1612,3194,(-870.5,-510.5),80)
    for o in base_items(p,'WATCH'):
        if o.row['fade_group']=='FG_TG_E_WATCH_02_FLOOR' or o.shape in ('stair','pillar'):
            show_item(v,o)
    v.grid([-870.5,-865,-861,-855,-851,-847.5],[-510.5,-505,-499,-493.5],3.1,6.4)
    v.mark((-858,-497),'上层 +23.40',8,RED)
    v.mark((-858,-502.6),'36 级直梯',7.3,RED)
    v.dimx([-870.5,-847.5],-490.5,None,7)
    for i,x in enumerate((2162,2616)):
        e=Elev(s,x,3402,80)
        e.base(-13,13)
        grid=[-11.5,-6,-2,4,8,11.5]
        if not i:
            e.windows(grid,0,True)
        for u in (grid if not i else [grid[0],grid[-1]]):
            e.column(u,0,5)
            e.column(u*.86,5.4,10.4)
        e.lintels(23)
        if i:
            e.bar(-10.5,5,-8,5.4,STONE)
            e.bar(5,5,10.5,5.4,STONE)
            e.path([(-7.26,5.4),(4.26,0)],RED,1.45)
            for j in range(36):
                a=4.26-j*.32
                e.path([(a,-.0+j*.15),(a,(j+1)*.15),(a-.32,(j+1)*.15)],RED,.46)
        e.roof(25.8,5,7.24,cut=bool(i))
        e.lintels(19.78,10.4)
        e.roof(23,10.4,15.22,cut=bool(i))
        e.dim([-11.5,11.5],-2.2,6.9)
        e.datum(13.5,10.4,18)
        e.datum(13.5,5.4,18)
        e.datum(13.5,0,18)
    s.text(1600,3090,'二层揭顶    /    梯井不铺板',9.3,RED,'start',True)
    s.text(2051,3090,'南立面    /    重檐观花',9.3,RED,'start',True)
    s.text(2455,3090,'东西剖    /    东起西登',9.3,RED,'start',True)
    s.text(2022,3144,'正脊 +33.22',8,PALE)
    s.text(2456,3144,'踢 150    踏 320    宽 2800    梁下 5000',8,PALE)
    s.end()
    s.panel('04',(25,3506,2895,3820),'园内建筑横剖    /    台基地坪、梁下与翼角','1∶80')
    sections=[
        ('花亭','E_FLOWER',14,8.45,[-7,-3,3,7],False),
        ('土地院起居正房','E_EARTH',21,8.2,[-10.5,-6,-2.5,2.5,6,10.5],True),
        ('管园馆册籍房','E_ADMIN',13,8.2,[-6.5,-2,2,6.5],True),
        ('力士舍','E_POWER',19,8.2,[-9.5,-5,-2,2,5,9.5],True),
        ('临泉亭','E_PEAR',10,8,[-5,5],False),
        ('东岸水阁','E_PEAR',10,8.6,[-5,5],False)]
    for j,(name,parent,w,top,grid,wood) in enumerate(sections):
        x=247+j*471
        base=22.4 if j==4 else 16.8 if j==5 else p.pt(parent)[2]
        e=Elev(s,x,3751,80)
        s.text(x,3582,name+f'   /   {base:+.2f}',10.4,RED,'middle',True)
        e.base(-w/2-.5,w/2+.5)
        if wood:
            e.windows(grid,0,True)
        for u in grid:
            e.column(u,0,5)
        e.lintels(w)
        e.roof(w+([2.8,1.76,1.76,1.76,2,2][j]),5,top,cut=not wood)
        e.datum(w/2+1.5,5,base)
        e.datum(w/2+1.5,top,base)
        e.dim([-w/2,w/2],-2.9,7.2)
    s.end()


def sheet3(p):
    s=Paper(p,3,2920,3910,'蟠桃园、三潭与力士院','前园三千年 · 中园六千年 · 后园九千年    /    每园一千二百株，按根颈放线',
            'GAR     /     L_TG_YaoChi     /     山泉与果林')
    orchard_panel(s,p)
    spring_panel(s,p)
    garden_arch(s,p)
    return s.finish()


# ---- 离恨天。主层与独立层各有自己的视域和标高，禁止画一条跨坐标系的虚线直桥。----
def dou_items(p,level=1,part=''):
    prefix=f'FG_TG_E_DOU_{level:02d}_'+part
    return [it for it in p.objects if it.row['fade_group'].startswith(prefix)]


def dou_plan(s,p):
    s.panel('01',(25,108,1475,1348),'离恨天兜率宫    /    四院揭顶总平    ·    E_DOU','1∶100',True)
    v=View(s,750,726,p.pt('E_DOU'))
    v.rect(p.rect('E_DOU'),TINT,INK,1.2,'boundary',' data-landmark="E_DOU"')
    for box in [(-60,-46,-28,28),(28,-46,60,28),(-18,-12,18,20),(-16,-44,16,-20)]:
        v.rect(dbox(p,box),FLESH)
    v.dimx([D(p,i,0)[0] for i in [-64,-28,-18,18,28,64]],D(p,0,-52)[1],None,7.1)
    v.dimx([D(p,i,0)[0] for i in [-64,64]],D(p,0,-55.3)[1],None,7.4)
    v.dimy([D(p,0,j)[1] for j in [-50,-20,20,50]],D(p,-66,0)[0],None,7.2)
    v.dimy([D(p,0,j)[1] for j in [-50,50]],D(p,68,0)[0],None,7.2)
    keys='DAO OUTER CATTLE HAY FIRE BOTTLE WATCHER CHILD QUIET LOTUS'.split()
    draw_runs(v,p,keys,'under')
    for u,t in [(-59,21),(-55,23),(-34,-12),(-35,21),(-51,-15),(-9,30),(8,30),
                (34,25),(50,25),(57,25),(-59,40),(-49,40),(-40,43),(42,41),(54,41)]:
        garden_tree(v,*D(p,u,t)[:2],1.96)
    layer(v,dou_items(p,1))
    draw_runs(v,p,keys,'above')
    v.rect(dbox(p,(-7.2,-4,7.2,12)),'none',RED,.63,'projection',' stroke-dasharray="6 2"')
    v.line([D(p,-2,50),D(p,2,50)],RED,1.6,'seam')
    for u,t,txt,fs,col in [
        (-44,-25,'青牛空栏',12.9,GREEN),(-52,-1,'牧草棚',9.5,INK),
        (-37,-1,'牧草偏院',9.6,GREEN),(-47,19,'过几层廊宇见空栏',9.5,PLUM),
        (1,-40,'八卦丹炉大堂',12.4,RED),(-9,-30,'添火',8.1,OCHRE),(11,-29,'加炭',8.1,OCHRE),
        (1,-25,'南开炉',8.2,RED),(2,-16,'阁后廊',7.6,INK),(2,16,'朱陵丹台',11.4,RED),
        (-11,5,'三层挑空',8.3,RED),(11,2,'讲道',9,INK),(3,25,'听讲中道',8.6,OCHRE),
        (39,-35,'器物丹药库',10.7,INK),(39,-23,'盛丹葫芦',7.8,RED),
        (39,-41,'玉瓶',7.8,RED),(48,-31,'丹架',7.8,RED),
        (43,-6,'二童值房',10.2,RED),(47,15,'司火更衣',9.6,INK),
        (24,-21,'运炭',8.6,BLUE),(25,19,'东廊',8.3,BLUE),(-24,24,'西廊',8.3,PLUM),
        (-33,36,'山门外廊',8.6,RED),(0,43,'山门',9.6,RED),(-35,47,'南缘  −1290',8,PALE),
        (30,44,'高崖地坪  +160.00',9.5,INK)]:
        v.mark(D(p,u,t),txt,fs,col,36,28)
    s.text(750,1253,'南门  (−1756, −1290, +160)     /     向北入宫',9.2,RED,'middle',True)
    s.scale(111,1293,50,4,5)
    for i,(col,label) in enumerate([(OCHRE,'听讲'),(PLUM,'寻牛'),(BLUE,'炭药'),(RED,'轮值'),(INK,'实墙')]):
        s.key(414+182*i,1294,col,label,9.3)
    s.text(1441,1323,'基面底心  (−1756, −1340, +160) m    ·    包络  128000 × 100000 × 28000    ·    独立层 L_TG_DouShuai',
           8.4,PALE,'end')
    s.end()


def furnace_plan(s,p):
    s.panel('02',(1490,108,2450,938),'丹房    /    炉前动作与排烟投影','1∶50',True)
    v=View(s,1982,553,D(p,0,-32),50)
    selected=dou_items(p,1,'FIRE_')
    ext=dbox(p,(-18,-46,18,-18))
    layer(v,[it for it in selected if it.shape=='floor'],scope=ext)
    center_pt=D(p,0,-32)
    # 开炉动作南向，退线在炉心南 8.50，工位从东西接入。
    v.poly([D(p,-3,-29),D(p,3,-29),D(p,3,-23.5),D(p,-3,-23.5)],ROSE,RED,.7,
           'projection',' stroke-dasharray="6 3"')
    v.poly(ellipse(center_pt,5.5,5.5,64),'none',RED,.58,'projection',' stroke-dasharray="6 3"')
    v.grid(*local_cols(p,[-16,-10,-4,4,10,16],[-44,-39,-35,-29,-25,-20]),3.2,7.2)
    layer(v,selected,floors=False,scope=ext)
    # 从中心剖至排烟帽独立承托，牌序从北顺时针。
    for i,(ch,_) in enumerate(TRIGRAM):
        a=i*pi/4+NORTH
        v.mark(D(p,4.66*cos(a),-32+4.66*sin(a)),ch,8.8,RED,7,8)
    v.trace([D(p,15.9,-32),D(p,9,-32)],BLUE,1.7)
    v.trace([D(p,0,-23.5),D(p,0,-20)],RED,1.45)
    v.dimx([D(p,u,0)[0] for u in (-16,16)],D(p,0,-49.4)[1],None,7.6)
    v.dimx([D(p,u,0)[0] for u in (-3.2,3.2)],D(p,0,-21.2)[1],None,7.2)
    v.section('C',D(p,-17.6,-32),D(p,17.6,-32))
    for u,t,txt,col in [(-10,-37,'夹钳架',INK),(11,-37,'炭箱',INK),(-12,-27,'漏刻',INK),
                        (-8.7,-32,'添火',OCHRE),(8.6,-29.4,'加炭',OCHRE),
                        (0,-32,'炉',RED),(7.7,-24.9,'南开退线',RED),(-9,-22,'讲堂在南',INK),
                        (10,-34.8,'东廊入炭',BLUE)]:
        v.mark(D(p,u,t),txt,8.7,col,22,22)
    s.note(1524,833,'炉座平面外包 6400    /    炉身 5600    /    南扇下翻 2400',[
        '开炉前清内圈 R5500，南面 6000 宽动作带退到 R8500。炉门最远点距南墙仍有 6470。',
        '方位依后天八卦布牌。巽位依炉内旧事，宫门朝向由本作用地决定。'],8.3,21)
    s.scale(2150,888,50,4,2.5)
    s.end()


def furnace_section(s,p):
    s.panel('03',(2465,108,3155,938),'C—C    丹堂横剖与炉体南面','1∶60  /  1∶25')
    e=Elev(s,2809,492,60)
    e.base(-16.3,16.3)
    for sg in (-1,1):
        e.column(16*sg,0,5)
        e.poly([(sg*17.6,6.2),(sg*16,6),(sg*13,8.1),(sg*12.8,7.6),
                (sg*15.8,5.25),(sg*17.6,5.6)],INK)
        e.poly([(sg*15,5.2),(sg*12,8.6),(sg*8,11),(sg*4,12.7),(sg*1.6,13.2),
                (sg*1.6,12.8),(sg*3.8,12.3),(sg*7.8,10.6),(sg*11.8,8.2),(sg*14.8,5)],'#50736b')
        a,b=sorted([sg*1.6,sg*1.3])
        e.bar(a,13.2,b,15.5,RED)
        a,b=sorted([sg*5.75,sg*7.45])
        e.bar(a,0,b,.54,STONE)
        e.label(8*sg,1.8,'添火' if sg<0 else '加炭',7.6,RED)
    e.poly([(-1.6,15.5),(-1,16.1),(0,16.3),(1,16.1),(1.6,15.5)],GOLD)
    e.bar(-3.2,0,3.2,.68,STONE)
    profile_kiln(e)
    e.path([(0,6.1),(0,15.2)],BLUE,.96,'4 3')
    s.arrow(e.q(0,13),e.q(0,14.9),BLUE,.8,5)
    e.dim([-16,-3.2,3.2,16],-1.85,7.4)
    e.datum(17.9,5,160)
    e.datum(2,13.2,160)
    e.datum(2,16.3,160)
    e.label(-6,6.3,'炉颈 +166.00',7.9,INK)
    e.label(4.8,8,'排烟穹顶',8.1,BLUE)
    s.line([(2480,549),(3140,549)],RULE,.6,'frame')
    s.text(2493,581,'正南开炉    /    1∶25',9.6,RED,'start',True)
    e=Elev(s,2656,868,25)
    e.bar(-3.2,0,3.2,.68,STONE)
    profile_kiln(e,True)
    e.dim([-3.2,3.2],-.84,7)
    s.note(2830,635,'司火工作面',[
        '炉座厚 680。炉身顶 +166。',
        '炉扇底 +160.86，宽高 2400。',
        '炭从东侧廊入，夹钳收西北。',
        '炉上挑空直通穹顶与风帽。',
        '工作位按游戏动作包络校核。'],8.8,24)
    s.end()


def profile_kiln(e,door=False):
    e.poly([(-2,.68),(-2.8,1.1),(-2.8,3.54),(-2.36,4.49),(-1.1,5.1),
            (-1.1,6),(1.1,6),(1.1,5.1),(2.36,4.49),(2.8,3.54),(2.8,1.1),(2,.68)],'#865741')
    for u,z in ((2.65,1.06),(2.76,3.43),(2.2,4.39),(1.3,5.38)):
        e.bar(-u,z,u,z+.15,GOLD)
    if door:
        e.bar(-1.2,.86,1.2,3.26,DARK)
        e.bar(-1.05,1.04,1.05,3.08,'#9c3729',GOLD)
        for i in range(6):
            x=-.8+i*.32
            e.path([(x,1.25),(x,2.94)],GOLD,.89)
        e.bar(-1.3,.81,1.3,.96,GOLD)


def mask_panels(s,p):
    s.panel('04',(1490,953,3155,1348),'I23 双向云门玄关    /    截面 4 × 5，角背实墙 1200','1∶100    /    视域 1∶1000',True)
    for j,key in enumerate(('CLOUD','HIGH')):
        legs=elbow(p,key)
        a,t,b=legs
        ext=expand(aabb(legs),3.6)
        # 以世界向量绘两端，转角方向不同，北向一致。
        v=View(s,1524+j*493,1069,ext,100)
        v.path(legs,4,FLESH)
        for o in p.objects:
            if o.tag==key and o.shape=='rockwall':
                show_item(v,o)
        for lower in [-2,0,2]:
            for upper in [-2,0,2]:
                v.line([add(a,normal(a,t,lower)),add(b,normal(t,b,upper))],GOLD,.36,'sight')
        v.trace(legs,RED,1.27)
        for q,other in [(a,t),(b,t)]:
            v.line([add(q,normal(q,other,-2)),add(q,normal(q,other,2))],BLUE,1.4,'seam')
        s.text(1523+j*493,1028,'主层   CLOUD   +45' if not j else '独立层   HIGH   +145',11.4,RED,'start',True)
        s.note(1770+j*493,1090,'双向直视均为 0',[
            '净宽 4000    长 2 × 16000',
            '内角最浅遮挡 5000',
            '两端各取 11 个横向点',
            '正 121 / 逆 121 全阻挡',
            '图示边、中九线',
            '顶接整岩，不靠雾遮蔽'],8.3,23)
    left=2528
    top=1042
    lo,hi=p.levels[DS]['bounds_m']
    v=View(s,left,top,lo,1000)
    v.rect(lo[:2]+hi[:2],INK,DARK,.7,'camera')
    v.rect(p.portal['camera_bounds_xy_m'],TINT,GOLD,.8,'camera')
    v.rect(p.rect('E_DOU'),FLESH,RED,.8,'building')
    v.trace(p.paths['HIGH'],RED,1)
    v.mark(p.pt('E_DOU'),'E_DOU',11,RED,12,12)
    s.note(2870,1059,'Gen Black 四边及底面',[
        'CameraBounds 内缩 26 m',
        '锚点视距 ≤ 18 m',
        '两层渲染、导航及拾取互斥',
        '跨面平移 (−706, −724, +100)',
        '反向取负，保向、等宽、等坡',
        '队伍未齐，留在封闭预载段',
        '禁双显，失败时短黑回退'],8.4,26)
    s.end()


def sheet4(p):
    s=Paper(p,4,3180,3920,'西磴云门与离恨天兜率宫','I22 折返 · I23 双向移交 · 独立高崖 · 朱陵丹台、八卦丹房与东西偏院',
            'GAR     /     L_TG_DouShuai     /     高崖道观')
    dou_plan(s,p)
    furnace_plan(s,p)
    furnace_section(s,p)
    mask_panels(s,p)
    dan_plan(s,p)
    dan_floor(s,p)
    dan_elev(s,p)
    flight_panels(s,p)
    side_yards(s,p)
    return s.finish()


def dan_plan(s,p):
    s.panel('05',(25,1364,1060,2404),'朱陵丹台    /    首层揭顶与上层投影','1∶50',True)
    v=View(s,564,1899,D(p,0,4),50)
    items=dou_items(p,1,'DAN')
    layer(v,[o for o in items if o.shape=='floor'])
    v.grid(*local_cols(p,DAN_X,DAN_Y),4.3,7.5)
    v.dimx([D(p,u,0)[0] for u in (-18,18)],D(p,0,-18.5)[1],None,7.9)
    v.dimx([D(p,u,0)[0] for u in (-7.2,7.2)],D(p,0,22.2)[1],None,7.4)
    v.dimy([D(p,0,u)[1] for u in (-12,20)],D(p,22,0)[0],None,7.4)
    v.rect(dbox(p,(-7.2,-4,7.2,12)),'none',RED,.82,'projection',' stroke-dasharray="8 3"')
    layer(v,items,floors=False)
    for key in ('DAO','LOTUS'):
        draw_runs(v,p,[key],'above',dbox(p,(-19,-13,19,21)))
    v.section('A',D(p,-19.6,4),D(p,19.6,4))
    v.section('B',D(p,0,-13.2),D(p,0,21.3),True)
    for u,t,tx,sz,c in [
            (0,-9.1,'阁后廊   北抵丹房',9.3,PALE),(-11,6,'折返上二层',9.2,PLUM),
            (-4.2,0,'太清道坛',8.9,RED),(0,0,'莲台',7.7,RED),
            (5.4,5,'上空',8.4,RED),(12.25,1,'东回廊',10,INK),
            (-13,11,'西回廊',10,INK),(5.4,17,'听讲席',8.9,RED),
            (-6.5,17,'门内散席',8.7,INK),(0,21,'山门来',7.6,RED)]:
        v.mark(D(p,u,t),tx,sz,c,40,28)
    s.note(54,2301,'A—A 东西剖    /    B—B 南北剖    /    见 07',[
        '主门原洞 5200，双扇开尽净 4960。太清道坛 10000 × 6000，高 600。',
        '中庭真空洞 14400 × 16000。听讲席退到坛南，不占东西通廊。'],8.3,22)
    s.scale(768,2348,50,4,2.5)
    s.end()


def dan_floor(s,p):
    s.panel('06',(1076,1364,2095,2404),'上层回廊与正南立面    /    分层切顶','1∶100  /  1∶50')
    for i in range(2):
        at=1341+i*490
        v=View(s,at,1643,D(p,0,4),100)
        s.text(at,1438,f'{i+2} 层     /     {165.4+i*5.4:+.2f} m',10,RED,'middle',True)
        v.rect(dbox(p,(-18,-12,18,20)),BONE)
        v.rect(dbox(p,(-7.2,-4,7.2,12)),PAPER,RED,.67,'building')
        layer(v,dou_items(p,i+2,'DAN'),roofs=False)
        # 起梯与落梯在相邻层投影相同，最顶层只画下行口。
        if i==1:
            for o in dou_items(p,2,'DAN'):
                if o.shape=='stair':
                    show_item(v,o)
        v.dimx([D(p,u,0)[0] for u in (-18,-7.2,7.2,18)],D(p,0,22.3)[1],None,6.7)
        v.dimy([D(p,0,t)[1] for t in (-12,-4,12,20)],D(p,-20,0)[0],None,6.4)
        v.mark(D(p,0,3),'挑空  ·  无板',9.4,RED,25,20)
        v.mark(D(p,-13,10),'梯口',7.2,INK,17,18)
        v.mark(D(p,0,15.6),'净高 5000',7.3,INK)
    s.line([(1098,1868),(2076,1868)],RULE,.6,'frame')
    e=Elev(s,1585,2351,50)
    dan_body(e,True,False)
    e.dim(DAN_X,-1.85,7)
    e.datum(22.1,15.8,160,-1)
    s.text(1100,1905,'南立面  /  三重檐',10,RED,'start',True)
    s.end()


def dan_body(e,front,cut):
    grid=DAN_X if front else [u-4 for u in DAN_Y]
    span=36 if front else 32
    r=span/2
    e.base(-r-.3,r+.3)
    if not cut:
        e.windows(grid,open_middle=front)
    for i in range(3):
        z=i*5.4
        if i:
            if cut:
                rim=7.2 if front else 8
                for a,b in [(-r,-rim),(rim,r)]:
                    e.bar(a,z-.4,b,z,STONE)
                    x=(b if b<0 else a)
                    e.bar(x-.09,z,x+.09,z+1.18,GOLD)
            else:
                e.bar(-r,z-.4,r,z,STONE)
                e.bar(-r,z+1.03,r,z+1.15,GOLD)
                for a in range(-int(r),int(r)+1):
                    e.bar(a-.04,z,a+.04,z+1.03,RED,INK,.2)
        for u in ([grid[0],grid[-1]] if cut else grid):
            e.column(u,z,z+5)
        if i<2:
            if cut:
                for sg in (-1,1):
                    e.poly([(sg*(r-.2),z+5.35),(sg*(r+1.15),z+5.54),(sg*(r+3.8),z+6.3),
                            (sg*(r+3.7),z+5.72),(sg*r,z+5)],INK)
            else:
                e.roof(span+7.6,z+5,z+6.92)
        else:
            e.lintels(span,15.8)
            e.roof(span+7.6,15.8,24.6,hip=.47 if front else .27,cut=cut)
    if cut:
        for sg in (-1,1):
            e.column(sg*(7.6 if front else 8.5),0,15.8,.72)
        u=0 if front else -4
        e.bar(u-(5 if front else 3),0,u+(5 if front else 3),.6,STONE)
        for i in range(3):
            a=2.4-i*.45
            e.poly([(u-a,.6+.4*i),(u+a,.6+.4*i),(u+a-.35,1.15+.4*i),
                    (u-a+.35,1.15+.4*i)],GOLD)
        e.label(0,8,'三层贯通',9.4,RED)
        e.label(0,12,'无实体层板',7.8,PALE)


def dan_elev(s,p):
    s.panel('07',(2110,1364,3155,2404),'丹台纵横剖面与东侧立面','剖 1∶90    立 1∶80')
    for j,(x,y,front,cut) in enumerate([(2388,1786,True,True),(2914,1786,False,True),
                                         (2383,2258,False,False)]):
        e=Elev(s,x,y,90 if cut else 80)
        dan_body(e,front,cut)
        if j==0:
            e.datum(-21.5,24.6,160)
        else:
            e.datum(-19.5,24.6,160)
        if cut:
            for z in [0,5.4,10.8,15.8]:
                if z<15:
                    e.datum(9.7 if front else 9.5,z,160,1,'',5.6)
                else:
                    e.label(0,z-1.45,'梁下 +175.80',6.4,INK)
        e.dim([-18,18] if front else [-16,16],-2.45,7.3)
    for x,y,t in [(2388,1435,'A—A   横贯东西回廊'),(2914,1435,'B—B   向北过莲台'),(2383,1907,'东立面   /   回廊层层出檐')]:
        s.text(x,y,t,9.8,RED,'middle',True)
    s.line([(2130,1859),(3128,1859)],RULE,.7,'frame')
    s.note(2654,1917,'木构层高 5400   /   廊板 400',[
        '前后两层各升 5400。每层 2 跑，单跑 18 级。',
        '踢 150，踏 320，单跑平距 5760，净宽 2800。',
        '平台进深 3000。梯井开口 6400 × 8760。',
        '上行超过 65% 才切层，下行低于 35% 切回。'],8.5,20)
    s.table(2652,2050,[69,114,128,157],[
        ['层','完成面','梁下标高','FadeGroup 后缀'],
        ['03','+170.80','+175.80','03_DAN_ROOF'],
        ['02','+165.40','+170.40','02_DAN_FLOOR'],
        ['01','+160.00','+165.00','01_DAN_WALL']],26,8.6)
    s.note(2654,2197,'切顶与拾取',[
        '隐藏楼层退出光标拾取，保留碰撞和弹道。',
        '檐瓦并入同层屋顶，淡出仅留投影。',
        '炉房另组。门闭保留 VisionBlocker。'],8.6,20)
    s.text(2142,2361,'最高正脊 +184.600  <  限界 +188.000      ·      顶部余量 3400      ·      不增加第四层楼板',9,INK,'start',True)
    s.end()


def flight_view(s,p,key,v):
    path=p.paths[key]
    v.path(path,4,STONE,PALE)
    for item in p.objects:
        if item.row['fade_group'].startswith('FG_TG_E_'+('CLOUD' if key=='CLOUD' else 'DOU')+'_00_'+key):
            if item.shape in ('rockwall','stair'):
                show_item(v,item)
    v.trace(path,RED,1.18)
    pt=path[-1] if key=='CLOUD' else path[0]
    v.line([(pt[0]-2,pt[1]),(pt[0]+2,pt[1])],BLUE,2.3,'seam')
    return path


def step_profile(s,p,key,x,y,fs=7):
    path=p.paths[key]
    low=path[0][2]
    at=0
    def q(u,z):
        return x+u*10,y-(z-low)*10
    for j,(a,b) in enumerate(PAIRS(path)):
        run=dist(a,b)
        count=round((b[2]-a[2])/.15)
        edge=[q(at,a[2])]
        if count:
            for i in range(count):
                edge.extend([q(at+i*.4,a[2]+(i+1)*.15),
                             q(at+(i+1)*.4,a[2]+(i+1)*.15)])
        else:
            edge.append(q(at+run,b[2]))
        s.poly(edge+[q(at+run,b[2]-.68),q(at,a[2]-.68)],STONE,INK,.48,'section')
        if count:
            s.label(*q(at+run/2,(a[2]+b[2])/2+3.5),f'{count} 级   /   ↑ {num(b[2]-a[2])} m',
                    fs+1,RED,35,14)
        if key=='CLOUD' and j>=4 or key=='HIGH' and j<2:
            s.polyrect((*q(at,a[2]+6),*q(at+run,a[2]+5)),INK)
        s.line([q(at,low-4),q(at,a[2]-.7)],RULE,.36,'dimension','3 2')
        s.line([q(at,low-3),q(at+run,low-3)],PALE,.4,'dimension')
        s.text(*q(at+run/2,low-2),str(mm(run)),fs,INK,'middle')
        if a[2]!=b[2] or j==0 or j==len(path)-2:
            s.label(*q(at,a[2]+1.8),f'{a[2]:+.2f}',fs,RED,24,12)
        at+=run
    s.line([q(at,low-4),q(at,path[-1][2]-.7)],RULE,.36,'dimension')
    s.label(*q(at,path[-1][2]+1.8),f'{path[-1][2]:+.2f}',fs,RED,16,12)


def flight_panels(s,p):
    s.panel('08',(25,2420,830,3337),'主层   I22 折返至 I23','1∶100',True)
    v=View(s,133,2588,(-1034,-532),100)
    path=flight_view(s,p,'CLOUD',v)
    v.dimx([-1034,-1018,-1002,-970],-537,None,7.3)
    v.dimy([-532,-500,-492,-480],-1039,None,7.1)
    for a,b,t in [(-978,-504,'I22  +18.00'),(-995,-515,'80 级'),(-1024,-513,'100 级'),
                  (-1010,-527,'+30.00'),(-1010,-490,'+45.00'),(-1028,-499,'I23'),
                  (-990,-487,'石磴净 4000')]:
        v.mark((a,b),t,8.9,RED if '级' in t else INK,30,22)
    s.note(312,3163,'L_TG_YaoChi    /    岩内折返点',[
        '西入 32 m，北上 80 级。平折向西 16 m，南上 100 级。',
        '再南行 12 m 入玄关，西 16 m，北 16 m 至移交面。',
        '从 I08 继续向南到 I49，下接西渡。I22 仅作步行上岔。'],9.3,23)
    s.scale(74,3192,40,4,4)
    s.text(58,3303,'主层面心 (−1034, −496, +45)    /    右方详展开剖面',9.6,BLUE,'start',True)
    s.end()
    s.panel('09',(845,2420,1288,3337),'离恨天   HIGH','1∶100',True)
    v=View(s,959,2536,(-1756,-1290),100)
    path=flight_view(s,p,'HIGH',v)
    v.dimy([-1290,-1276,-1236,-1220],-1762,None,6.8)
    v.dimx([-1756,-1740],-1215,None,7.1)
    v.line([(-1761,-1290),(-1758,-1290)],INK,2.25,'building')
    v.line([(-1754,-1290),(-1746,-1290)],INK,2.25,'building')
    for a,b,t in [(-1744,-1287,'南门  +160'),(-1745,-1276,'平地 14 m'),(-1746,-1262,'100 级'),
                  (-1744,-1247,'高差 15 m'),(-1734,-1222,'I23'),(-1749,-1228,'+145')]:
        v.mark((a,b),t,8.6,INK,38,32)
    s.text(1067,3312,'对端 (−1740, −1220, +145)',9.2,BLUE,'middle',True)
    s.end()
    s.panel('10',(1303,2420,3155,3337),'沿行进方向折展    /    三跑 280 级，标高断开移交','1∶100')
    s.text(1341,2503,'CLOUD    主层    /    164 m    ·    两跑共升 27 m',11.3,RED,'start',True)
    step_profile(s,p,'CLOUD',1371,2891,8)
    s.text(2912,2486,'洞顶实接  +51.00',8.9,INK,'middle',True)
    s.line([(1327,2970),(3131,2970)],RULE,.7,'frame')
    s.text(1341,3010,'HIGH    独立层    /    86 m    ·    一跑升 15 m',11.3,RED,'start',True)
    step_profile(s,p,'HIGH',1371,3257,8)
    s.note(2313,3022,'同向北行移交   /   Z 只加一次 100 m',[
        '两侧各 16 + 16 m 平廊，满高实墙封角。',
        '净高 5000，顶厚 1000，严禁剖墙透视。',
        '三跑踏深 400，踢高 150。转折不藏一级。',
        '跨面不设空中桥或可共见的高层屋顶。'],9.4,26)
    # 实体洞门横剖，净宽以两内面量取。
    e=Elev(s,2953,3224,50)
    e.bar(-3.2,-.4,3.2,0,STONE)
    e.bar(-3.2,0,-2,5,INK)
    e.bar(2,0,3.2,5,INK)
    e.bar(-3.2,5,3.2,6,INK)
    e.dim([-3.2,-2,2,3.2],-1.5,6)
    e.v.dimy([-5,0],-3.9,None,6)
    e.label(0,2.5,'净洞',8.9,RED)
    s.text(2953,3046,'玄关横剖   1∶50',9.7,RED,'middle',True)
    s.scale(2318,3263,50,5,5)
    s.end()


def side_yards(s,p):
    s.panel('11',(25,3352,3155,3830),'偏院与山门   /   构架剖面、东库架位、空栏与牧草棚','1∶80    /    1∶50')
    sections=[('山门南立面',20,10.8,[-10,-4,4,10],1.85,False),
              ('器物丹药库',25,8.5,[-12.5,-6,-2,2,6,12.5],1.15,True),
              ('二童值房',25,8.5,[-12.5,-6,-2,2,6,12.5],1.15,False),
              ('青牛空栏',24,9,[-12,-5,5,12],1.5,True),
              ('牧草棚',11,8.5,[-5.5,-2,2,5.5],1.15,True)]
    for i,(title,width,top,grid,over,cut) in enumerate(sections):
        x=278+i*476
        e=Elev(s,x,3697,80)
        s.text(x,3445,title,12,RED,'middle',True)
        e.base(-width/2-.25,width/2+.25)
        if not cut:
            e.windows(grid,open_middle=True)
        for q in ([grid[0],grid[-1]] if cut else grid):
            e.column(q,0,5)
        e.lintels(width)
        e.roof(width+2*over,5,top,cut=cut)
        e.datum(width/2+over+.4,5,160)
        e.datum(width/2+over+.4,top,160)
        e.dim([-width/2,width/2],-2.55,7.2)
        if i==1:
            e.bar(6.5,0,8.5,3.4,WOOD)
            for h in (.8,1.6,2.4):
                e.path([(6.5,h),(8.5,h)],OCHRE,.75)
        if i==3:
            e.bar(-9.4,0,-6.6,.9,STONE)
            e.bar(7.65,0,8.35,1.65,WOOD)
        if i==4:
            e.bar(-3.8,0,-1.2,2.6,WOOD)
        s.text(x,3781,['南洞 5600   /   净 5360','器物同库，东墙一架','金、银值案分设','饮槽西置，牛位留空','西厢藏草，南门直取'][i],
               8.6,INK,'middle',True)
    s.line([(2427,3420),(2427,3800)],RULE,.7,'frame')
    s.text(2758,3445,'玉瓶与葫芦架   /   器具陈设位  1∶50',11,RED,'middle',True)
    for i,at in enumerate([2593,2913]):
        e=Elev(s,at,3661,50)
        h=1.6 if not i else 1.5
        r=3 if not i else 2.5
        e.bar(-r,h-.14,r,h,WOOD)
        for x in (-r+.2,r-.2):
            e.bar(x-.07,0,x+.07,h-.14,RED)
        for j in range(4):
            x=-1.5+j
            if i:
                for t,radius in [(.34,.31),(.78,.23)]:
                    s.poly(ellipse(e.q(x,t+h),radius*20,radius*20,16),WOOD,OCHRE,.56,'fixture')
            else:
                e.poly([(x+a,h+b) for a,b in [(-.2,0),(-.24,.45),(-.1,.7),(-.12,.88),
                       (.12,.88),(.1,.7),(.24,.45),(.2,0)]],'#9acac1',SEA)
        e.dim([-r,r],-1.4,6.6)
        s.text(at,3743,'架顶 +161.50' if i else '架顶 +161.60',8.8,INK,'middle',True)
    s.text(2775,3786,'陈设不指认原典法宝现持    /    单库分架',8.1,PALE,'middle')
    s.end()


def check_doors(p):
    # 铰轴至扇尖扫过的整扇形与障碍外包矩形取交。按方向归一到第一象限再求最近点。
    leaves=[o for o in p.objects if o.shape=='leaf']
    obstacles=[o for o in p.objects if o.shape in
               ('desk','seat','stove','box','vat','rail','pillar','wall','rack','round','altar','stair','screen')]
    closest=(inf,)
    for o in leaves:
        sign=-1 if o.row['name'].endswith(('甲','西','1扇')) else 1
        t=1 if o.tag in 'NW' else -1
        if o.tag in ('N','S'):
            pivot=(o.x+sign*o.w/2,o.y)
            axes=(-sign,t)
        else:
            pivot=(o.x,o.y+sign*o.w/2)
            axes=(t,-sign)
        for it in obstacles:
            if (dist(pivot,(it.x,it.y))>o.w+max(it.w,it.d)+1 or
                    o.z>=it.z+it.h-EPS or it.z>=o.z+o.h-EPS):
                continue
            box=it.box
            spans=[sorted((a-b)*d for a in box[j::2]) for j,(b,d) in enumerate(zip(pivot,axes))]
            if min(s[1] for s in spans)<EPS:
                continue  # 墙与自身铰轴共边
            clearance=hypot(*(max(0,s[0]) for s in spans))-hypot(o.w,o.d/2)
            closest=min(closest,(clearance,o.row['id'],it.row['name']))
    require(closest[0]>.1,'HINGE_SWEEP',closest)
    p.summary.update(leaf_count=len(leaves),door_margin=closest[0],door_hit=closest[1])


def check_storage(p):
    """逐一核实落物、层组和偏院。装饰不得在物件所在竖向范围内嵌进实墙。"""
    walls=[o for o in p.objects if o.shape=='wall']
    props=[o for o in p.objects if o.shape in ('desk','seat','stove','box','vat','rack',
                                                'round','altar','stair','screen','kiln')]
    for o in props:
        for wall_it in walls:
            if (o.z<wall_it.z+wall_it.h-.001 and wall_it.z<o.z+o.h-.001
                    and dist((o.x,o.y),(wall_it.x,wall_it.y))<max(o.w,o.d)+max(wall_it.w,wall_it.d)):
                require(not overlap(expand(o.box,-.001),wall_it.box),'PROP_WALL',
                        (o.row['name'],wall_it.row['name']))
    for prop,base in [('碧玉盆','碧玉盆承案'),('讲道莲台','太清道坛'),
                      ('太清八卦炉身','八卦石炉座'),('烟颈风帽','八角排烟穹顶')]+[
            (f'{name} {i}',shelf) for name,shelf in [('净水玉瓶','玉瓶架'),('盛丹葫芦','葫芦托架')]
            for i in range(1,5)]:
        a,b=[next(o for o in p.objects if o.row['name']==name) for name in (prop,base)]
        require(all(inside(q,b.box) for q in a.poly()) and mm(b.z+b.h)==mm(a.z),
                'SUPPORT',(prop,base))
    for i in (2,3):
        boards=[o for o in dou_items(p,i,'DAN_FLOOR') if o.shape=='floor']
        clear_box=dbox(p,(-7.2,-4,7.2,12))
        void=dbox(p,(-17.2,-8,-10.8,.76))
        require(len(boards)==7 and all(not overlap(expand(o.box,-.001),clear_box) and
                not overlap(expand(o.box,-.001),void) for o in boards) and
                isclose(sum(o.w*o.d for o in boards),36*32-14.4*16-6.4*8.76),
                'FLOOR_HOLE',i)
    require(len({o.row['fade_group'] for o in base_items(p,'SEVEN')
                 if o.row['name'].startswith('近侍居室') and o.shape=='floor'})==7,'SEVEN','每室独立')


def lake_details(s,p):
    s.panel('07',(25,2033,726,2444),'弇山支峰    /    岩坪与刻石','1∶100',True)
    v=View(s,234,2290,p.pt('E_RIDGE'),100)
    v.rect(p.rect('E_RIDGE'),TINT,GREEN,.82,'boundary')
    layer(v,[o for o in base_items(p,'RIDGE') if o.shape not in ('deck','terrain')])
    v.dimx([-951,-921],-313,None,7.4)
    v.dimy([-310,-290],-953,None,7.2)
    v.path([(-936,-316),(-936,-300)],3,FLESH,GOLD)
    v.trace([(-936,-316),(-936,-300)],GREEN,1.3)
    v.mark((-942,-298),'古槐',8.7,GREEN,8,8)
    v.mark((-930,-295),'刻石',7.7,INK,18,12)
    s.note(404,2121,'西磴支路止于石坪',[
        '坪 22000 × 14000，完成面 +27。',
        '槐高 13600，树干让开登山中线。',
        '刻石 3240 × 1620 × 2800。',
        '世界偏航 18°，临水面留观景位。',
        '石坪外不增渡口，不接天河源。'],8.3,22)
    s.scale(418,2321,40,5,4)
    s.text(403,2394,'支路坡折见 03   /   西望劲草山',8.5,GREEN,'start',True)
    s.end()

    s.panel('08',(741,2033,1488,2444),'西肩至北渡口   /   踏步与浮铰双位','1∶50')
    s.text(788,2109,'西肩 +8.60      50 级石阶    →    北岸 +0.60      16 m 浮板',9,RED,'start',True)
    at=793
    end=at+20*dist(*p.paths['WEST'][-2:])
    y=2318
    steps=[(at,y-160)]
    for i in range(50):
        x=at+(end-at)*(i+1)/50
        steps.extend([(x,y-160+i*3.2),(x,y-160+(i+1)*3.2)])
    s.poly(steps+[(end,y+17),(at,y-143)],STONE,INK,.67,'section')
    s.line([(end,y),(end+320,y+9.6)],INK,2,'section')
    s.line([(end,y),(end+320,y-.8)],RED,1.25,'section','6 2')
    s.poly(ellipse((end,y),3.5,3.5,14),PAPER,RED,.72,'section')
    s.line([(end+230,y+21.6),(end+340,y+21.6)],BLUE,.72,'water')
    tick_height(s,at,y-160,8.6,'',1)
    tick_height(s,end,y,.6,'岸铰 ',1)
    tick_height(s,end+320,y-.8,.64,'汛 ',-1,RED)
    s.note(1179,2175,'浮端上行 520 mm',[
        '常水跳板外端 +0.120。',
        '铰座不动，伸缩端随船。',
        '过船先清航带再离岸。'],8.3,21)
    s.text(788,2381,'石阶水平投影 15811    /    踢 160    踏 316.23    ·    浮板出挑按水平投影 16000 放样',8.1,INK,'start',True)
    s.text(788,2416,'汛常两态最大坡 3.00%    <    8.00%    ·    南岸浮板同构、反向安装',8.1,BLUE)
    s.end()

    s.panel('09',(1503,2033,2205,2444),'三洲与寝阁洲    /    分岸放样','1∶250',True)
    v=View(s,1541,2139,(-819,-319),250)
    v.poly(clip_poly(p.pool,(-819,-319,-669,-243)),WATER,BLUE,.53,'bank')
    for poly in ISLANDS:
        v.poly(poly,TINT,GREEN,.86,'bank')
    for it in base_items(p,'SLEEP','PAV'):
        if it.shape=='floor':
            v.rect(it.box,FLESH,INK,.65)
    v.path(p.runs['CROOK'][1],3.6,WOOD,OCHRE)
    v.path(p.runs['PAVIL'][1],3,WOOD,OCHRE)
    v.rect(p.rect('E_TERRACE'),FLESH,INK,.65)
    for a,b,txt in [(-762,-312,'东洲'),(-780,-301,'中洲'),(-801,-289,'西洲'),
                    (-731,-320,'瑶台'),(-700,-267,'寝阁洲'),(-722,-250,'亭'),(-682,-279,'内门')]:
        v.mark((a,b),txt,7.6,INK,16,14)
    v.mark((-769,-264),'洲与洲之间保持开水面',9,BLUE,30,18)
    s.scale(1561,2395,40,4,10)
    s.end()


def peach_grade(s,p):
    pts=p.runs['SLOPE'][1]
    s.text(2535,2682,'溪东园路    /    南门起算，北端止于后园',10.1,RED,'middle',True)
    labels=['南门 +10','花亭','','','','中园 +16','','','','','','','后园 +24']
    require(len(pts)==len(labels),'GARDEN_PROFILE',pts)
    profile(s,2350,2882,pts,2,10,9,25,labels,(OCHRE,GREEN),fs=7.6)
    s.text(2540,2915,f'平距 {length(pts):.2f} m     ·     横 1∶500    竖 1∶100',8.1,INK,'middle')



# ---- 手册及逐件索引。同一批几何与记录反向验图、验清册和链接。----
SVG_NS='{http://www.w3.org/2000/svg}'
TITLES=['瑶池全湖、弇山与西渡','瑶池别宫、宝阁与北廊','蟠桃园、三潭与力士院','西磴云门与离恨天兜率宫']


def table(head,rows):
    def join(row):
        row=list(row)
        require(len(row)==len(head),'COLUMNS_MD',row)
        return '|'+'|'.join(str(c).replace('|','&#124;').replace('\n',' ') for c in row)+'|'
    return '\n'.join([join(head),join(['---']*len(head)),*(join(row) for row in rows)])


def ts(p,ids):
    return ' → '.join(f'{p.nodes[key]["name"]} {p.pt(key)[2]:+.2f}' for key in ids)


def digest(data):
    return hashlib.sha256(data.encode('utf8')).hexdigest()


def sheet_stats(p,k,svg):
    root=ET.fromstring(svg)
    title=root.findtext(SVG_NS+'title')
    require(title.startswith(k+'　'+TITLES[SHEETS.index(k)]),'TITLE',title)
    metadata=json.loads(root.findtext(SVG_NS+'metadata'))
    require(metadata['sheet']==k and metadata['contract']==p.hash,'SOURCE',k)
    if k==SHEETS[0]:
        require(metadata['faces_world_mm']==json.loads(json.dumps(p.sections)) and
                metadata['as_built']==json.loads(json.dumps(p.work['as_built'])) and
                metadata['shore_world_mm']==[[mm(v) for v in q] for q in p.pool],'METADATA',k)
    if k==SHEETS[3]:
        require(metadata['portal']==p.portal and metadata['elbows_world_mm']=={
            key:[list(map(mm,q)) for q in elbow(p,key)] for key in ('CLOUD','HIGH')},'MASK',k)
    items={o.row['id'] for o in p.objects}
    refs=Counter()
    edges=0
    texts=0
    for el in root.iter():
        tag=el.tag.split('}')[-1]
        ref=el.get('data-object')
        if ref:
            require(ref in items,'ORPHAN',ref)
            refs[ref]+=1
        if tag=='text':
            texts+=1
        if 'data-check' in el.attrib:
            require(tag in ('rect','polyline','polygon'),'TAG',tag)
            edges+=4 if tag=='rect' else len(el.get('points').split())-(tag=='polyline')
    if k==SHEETS[2]:
        require(all(refs[it.row['id']]==1 for it in p.trees),'TREE_MAP','图号与逐株索引')
    w,h=(ceil(float(root.get(a)[:-2])*96/25.4) for a in ('width','height'))
    return dict(texts=texts,segments=edges,width=w,height=h,refs=len(refs))


def object_details(p):
    items=defaultdict(list)
    for it in p.objects:
        if it.shape!='peach':
            items[it.row['building']].append(it.row)
    yield '## 附录 C　逐件放样清册'
    yield (f'共 {len(p.objects):,} 件，含构件、器物与控制体 {len(p.objects)-len(p.trees):,} 件，'
           f'桃树 {len(p.trees):,} 株。下表与 [JSON](../技术参考/天宫施工物件清册_TG-E.json) 同号。'
           '共用字段只写在各组标题下。所有行的 zone 为 TG-E，arch_style 为 GAR。'
           '图栏为 TG-E- 后三位。每组的淡隐后缀接在所列前缀之后。尺寸按局部 X、Y、Z 排列，'
           '世界坐标以 cm 计，局部坐标以 m 计，Yaw 从 +X 转向 +Y 为正，单位为度。')
    head=['物件 ID','图','名称','外包 mm','世界 cm','局部 m','Yaw','淡隐后缀','相机','材质','施工注']
    for b,group in p.land.items():
        prefix=group['fade_group']+'_'
        records=items[b]
        yield (f'<details><summary>{b}　{group["name"]}　·　{len(records)} 件'
               f'　·　{group["sublevel"]}　·　前缀 {prefix}</summary>')
        yield table(head,([o['id'],o['sheet'][-3:],o['name'],csv(o['size_mm'],'×'),
                           csv(o['world_cm'],','),csv(o['local_m'],','),num(o['yaw_deg'],6),
                           o['fade_group'][len(prefix):],o['camera_rule'],o['material_group'],o['note']]
                          for o in records))
        yield '</details>'
    for i,(name,age,fruit,*_) in enumerate(p.groves):
        batch=[it.row for it in p.trees[i*1200:(i+1)*1200]]
        o=batch[0]
        require(all(all(t[k]==o[k] for k in ['building','sublevel','sheet','fade_group','camera_rule',
                    'material_group','note']) and t['name']==f'{name}·{fruit} {j:04}'
                    for j,t in enumerate(batch,1)),'TREE_INDEX',name)
        yield f'<details><summary>E_PEAR　{name} · {fruit}　{age}　·　{len(batch)} 株</summary>'
        yield (f'{o["sheet"]}　{YA}　{o["fade_group"]}　{o["camera_rule"]}　{o["material_group"]}。'
               f'{o["note"]}。名称由“{name}·{fruit}”、空格与下表四位序号组成。')
        yield table(['物件 ID','序号','外包 mm','世界 cm','局部 m','Yaw'],
                    ([t['id'],t['name'][-4:],csv(t['size_mm'],'×'),csv(t['world_cm'],','),
                      csv(t['local_m'],','),num(t['yaw_deg'],6)] for t in batch))
        yield '</details>'


def handbook(p,svgs,objects,verified):
    parts=[]
    out=parts.append
    q=p.summary
    counts=Counter(o.row['sublevel'] for o in p.objects)
    stats={k:sheet_stats(p,k,svg) for k,svg in svgs.items()}
    def image(i):
        key=SHEETS[i-1]
        target=f'TG-E/{key}.svg'
        out(f'![{key}　{TITLES[i-1]}]({target})\n\n[打开 {key} 原比例图纸]({target})')
    out('# TG-E　瑶池别宫、蟠桃园、西磴与离恨天兜率宫')
    out('**阶段 2　建筑施工说明与物件清册**　·　K8 天宫地理构造　·　GAR')
    out(('**单人自审，修后通过。无需制作人决断。**' if verified else
         '**几何复核完成，Edge 验收暂缓。**')+
        f'　主箱庭 {counts[YA]:,} 件，独立子关卡 {counts[DS]:,} 件。'
        '本册验收到建筑图、放样数据、分层和路线。碰撞、相机切换、水面表现与队伍跟随仍须进 UE5 实玩。')
    out('[总控规范](天宫世界UE5施工规范与放样表.md)　·　'
        '[只读坐标源](../技术参考/天宫UE5放样坐标.json)　·　'
        '[逐件 JSON](../技术参考/天宫施工物件清册_TG-E.json)　·　'
        '[复算脚本](../技术参考/天宫施工图_TG-E.py)　·　'
        '[总控校验](../技术参考/天宫总控校验.py)　·　'
        '[室内相机方案](../技术参考/俯视角CRPG室内与建筑相机技术方案.md)')
    out('总图向北，+X 东、+Y 南、+Z 上。总平坐标和标高用世界米，尺寸线按毫米。'
        '坐标原点分别为瑶池 (−700, −320, +9) 与兜率 (−1756, −1340, +160)。'
        '按原尺寸打印，缩放阅读时量图内比例尺。纵剖横、竖比单列。总图定位，详图定净宽、净高和扫掠。'
        '26 处地标均不设星点。瑶池、蟠桃园与离恨天由地形、水系和故事关系定位。')
    out(table(['图号','索引','图上重点','清册件数'],(
        [k,TITLES[i],['全湖岸线、十五处接面、弇山、西渡、越堰与闭园路径',
                       '三阁、曲桥、北廊水工、两类居院与东门礼车',
                       '逐株桃林、三潭纵坡、守园建筑与力士院',
                       '双向云门、挑空高阁、丹炉与东西偏院'][i],
         sum(it.row['sheet']==k for it in p.objects)] for i,k in enumerate(SHEETS))))
    out('## 01　瑶池全湖、弇山与西渡')
    image(1)
    out('主层 X −1060 至 −500，Y −610 至 −160。自西磴走弇山支路，上 +27.000 槐下石坪。'
        '刻石在槐东，石面朝两湾。瑶台向水面伸出，东、中、西三洲向西南错开。'
        '寝阁与小亭同在另一个南湾洲上，王母走曲桥上岸。光碧堂在岸内。'
        '四块洲床按图 001 元数据的折点削边，落柱与地栿限在寝阁洲岸内，不能把洲床外包盒填成岸。')
    out('### 常水贴坎，汛水越坎')
    out(f'西北 W3 取饮马塘南涧，正北 W6 从园泉独涵来，东北 W5 为翠水。'
        f'三口扣掉半幅后的最小净距 {q["inlet"]:.3f} m。沿流向分别复核常水与汛水。'
        'W1 从 H01 过西渡、落潭和分水处至 H02，H04 只接文昌南引水界。')
    chains=[('W3',p.reach('W3','BROOK','H09','NW_IN')),
            ('W6',p.reach('W6','SPRING','PEACH_SRC','P_IN')),
            ('W5',p.reach('W5','GREEN','H10','NE_IN')),
            ('W1',p.reach('W1','RIVER','H01','H02')),('支口',['SPLIT','H04'])]
    out(table(['水线','常水沿程 m','汛水沿程 m'],(
        [key,ts(p,seq),' → '.join(f'{p.nodes[n]["flood_m"]:+.2f}' for n in seq)] for key,seq in chains)))
    out(f'原岩坎顶 +6.000，齐常水时堰上水头为 0，停泄。汛期池面 +6.600，过坎断面 +6.480，'
        f'落潭汛水 −0.120。按坎顶减潭水，控制高差 {q["drop"]:.2f} m，大于总控 4 m，'
        f'给定工况下无倒灌。桥面 +8.600、梁底 +7.600，坎口上方净空 {q["free"]:.2f} m，'
        '即便保守用池面也有 1.00 m。12 m 跨内居中留 8 m 水口。'
        '这些高程约束验证流向及是否越堰，未假设暴雨流量。')
    out(table(['状态','池面 m','坎顶 m','坎口 m','潭水 m','堰上水头 m','坎顶高于潭水 m'],(
        [title,*(f'{x:+.3f}' for x in (level,crest,lip,plunge)),f'{level-crest:.3f}',f'{crest-plunge:.3f}']
        for title,field in [('常态停泄','normal'),('汛期越堰','flood')]
        for crest in [p.water['W3']['weir']['crest_m']]
        for level,lip,plunge in [[p.pt(k)[2] if field=='normal' else p.nodes[k]['flood_m']
                                 for k in ('YAO','SILL','PLUNGE')]])))
    crossings=['PEACH_W','CUL6','OLD_BR','SERVANT','FRUIT_BR','GREEN_BR']
    out(table(['桥涵','断面','顶面 m','构造厚 m','断面汛水 m','梁底余高 m'],(
        [key,p.nodes[key]['name'],*map(num,p.work[key][:2]),num(p.nodes[key]['flood_m']),
         num(p.work[key][2])] for key in crossings)))
    out('以上各值取路线控制点。沿整幅斜交水口另查甲乙两片，甲逆行、乙顺行。'
        '将水口带裁至各桥板，弯点补闭，路顶与汛位分段插值，最小差在交叠多边形顶点取得。'
        '实厚从梁顶垂直扣除。端台长 600 mm，另留不小于 400 mm 的轴向退距。')
    out(table(['断面','段','板长 mm','涉水至 m','最小余高 mm','要求 mm','不利点 XY m','座前余程 mm'],(
        [key,'甲乙'[j],mm(g['span']),f'{g["far"]:.3f}',f'{g["worst"][1]*1000:.1f}',
         mm(p.d['hydraulic_crossings'][run+'/'+key][1]),csv(g['worst'][2]),f'{g["back"]*1000:.1f}']
         for key,(run,*_) in CROSSINGS.items() for j,g in enumerate(p.work['spans'][key]))))
    out(f'最不利为车道石涵乙段，全幅余高 {q["wet_min"]*1000:.1f} mm。'
        '环池旧桥与车道石涵初版仅查中线，台座会压住斜交水带。沿原方向加长桥板后复核，保留中心与既定坡度。')
    out('### 闭宫、闭园仍可去西渡')
    out(f'由文昌 WEN_FORK 经 I03，至 (−524, −300) 朝南分道，沿南堤越石桥，西肩下 50 级到北岸铰座。'
        f'计至浮端水平行程 {q["public"]:.3f} m，含分岔前区外 30 m。'
        '同时关闭所有主层门扇，从文昌按实际接点遍历，I49、环池路各点、西渡和 I09 仍相通。'
        '图上交叉而不同高的路段不自动连边。渡河这一段须等船，禁车。')
    out(f'西渡槽宽 24 m，常水深 {q["depth"]:.2f} m，渡船吃水 0.60 m，余深 {q["keel"]:.2f} m。'
        '渡船长宽高 7.5 × 2.6 × 2.7 m，泊位 10 × 4 m，过船与横渡分时。'
        '两岸各设宽 3 m、水平投影 16 m 的伸缩跳板。固定铰 +0.600，浮端 +0.120 至 +0.640，'
        f'两工况绝对坡度 {q["ramps"][0]:.2f}% 和 {q["ramps"][1]:.2f}%。')


    out('## 02　瑶池别宫与北廊')
    image(2)
    out('宝阁座东向西，临瑶台望弇山。柱轴东西 5 + 5 + 6 + 5 + 5 m，南北 4.5 + 4.5 + 6 + 4.5 + 4.5 m。'
        '地面 +9.000，檐下梁底 +14.000，灯下 4.640 m，上檐脊 +25.000。下檐中留空 16 × 14 m，'
        '上檐单独切隐。瑶台宽 34 m、进深 16 m，台面与阁同高，十柱托台，北排最东一柱埋岸，南北栏留口。')
    out('九凤丹霞扆立在王母主座东，主座西为碧玉盆承案，盆底 +9.820。南北折廊从宝阁西墙两隅接两宴阁，'
        '三阁都可从台侧散席。宾客由东进前庭，从扆北侧绕入。王母自寝阁东门过曲桥，沿光碧堂西的内廊折向宝阁南门。'
        '酒果从北门至承案北侧，抵席前各用一门。')
    out(table(['使用者','行走顺序','最窄实用带 m'],(
        [a,b,num(min(p.work['clear_'+k][0] for k in keys.split()))] for a,b,keys in [
        ('王母','寝阁 → 曲桥 → 内廊 → 宝阁南门 → 主座旁','CROOK QUEEN'),
        ('宾客','I55 → 东门 → 前庭 → 宝阁东门 → 扆北','GUEST'),
        ('园中送果','南门 → 公共路交会段 → 翠水 → 北廊西端 → 宝阁北门','FRUIT PASS DINE'),
        ('酒官与掌膳','杂役院内阶 → 南门 → 小桥 → 酒厨夹道 → 各院','Y_STEP DUTY WINERY DISH'),
        ('天厨援宴','东侧便路 → 阁道下 → 小庖厨东门 → 备膳房','AID COOKIN DISH'),
        ('七衣近侍与普通侍女','七室各有门户，南院通前庭，侍女院北门独通北廊','COURT MAID')])))
    out('### 沿翠水先取后洗')
    out('翠水从东往西。厨院取水 +9.800，杂役小桥下 +9.100，酒坊取水 +8.600，洗瓮 +8.000。'
        '分台、分阶、分院入水，洗瓮场设沉渣槽，洗水不回接取水台。酒库、酿造间和果房居西，'
        '灶房、薪房、备膳房和食材库居东。杂役从 +16.000 的院内下至 +14.000 南门，过 +11.000 小桥入夹道。'
        '阁道自 I06 斜裁入界，越车道与援宴便路，至北廊东端落地。')
    out(f'阁道下两处净高分别为车道 {q["COACH"]:.3f} m、天厨便路 {q["CHEF"]:.3f} m。'
        '天厨便路与礼车坡另有同高交点 (−560, −385)，放车时先清路口。'
        '送果廊在 (−790, −379) 跨入环池路，至 (−748, −379) 沿 +9.500 共用 42 m，'
        '此段柱线让开公共带，门禁退到园墙。过翠水的桥在 (−724, −380)，独立于旧桥。')
    out(f'将整个下穿路幅与阁道板投影裁交后，车道最小余高 {q["full_COACH"]:.3f} m，'
        f'援宴便路 {q["full_CHEF"]:.3f} m。图 002 节点 09–11 另列南宴阁十柱的落床、'
        '环池路与送果廊共用的单一铺板、场外步道。')
    out('### 礼车入场、落客和原路北返')
    out('I07 至 I47 一牌单放，场内保持 12 × 6 m 调度条件。礼车合计前悬 5.5、后悬 3.5、宽 3.2、高 4.8 m，'
        '俯仰预留 0.45 m，转向半径 12 m。先验坡和限高，再将回转场与北喉合成有凹角的边界，'
        '逐姿态将边界逆转到车体局部系，量边到车体矩形的距离，校验出向与来向相反。')
    out(f'入口最大坡 {q["pitch"]:.2f}%，侧余 {q["lat"]:.2f} m，净高余 {q["head"]:.2f} m。'
        f'中心间距上限 50 mm，扫过 {q["poses"]:,} 姿态。最不利为第 {p.work["hit"][1]+1} 姿态，'
        f'靠北喉西肩，原始间隙 {p.work["hit"][0]:.4f} m。按半步平移与最远角转动扣 {q["sample"]*1000:.2f} mm，'
        f'连续扫掠余量 {q["turn"]:.4f} m，要求 ≥ 0.50 m。第 {p.work["stop"]+1} 姿态停稳，'
        f'踏凳侧投影 ({csv(p.work["foot"])})，至 I55 的场内步行段 {q["drop_len"]:.3f} m，沿落客线再步行 16 m 至东门。')
    out(f'步行宾客从文昌客道接 3 m 候行道，绕回车场东侧、南侧，于 (−589, −320) 会合。'
        f'扣除半幅和采样余量后，步道与完整车身扫掠最小间隔 {q["verge"]:.3f} m。'
        '落客短线与扫掠相交，只能停稳后通过。')
    out('## 03　蟠桃园与四类力士院')
    image(3)
    out('自南门 +10.000 经花亭入前园，溪东主路沿坡向北，中园台地 +16.000，后园路端 +24.000。'
        '西北独泉与饮马塘分水。临泉亭看上潭，中潭北喉建石桥，西岸赏花楼与观花台相接，东岸水阁临水。'
        '水过下潭，南门西侧穿环池路独涵归池。')
    out(table(['桃林','熟期','果相','株数','同行株距 m','冠径 m','冠缘至避让区余量 m'],(
        [name,age,fruit,1200,num(step),num(2*r),num(gap_m)] for name,age,fruit,step,r,gap_m in reversed(p.groves))))
    out(f'按三片各 1,200 株逐号校核。控制冠幅用于碰撞与镜头放样，最小冠间距 {q["crown"]:.3f} m。'
        f'中潭北石桥按北缘 Y −519.800 插算上游汛水，梁底余高 {q["garden_free"]:.3f} m。'
        '园路在花亭、临泉亭及水阁的台基外收坡，亭内通段用水平地栿。赏花楼由东向西登 36 级，踏面 320、踢面 150，楼面 +23.400，北侧梯井留空。')
    out('土地起居正房朝南门，自成小院。管园馆将册籍房与仙吏值房并列。东墙外另围力士院，'
        '锄树、修桃、运水、打扫四舍与器具库同院。西门对园东侧门，南门外与杂役院共用便道，'
        '不借杂役院穿行。门外转运、园内守门与管园查册三条线在图中分开。')
    out('## 04　西磴云门与离恨天兜率宫')
    image(4)
    out('### 踏级和移交')
    out('自 I22 +18.000 向西接石磴，向北 80 级至 +30.000，平台折返，向南 100 级至 +45.000。'
        '平接后由西行折北行进入 I23。移交后先北后西，出玄关后向北再登 HIGH 100 级到 +160.000，'
        '直走 14 m 抵南门 (−1756, −1290, +160)。每级升 150、踏 400，水平移交不计入楼梯升高。')
    out(table(['分段','所属层','三维折点 m','单向直视泄漏','反向直视泄漏','内角余深 m'],(
        [key,level,' → '.join('('+csv(pt)+')' for pt in elbow(p,key)),
         *(f'{121-count}/121' for count in p.work[key][1]),num(p.work[key][0])]
        for key,level in [('CLOUD',YA),('HIGH',DS)])))
    out('两个 L 形玄关各有两条 16 m 直段，通道净 4 × 5 m，通高不透明墙厚 1.200 m，内角补实。'
        '两端截面各均分十段，含端点各取 11 个样点，两向各连 121 条线。按实际墙块裁线，擦墙不计命中。'
        '另以任意两端横向偏移各 ≤ 2 m 推得中点到两轴均 ≥ (16 − 2) / 2 = 7 m，扣半幅 2 m 后仍退入实角 5 m。'
        '以通高实墙各条边分格，验证中点集合外扩 5 m 的整块区域均有实体覆盖。沿中心线另验墙边不侵入 2 m，排除横封。')
    out('I23 在主层 (−1034, −496, +45) 对应子层 (−1740, −1220, +145)。去程平移 (−706, −724, +100) m，'
        '返程反向，保留朝向和截面内相对位置。主层可见集 A–F 与 EX 互斥，遮住旧层再开新层，禁可见交融。'
        'CameraBounds 为 X [−1894, −1626]、Y [−1414, −1186]，锚点向场界最小内退 '
        f'{q["border"]} m，大于要求的 22 m。相机半径 ≤ 18 m。四边及崖底设五块 Gen Black，均不作落脚面。')
    out('### 南门外廊接四院')
    out('独立基面中心 (−1756, −1340, +160)，控制外廓 128 × 100 × 28 m。下列偏移均相对这个中心。'
        '南门外廊正入讲堂，东西各折一径。丹房单设北院，东侧供炭，西侧寻牛，均能绕开听讲中道。')
    out(table(['院落','平面与标高','动作与构造'],[
        ['中院 · 朱陵丹台','36 × 32 m，层面 +160 / +165.4 / +170.8，脊 +184.6',
         '三层飞檐。四周回廊围 14.4 × 16 m 明间。太清道坛居中，讲道莲台坐北面南。'],
        ['北院 · 八卦丹房','32 × 24 m，炉心 (0, −32)，排烟风帽顶 +176.3',
         '炉座对边 6400，炉身 5600，北起顺时针为坎、艮、震、巽、离、坤、兑、乾。东炭西火，南向开炉。'],
        ['东翼 · 值守与合库','东偏院 X +28 至 +60，三处西向出入口',
         '更衣、金角银角值房、器物丹药库沿廊相连。玉瓶与葫芦各四处，丹架、验药案同库。'],
        ['西翼 · 牧草偏院','西偏院 X −60 至 −28，东门入院，栏门朝南',
         '过外廊、折廊再见空栏。保留系桩、食槽、水槽与干草架。栏中不安置青牛。']]))
    out('朱陵丹台上两层各以七块板绕开中央挑空和 6.40 × 8.76 m 西梯井。每层两跑，各 18 级，'
        '升 150、踏 320、梯宽 2800，半层平台深 3000。层距 5400，扣板 400，净 5000。'
        '楼板、檐顶、栏墙和陈设分层淡隐。切换上层时保持当前脚下碰撞，挑空中不生成楼板或选点面。')
    out(f'开炉先清 R5500 范围，南面 6000 宽动作带退至 R8500。下翻 2400 后，炉扇最远点至南墙净 {q["fire"]:.3f} m。'
        '加炭、添火、夹钳和炭箱留在动作带外。八卦牌为炉位标识，不能据此推导宫门、星官或人物持宝状态。'
        '退线只校核游戏动作占位，排烟穹顶为美术与遮挡分件。')


    out('## 05　相机、复核与施工交接')
    out('物件按底面中心放样。局部轴与世界轴平行。先把建筑锚点以 cm 转为整数 mm，再加物件局部偏移。'
        '每一分量均满足 `10 × world_cm = 10 × building.world_cm + 1000 × local_m`。'
        '放坡板按高低端投影和折点斜拼，桥涵替换同段铺装，岛岸、斜裁板、屋顶、翼石按图中有效轮廓加工。'
        '铺地与实体的外包盒不得同时生成重叠碰撞。')
    rules={'Solid':'实物保留碰撞。云门岩芯和顶岩遮挡相机。','Cutout':'仅淡出遮住视线的近墙、柱、树冠或栏段。',
           'RoofShadow':'切顶后保留阴影代理。','FloorMask':'仅启用当前层可走、可点平面，楼梯沿升向连续。',
           'VisionBlocker':'门扇与墙的视线按开启状态计算。','CameraBounds':'限制锚点，禁拾取。',
           'GenBlack':'崖外封边，隔绝关卡外背景。','Open':'开放式标识、水雾或触发体，不封通路。'}
    out(table(['camera_rule','件数','实装处理'],(
        [key,sum(o.row['camera_rule']==key for o in p.objects),note] for key,note in rules.items())))
    out('### 本轮校验')
    out(f'基线 `cd11f38`，单人复查。读取阶段 1 总表、26 个 GAR 地标、15 处接面。'
        f'分房复核 {len(p.room)} 处，梁下净高 5.000 m，符合 4.6–5.4 m。'
        f'按门轴至扇尖外角扫过的扇形检查 {q["leaf_count"]} 扇门，最小径向余量 {q["door_margin"]*1000:.1f} mm'
        f'（{q["door_hit"]}）。{len(p.runs)} 条人行线逐段核对固定障碍和全开门扇，另复核 {q["joins"]} 处支路三维衔接。'
        f'送果、酒膳与丹房搬运取 1.90 × 1.10 × 2.10 m 携物者，转角以外接圆包络，最小单侧余 {q["carry"]:.3f} m。')
    out('反例只改内存副本。每次须由指定的几何或数据条件拒绝，错误类型不符也视为失败。')
    out(table(['反例','命中断言','结果'],([reason,code,'拒绝'] for reason,code in p.failures)))
    out('### 图面和数据复验')
    out('`python 技术参考/天宫施工图_TG-E.py` 生成图、清册与本册。'
        '`python 技术参考/天宫总控校验.py --check --objects 技术参考/天宫施工物件清册_TG-E.json` '
        '对接全区 Schema。`python 技术参考/天宫施工图_TG-E.py --check --edge` 只读重算、量图和检查手册。'
        '联查总控图时再给总控命令加 `--edge`。')
    if verified:
        out('本机 Microsoft Edge 无头实测。按 96 dpi 对整张 SVG 截图并查 PNG 尺寸。'
            '字体就绪后读取每个文字框，对页框与分图框、其余文字框、所有显式描边逐项检测。'
            'lines 按线段加半线宽与文字框求交。另查不可见空字、越界图元、漏列描边及手册四图加载。'
            '临时页面、浏览器配置与 PNG 随 TemporaryDirectory 退出删除。')
    else:
        out('下表仅列 XML 统计与目标像素。待在装有 Microsoft Edge 的本机以 `--edge` 重新生成并核实。')
    out(table(['图号','全幅 px','文字','描边线段','clips','overlaps','lines','SVG SHA-256 前 16 位'],(
        [k,f'{d["width"]} × {d["height"]}',d['texts'],d['segments'],
         *([0,0,0] if verified else ['待验']*3),digest(svgs[k])[:16]] for k,d in stats.items())))
    out('总控文本 SHA-256　`'+p.hash+'`\n\n清册文本 SHA-256　`'+digest(objects)+
        '`\n\n文本哈希采用 UTF-8、无 BOM、LF。图面复验与清册比对基于同一批派生值。')
    out('### 原典、旧图与联查范围')
    out('依据 [天宫布局与星官](天宫布局与星官.md)、[钟山天庭人物](../人物设定/03_钟山天庭.md)、'
        '[瑶池星官与周边地理](../考据资料/瑶池星官与周边地理查考.md)、'
        '[蟠桃园与天园星官](../考据资料/蟠桃园与天园星官.md)、'
        '[天厨内厨与酒旗](../考据资料/天厨内厨与酒旗.md)、'
        '[离恨天兜率宫选址与形制](../考据资料/离恨天兜率宫选址与形制考据.md)。'
        '《西游记》第五回用于分林、备宴与离席路径，第七回用于炉位，第三十三至三十五回用于童子与器物关系，'
        '第五十二回用于层廊之后见空栏。图中具体坡度、间距、器位、回廊层板和移交做法属 K8 施工方案。')
    out(table(['图组','已核对图面','本轮处理'],[
        ['总图','[天庭总图](钟山天庭总图.svg) · [阶段 1 总控](天宫UE5总控与坐标分区图.svg) · '
         '[西北天门与瑶池](西北天门与瑶池图.svg)','核对方位、天河与西磴。独立层只以 I23 移交。'],
        ['别宫','[全院](瑶池宫整体布局图.svg) · [三阁](瑶池宫三阁布局图.svg) · [北廊](瑶池宫北廊图.svg)',
         '核对三洲、寝阁、堂、门与送膳。001、002 细化，旧图保留。'],
        ['桃园','[全园](蟠桃园整体布局图.svg) · [桃林水系](蟠桃园水系与桃林图.svg)',
         '核对三片与独泉，003 按本轮要求将水阁定在东岸。'],
        ['北界','[天厩驿与御马监](天厩驿与御马监布局图.svg) · [监内](御马监内部布局图.svg)',
         'I07、I08、H09、H10 沿来向续接。'],
        ['东界','[紫微](紫微垣内宫图.svg) · [太微](太微垣朝堂图.svg) · [天市](天市垣坊市图.svg)',
         '联查阁道、赴宴、南引水和天河下游。'],
        ['西南','[劲草山](劲草山区域地形图.svg) · [蛟龙山](蛟龙山区域地形图.svg) · '
         '[蛟龙山西段](蛟龙山西段布局详图.svg)','联查西渡南岸、干流来向与下游水路。']]))
    out('**B 级抽查决定。** 环池路与送果廊同坐标、同高程的 42 m 段用敞廊，保持 4 m 公共路。'
        '若加跨线高桥会改变两端纵坡，且违背同高控制点。代价是送果与行人同段相遇，携物队列须靠边让行。'
        '南堤东引道斜交桥面，直砌南栏会侵入公共带，本次外展翼石、斜接护栏，保留原坎和净跨。'
        '改变柱网、门位、坡折点、桥栏或车体时重新验算。')
    out('**阶段 3 联查留项。** 旧桃园总平中水阁图位偏西，本轮采用中潭东岸 (−788, −496)。'
        '人物分册有关两院东西相邻的字样待统一，力士院中心 X −706，杂役院 X −636，力士院在西。'
        '本轮只新增本册四幅施工图，旧 23 图、主文、人物及相邻区保留原样。总图和人物文字的统一由阶段 3 处理。')
    out('**实玩复验点。** 同时关宫门与园门，从文昌携队到西渡并在汛期上船。礼车回转时从东侧试送膳，'
        '观察交点等候与落客。持物经北门入宴，旋转相机检查扆、折廊和树冠。'
        '低速正反跨 I23，在预载未就绪时回退，确认朝向、队友、遮挡与底色。'
        '由西梯逐层绕丹台，试点挑空，检查楼板拾取、上层淡隐和檐影。')
    out('## 附录 A　地标、接面与纵坡控制')
    out('地标采用总控基准点和外廓。物件数计入以该点为基准的沿线附属件，关卡外封边与 HIGH 天阶挂 E_DOU。'
        '点位和外廓不充当房间的实墙碰撞。')
    out(table(['锚点','名称','SubLevel','世界 XYZ m','外廓 m','件数'],(
        [k,v['name'],v['sublevel'],csv(p.pt(k)),csv(v['size_m'],'×'),p.serial[k[2:]]] for k,v in p.land.items())))
    out('接面方向依总控 direction_refs。下表按世界 mm 列中心、左下、右下及共同顶标高。'
        '水口中心用常水位，下角落在渠底。除 I23 列两行外，两个子层的还原值逐项相同。'
        '图 001 元数据提供每端中心和四角。as_built 另列本区路面件或水段、端面和切线。')
    out(table(['接口','名称','中心 XYZ','左下 XYZ','右下 XYZ','顶 Z','净宽 × 高 mm'],(
        [k+(' 去' if j==0 else ' 到') if k=='I23' else k,p.ports[k]['name'],
         csv(face[0]),csv(face[1]),csv(face[2]),face[3][2],
         csv([mm(p.ports[k][i]) for i in ('width_m','clear_m')],'×')]
        for k in PORTS for j,face in enumerate(p.sections[k][:2 if k=='I23' else 1]))))
    out('坡折点按图内行进顺序列世界 m。台阶以水平投影算坡，踏步尺寸按详图。水上浮端取常水。')
    take={'GUEST':1,'COACH':2,'GALLERY':4,'DAM':0,'WEST':2,'RING':0,'RIDGE':0,'FRUIT':0,
          'SERVE':0,'CHEF':0,'FERRY':0,'DROP':0,'CLOUD':0,'HIGH':0}
    out(table(['线名','净宽 × 高 m','最大绝对坡 %','三维折点 m'],(
        [k,csv([p.road[k][i] for i in ('width_m','clear_m')],'×'),
         num(max(abs(grade(a,b)) for a,b in PAIRS(p.paths[k][j:]))),
         ' → '.join('('+csv(a)+')' for a in p.paths[k][j:])] for k,j in take.items())))
    out('## 附录 B　单体和通行复核明细')
    out('建筑轴线起止按西北、东南角列世界坐标。表中净高取首层檐廊或室内梁底，挑空另见详剖。')
    out(table(['锚点','空间','西北 XY m','东南 XY m','完成面 m','净高 m','分组'],(
        ['E_'+b,name,csv(box[:2]),csv(box[2:]),num(z),num(h),g] for b,name,box,z,h,g in p.room)))
    out('<details><summary>逐线复核　·　折点、设计宽与最窄实用宽</summary>')
    out('实用宽取设计宽和中心至最近障碍距离两倍中的较小值。检查段内高 2.7 m 的带状空间，'
        '开门取全开扇位。构件栏列出附近的障碍，实用宽等于设计宽时以铺装边界为限。')
    out(table(['线号','路线','设计宽 m','实用宽 m','附近构件','折点 XYZ m'],(
        [k,name,num(wide),num(p.work['clear_'+k][0]),p.work['clear_'+k][1] or '—',
         ' → '.join('('+csv(a)+')' for a in path)] for k,(name,path,wide,_) in p.runs.items())))
    out('</details>')
    parts.extend(object_details(p))
    return '\n\n'.join(parts)+'\n'



LINK=re.compile(r'(!?)\[([^\]\n]+)\]\(([^)\n]+)\)')
ROW_ID=re.compile(r'^\|(TG-E-[A-Z0-9_]+-\d{4,})\|',re.M)


def inspect_manual(p,doc):
    ids=ROW_ID.findall(doc)
    require(Counter(ids)==Counter(o.row['id'] for o in p.objects),'MD_INDEX',len(ids))
    refs=LINK.findall(doc)
    require(len(refs)==doc.count(']('),'MD_FORMAT',len(refs))
    images=[]
    for flag,title,ref in refs:
        target=(p.doc.parent/ref).resolve()
        require(not Path(ref).is_absolute() and target.is_relative_to(ROOT) and target.is_file()
                and target.stat().st_size>0,'BROKEN_LINK',ref)
        if flag:
            node=ET.parse(target).getroot()
            require(title==node.findtext(SVG_NS+'title'),'MD_TITLE',title)
            images.append(ref)
    require(images==['TG-E/'+k+'.svg' for k in SHEETS],'MD_IMAGES',images)
    return len(refs)


def render_manual(p,doc):
    """只处理本册实际使用的 Markdown 子集。按原文顺序嵌图、表格、标题、折叠栏和相对链接。"""
    def inline(line):
        def insert(m):
            flag,title,ref=m.groups()
            return (f'<img alt="{title}" src="{ref}">' if flag else
                    f'<a href="{ref}">{title}</a>')
        data=LINK.sub(insert,html.escape(line))
        data=re.sub(r'\*\*(.+?)\*\*',r'<strong>\1</strong>',data)
        return re.sub(r'`([^`]+)`',r'<code>\1</code>',data)
    page=['<!doctype html><html lang="zh"><meta charset="utf-8">',
          f'<base href="{p.doc.parent.as_uri()}/">',
          '<style>body{font:16px/1.7 "Microsoft YaHei";margin:36px auto;max-width:1160px;color:#163c40}'
          'h1,h2{border-bottom:2px solid #386264}table{width:100%;border-collapse:collapse}'
          'th,td{font-size:13px;border:1px solid #92aaa3;padding:6px;overflow-wrap:anywhere}'
          'img{display:block;width:100%;height:auto}code{overflow-wrap:anywhere}'
          'summary{cursor:pointer;color:#aa392b}details{margin:12px}</style><body>']
    for block in doc.strip().split('\n\n'):
        if block.startswith('<details><summary>') or block=='</details>':
            page.append(block)
        elif block.startswith('#'):
            level=len(block)-len(block.lstrip('#'))
            page.append(f'<h{level}>'+inline(block[level:].strip())+f'</h{level}>')
        elif block.startswith('|'):
            rows=block.splitlines()
            count=rows[0].count('|')
            require(len(rows)>1 and all(s.count('|')==count and s.endswith('|') for s in rows)
                    and rows[1]=='|'+('---|'*(count-1)),'MD_TABLE',rows[:2])
            page.append('<table>')
            for i,row in enumerate(rows):
                if i==1:
                    continue
                tag='th' if i==0 else 'td'
                page.append('<tr>'+''.join(f'<{tag}>'+inline(text)+f'</{tag}>'
                                            for text in row[1:-1].split('|'))+'</tr>')
            page.append('</table>')
        else:
            page.append('<p>'+inline(block)+'</p>')
    page.append("""<script>
    addEventListener('load',async()=>{
      await document.fonts.ready;
      const pics=[...document.images].map(el=>[el.alt,el.naturalWidth,el.naturalHeight,
                  el.complete&&el.getBoundingClientRect().height>0,el.getAttribute('src')]);
      const seen=[...document.querySelectorAll('tr td:first-child')].filter(
                        el=>/^TG-E-[A-Z0-9_]+-[0-9]{4,}$/.test(el.textContent));
      const info={pics,rows:seen.length,links:document.links.length,sections:document.querySelectorAll('details').length};
      const node=document.createElement('pre');node.id='result';node.textContent=JSON.stringify(info);
      document.body.replaceChildren(node)
    })</script></body></html>""")
    with tempfile.TemporaryDirectory(prefix='K8-TGE-doc-') as tmp:
        path=Path(tmp)
        src=path/'book.html'
        src.write_text('\n'.join(page),encoding='utf8')
        result=read_dom(path,src)
        require(len(result['pics'])==4 and result['rows']==len(p.objects)
                and result['links']+4==len(LINK.findall(doc)) and
                result['sections']==len(p.land)+len(p.groves)+1,'DOC_LOAD',result)
        for (title,width,height,ready,src),k in zip(result['pics'],SHEETS):
            require(ready and min(width,height)>0 and title.startswith(k+'　')
                    and src=='TG-E/'+k+'.svg','DOC_FIGURE',title)
    require(not path.exists(),'TEMP',path)
    return result


def build():
    p=Project()
    for stage in [lake,palace,north,garden,dou,cloud,approaches]:
        stage(p)
    verify(p)
    svgs={k:fn(p) for k,fn in zip(SHEETS,[sheet1,sheet2,sheet3,sheet4])}
    objects='[\n'+',\n'.join(json.dumps(it.row,ensure_ascii=False,allow_nan=False,separators=(',',':'))
                             for it in p.objects)+'\n]\n'
    records=json.loads(objects,object_pairs_hook=unique)
    require(records==[o.row for o in p.objects],'JSON','逐件序列化前后不一致')
    for row in records:
        check_row(p,row)
    return p,svgs,objects


def matches(file,content):
    return file.is_file() and file.read_text('utf-8')==content


def output(path,content,check):
    if matches(path,content):
        return
    require(not check,'STALE',path)
    require(path.resolve()==path and path.is_relative_to(ROOT),'DESTINATION',path)
    path.write_bytes(content.encode('utf8'))
    require(matches(path,content),'WRITE',path)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='不写入，仅对比派生物并重验几何')
    parser.add_argument('--edge',action='store_true',help='要求 Edge 实测全部 SVG 和图册，无浏览器则报错')
    args=parser.parse_args()
    p,svgs,objects=build()
    q=p.summary
    print(f'TG-E | {len(p.land)} 处地标 / {len(p.sections)} 个接口，30 面中心和四角差 0 mm，'
          f'{q["rows"]:,} 件，{len(p.trees):,} 株桃树，{len(p.runs)} 条步行线。')
    print('子关卡分布',dict(Counter(o.row['sublevel'] for o in p.objects)))
    print(f'闭园公共路 {q["public"]:.3f} m。停泄 / 越堰通过，坎顶至潭汛水 {q["drop"]:.3f} m，'
          f'桥下余高 {q["free"]:.3f} m，六处斜交全幅最小余高 {q["wet_min"]:.4f} m，三口净距 {q["inlet"]:.3f} m，先取后洗通过。')
    print(f'礼车 {q["poses"]} 姿态，连续扫掠余量 {q["turn"]:.4f} m，'
          f'直段侧余 {q["lat"]:.2f} m、顶余 {q["head"]:.2f} m。')
    print('云门',[(key,p.work[key]) for key in ('CLOUD','HIGH')],
          f'实角余深 5 m，双层双向泄漏 0/484，石级 {q["steps"]}。')
    print(f'负例 {len(p.failures)}/{len(p.failures)} 命中指定断言，',
          ' '.join(code for _,code in p.failures),flush=True)
    run_edge=args.edge
    if not args.check and not run_edge:
        try:
            edge_path()
            run_edge=True
        except FileNotFoundError:
            pass
    if not args.check:
        p.folder.mkdir(exist_ok=True)
    jobs={p.folder/(k+'.svg'):s for k,s in svgs.items()}
    jobs[p.out]=objects
    # 对无浏览器的只读复验，只有全文、图、清册与已验版本一致时才保留原验收记录。
    preserve=(not run_edge and all(matches(f,t) for f,t in jobs.items()) and
              matches(p.doc,handbook(p,svgs,objects,True)))
    for f,t in jobs.items():
        output(f,t,args.check)
    for k in SHEETS:
        actual=(p.folder/(k+'.svg')).read_text('utf8')
        stats=sheet_stats(p,k,actual)
        if run_edge:
            d=edge_test(actual,k)
            require(all(d[field]==stats[field] for field in ('texts','segments','width','height')) and
                    all(d[code]==0 for code in ('clips','overlaps','lines','empty','outside','unknown')),
                    'EDGE_COUNTS',(k,d))
            print(f'{k} | Edge {d["ua"].split("Edg/")[-1]} | {d["width"]} x {d["height"]} px | '
                  f'{d["texts"]} texts {d["segments"]} segments | clips = {d["clips"]}, '
                  f'overlaps = {d["overlaps"]}, lines = {d["lines"]} | PNG 已清理',flush=True)
    doc=handbook(p,svgs,objects,run_edge or preserve)
    refs=inspect_manual(p,doc)
    if run_edge:
        report=render_manual(p,doc)
        print(f'Edge 图册 | {len(report["pics"])}/4 幅内嵌图已载入，{report["rows"]} 条单件索引。')
    else:
        print('本次未调用 Edge。', '已验文件与派生内容一致。' if preserve else '待以 --edge 验图。')
    output(p.doc,doc,args.check)
    require(inspect_manual(p,p.doc.read_text('utf8'))==refs,'DOC_READ',refs)
    require(digest(SOURCE.read_text('utf-8-sig'))==p.hash,'SOURCE_CHANGED',SOURCE)
    print(f'TG-E | {"只读一致" if args.check else "派生完成"} | 链接 {refs}，断链 0，错误 0。')


if __name__=='__main__':
    main()
