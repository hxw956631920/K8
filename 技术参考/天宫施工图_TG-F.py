#!/usr/bin/env python3
"""K8 · TG-F 四山施工图，Python 3 标准库。默认生成图、清册及手册。
--check 只读对版，--edge 在临时目录用 Edge 对全部图面和手册做实测。
所有空间量内部用 m，序列化前在地标局部量化一次。纸面 1 单位 = 1 mm。
"""
from __future__ import annotations

import argparse
import ast
import collections
import copy
import hashlib
import html
import json
import math
import re
import runpy
import struct
import tempfile
import xml.etree.ElementTree as ET
import zlib
from dataclasses import dataclass
from math import atan2, ceil, cos, degrees, floor, hypot, pi, radians, sin
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
TECH = ROOT / '技术参考'
SOURCE = TECH / '天宫UE5放样坐标.json'
ZONE = 'TG-F'
LEVEL = 'L_TG_SiShan'
OUT = ROOT / '天宫舆图' / ZONE
BOM = TECH / '天宫施工物件清册_TG-F.json'
BOOK = OUT.parent / 'TG-F建筑施工说明与物件清册.md'
# 共用总控的纯函数。run_name 非 __main__，不调用改写总图的入口，也不创建 pyc。
tc = SimpleNamespace(**runpy.run_path(str(TECH / '天宫总控校验.py'), run_name='tg_contract'))
raw = SOURCE.read_text('utf-8-sig')
# 按总控的 UTF-8 文本计算摘要，兼容 Git 在 Windows 检出时转换的 CRLF。
digest = hashlib.sha256(raw.encode('utf-8')).hexdigest()
D = json.loads(raw, object_pairs_hook=tc.unique)
W = tc.World(D)
pt, road, z = W.pt, W.path, W.z
lm, ports, nodes, R = W.lm, W.ports, W.nodes, W.roads
need, mm, pairs, distance = tc.require, tc.scaled, tc.segments, tc.delta
fmt, xyz, mix = tc.num, tc.xyz, tc.interp
NORTH = D['legacy']['north']
V = D['vehicle']
MOUNTAINS = ('平邪山', '蛟龙山', '劲草山', '束木山')
EXTRA = ('SE GATE N ROOT', 'BAY YARD', '', 'HAND')
SITES = [D['constellations'][m] + ['F_'+b for b in ext.split()]
         for m, ext in zip(MOUNTAINS, EXTRA)]
SHEET = {b: ZONE+f'-{i:03d}' for i, seq in enumerate(SITES, 1) for b in seq}
PORTS = ('I15 I16 I27 I28 I29 I30 I31 I32 I33 I34 I35 I52',
         'I20 I25 I26 I36 I56 I57 H08 H11',
         'I18 I19 I21 I24 I27 H01', 'I17 I26 I28 I29 I44 H03')
ROUTES = ('SOUTH CROSS RIDGE_S CITY_PASS FLOAT_S ARCH_S TREE SHRINE STAR ZHEN',
          'ROCK PACK TOWER A_STOP WEAVE OX CLIFF',
          'WEST_F SHOULDER RIDGE_W GRAIN',
          'RIDGE_E LOWLAND HEART TAIL STAGE PASS_E HORSE')
EPS = 1e-7


def scaled_vec(v, scale=1000):
    return tuple(mm(x, scale) for x in v)


def unit(a, b):
    s = distance(a, b)
    return (b[0]-a[0])/s, (b[1]-a[1])/s


def orient(a, b):
    return atan2(b[1]-a[1], b[0]-a[0])


def shift(p, angle, along=0., right=0.):
    return (p[0]+along*cos(angle)-right*sin(angle),
            p[1]+along*sin(angle)+right*cos(angle))


def zipz(a, b):
    return (b[2]-a[2])/distance(a, b)


def offset(k, p):
    return [round(x-y, 3) for x, y in zip(p, pt(k))]


def station(points):
    out = [0.]
    for a, b in pairs(points):
        out.append(out[-1]+distance(a, b))
    return out


def inside_f(p):
    return LEVEL in W.owners(p)


def part_route(name):
    """接至本区断面即止。不把 A_STOP 界外测坡点续成穿墙导航。"""
    return [p for p in road(name) if inside_f(p)]


def face(k):
    """从方向切线重建断面，与两层局部端点分别比对。水口中心是水面。"""
    port = ports[k]
    a, b = map(pt, port['direction_refs'])
    u, v = unit(a, b)
    h = mm(port['width_m'])/2
    dx, dy = round(-v*h), round(u*h)
    x, y, level = scaled_vec(pt(k))
    low = mm(nodes[k]['bed_m']) if k.startswith('H') else level
    hi = low+mm(port['clear_m'])
    return ((x, y, level), (x-dx, y-dy, low), (x+dx, y+dy, low),
            (x+dx, y+dy, hi), (x-dx, y-dy, hi))


def check_faces(faces):
    expected = {k for k, v in ports.items() if LEVEL in [e['sublevel'] for e in v['ends']]}
    need(set(faces) == expected and len(faces) == 28, '接面集合', set(faces)^expected)
    for k, observed in faces.items():
        for side in ports[k]['ends']:
            origin = scaled_vec(W.levels[side['sublevel']]['origin_m'])
            calc = tuple(tuple(i+j for i, j in zip(p, origin))
                         for p in [side['local_mm'], *side['section_local_mm']])
            need(calc == observed, '接面毫米', (k, observed, calc))


@dataclass
class Leg:
    """圆曲线前后仍落在控制折线的切点上，路基折点另保留在图上。"""
    p: tuple
    a: float
    length: float
    r: float
    end_z: float
    start: float

    def pose(self, s):
        x, y, zz = self.p
        if self.r:
            b = self.a+s/self.r
            x += self.r*(sin(b)-sin(self.a))
            y += self.r*(cos(self.a)-cos(b))
        else:
            b = self.a
            x, y = shift(self.p, b, s)
        return (x, y, b, zz+(self.end_z-zz)*s/self.length)

    def samples(self, step):
        n = ceil(self.length/step) if self.r else 1
        return [self.pose(self.length*i/n) for i in range(n+1)]


def alignment(path, radius):
    legs = []
    def add(p, angle, length, r, end):
        need(length > 0, '切线长度', length)
        seg = Leg(tuple(p), angle, length, r, end[2], sum(j.length for j in legs))
        need(distance(seg.pose(length), end) < EPS, '切点', (p, end))
        legs.append(seg)
    start = path[0]
    for a, b, c in zip(path, path[1:], path[2:]):
        first, last = orient(a, b), orient(b, c)
        da = (last-first+pi) % (2*pi)-pi
        setback = radius*math.tan(abs(da)/2)
        need(setback < min(distance(start, b), distance(b, c)), '切点越界', b)
        before = mix(b, a, setback/distance(a, b))
        after = mix(b, c, setback/distance(b, c))
        add(start, first, distance(start, before), 0, before)
        if abs(da) > EPS:
            add(before, first, radius*abs(da), math.copysign(radius, da), after)
        start = after
    add(start, orient(start, path[-1]), distance(start, path[-1]), 0, path[-1])
    return legs


TUNNEL = alignment(road('SOUTH'), V['turn_radius_m'])
TOTAL = sum(j.length for j in TUNNEL)
GATE_S = TUNNEL[-1].start
BLACK = [0, TUNNEL[1].start, TUNNEL[3].start, TUNNEL[5].start, GATE_S, TOTAL]
# 横向约定以进山方向为正向。门轴在净洞以外，门厚全部扣回有效净空。
PIVOT, THICK, LINTEL = 4.30, .30, 8.60
WING = 4.9
BAYS, PITCH = 30, 4.
DECK = BAYS*PITCH
BOARD = road('RIDGE_E')[:2]
AZ = orient(BOARD[1], BOARD[0])
TILT = zipz(BOARD[1], BOARD[0])
TURN = orient(pt('I29'),pt('I28'))-AZ
CORNER_RETURN = round(2.10*math.tan(TURN/2)+.12,3)
# 北端为桩号零，末端接 I29。横向 x 正数在临海一侧。
def board_point(s, x=0., dz=0.):
    q = shift(BOARD[0], AZ, s-DECK, -x)
    return (*q, BOARD[0][2]+(s-DECK)*TILT+dz)


def tunnel_pose(s):
    for leg in TUNNEL:
        if leg.start+leg.length+EPS >= s:
            return leg.pose(s-leg.start)
    return TUNNEL[-1].pose(TUNNEL[-1].length)


def leaf(side, a, half=PIVOT, thick=THICK):
    """尖端削 12 mm，方头旋转时的前缘会在门心互咬。a 从闭合到 90°。"""
    return [(side*(half-d*cos(a)+t*sin(a)), d*sin(a)+t*cos(a))
            for d, t in [(0, 0), (half, 0), (half-.012, -thick), (0, -thick)]]


def door_test(pivot, thick, soffit, open_angle):
    need(abs(open_angle-pi/2) < EPS, '未锁定全开', open_angle)
    live = 2*(pivot-thick)
    need(live+EPS >= ports['I31']['width_m'], '门扇占道', live)
    # 削边直线的端点在以门轴为圆心的闭圆内，凸组合亦在圆内。
    need(hypot(pivot-.012, thick) <= pivot, '双扇咬合', thick)
    for side in (-1, 1):
        for i in range(181):
            for x, y in leaf(side, i*pi/360, pivot, thick):
                need(-EPS <= x*side <= pivot+EPS and -.301 <= y <= 4.31, '启闭碰壁', (x,y))
    # 北侧出口比门槛高。量的是梁底到实际铺面，非相对门心的名义高度。
    grade = zipz(pt('I31'), pt('I32'))
    clear = soffit-grade*lm['F_GATE']['size_m'][1]/2
    need(clear >= ports['I31']['clear_m'] and .04 > thick*grade, '梁下净空', clear)
    return live, clear


def test_tunnel():
    step, radius = V['step_m'], V['turn_radius_m']
    h = R['SOUTH']['width_m']/2
    pitch = max(abs(j.end_z-j.p[2])/j.length for j in TUNNEL)
    need(pitch*100 <= min(R['SOUTH']['grade_max_pct'], V['max_grade_pct']), '洞道实坡', pitch)
    need(abs(TUNNEL[-1].r) < EPS and distance(TUNNEL[-1].p, pt('I31')) < EPS, '关门落位', GATE_S)
    need(R['SOUTH']['clear_m'] >= V['height_m']+V['pitch_allowance_m']+V['headroom_m'],
         '洞顶净空', V['height_m'])
    poses, axes = [], []
    for leg in TUNNEL:
        n = ceil(leg.length/step)
        poses.extend(leg.pose(leg.length*i/n)[:3] for i in range(n))
        axes.extend(leg.samples(.20)[:-1])
    poses.append(tunnel_pose(TOTAL)[:3])
    axes.append(tunnel_pose(TOTAL))
    def boundary(sign):
        return [shift(axes[0], axes[0][2], -8, sign*h)] + [
            shift(p, p[2], 0, sign*h) for p in axes]+[shift(axes[-1], axes[-1][2], 8, sign*h)]
    ring = boundary(1)+boundary(-1)[::-1]
    # 上坡时车顶向后退，逆行时换端。将前后端均扩至最坏水平投影。
    proj = V['height_m']*sin(math.atan(pitch))
    dims = (V['rear_m']+proj, V['front_m']+proj, V['width_m']/2)
    sag = (radius+h)*(1-cos(.1/radius))
    results = []
    for run in [poses, [(x, y, a+pi) for x, y, a in reversed(poses)]]:
        res = tc.swept_boundary(run, dims, ring, radius, step, sag)
        need(res[0] >= V['margin_m'], '龙车扫掠', res)
        results.append(res)
    # 相切线与坡折间的竖向误差用相邻斜率的最大变化乘较长悬伸复核。
    slopes = [(j.end_z-j.p[2])/j.length for j in TUNNEL] + [zipz(*road('CROSS')[:2])]
    bend = max(abs(a-b) for a,b in pairs(slopes))*(max(dims[:2])+dims[2])
    need(bend <= V['pitch_allowance_m'], '坡折余量', bend)
    width, clear = door_test(PIVOT, THICK, LINTEL, pi/2)
    # 正关直线段等分两侧与车间净距。车头、车尾连同俯仰投影均在直段之内。
    reserve=(width-2*V['width_m'])/3
    lane=(V['width_m']+reserve)/2
    positions=[(side*lane,0,-side*pi/2) for side in (-1,1)]
    polys=[tc.hull(p,dims) for p in positions]
    meeting=min([width/2-abs(p[0]) for box in polys for p in box]+[
        tc.clearance(a,b,c,d) for a,b in pairs(polys[0]+polys[0][:1])
        for c,d in pairs(polys[1]+polys[1][:1])])
    need(meeting>=V['margin_m'] and all(abs(y)<8 for poly in polys for x,y in poly)
         and min(TUNNEL[-2].length,TUNNEL[-1].length)>sum(dims[:2]),
         '直段双车',meeting)
    return dict(ring=ring, poses=poses, dims=dims, results=results, pitch=pitch,
                meeting=meeting,lane=lane,vehicles=polys,
                bend=bend, door=width, soffit=clear, ceiling=R['SOUTH']['clear_m']-V['height_m']-V['pitch_allowance_m'])


def north_check():
    tc.check_legacy_sources(W)  # 仅解析旧文件 AST，不导入 Shapely，不执行重绘
    tc.north(W)
    n = NORTH
    up, loop, bay = (W.out['north_'+s] for s in ('poses','loop','bay'))
    down = [(x, y, a+pi) for x, y, a in reversed(up)]
    # 复读旧脚本中的回转 / 避车 / 驻车参数。原式仅容许下列数值表达式。
    src = tc.assignments(n['file'])
    def value(t):
        if isinstance(t, ast.Constant) and type(t.value) in (int,float):
            return t.value
        if isinstance(t, ast.Name):
            return {'pi':pi, 'angle':math.acos(.85)}[t.id]
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub):
            return -value(t.operand)
        if isinstance(t, ast.BinOp):
            a, b = value(t.left), value(t.right)
            if isinstance(t.op, ast.Mult):
                return a*b
            if isinstance(t.op, ast.Div):
                return a/b
        raise ValueError(ast.dump(t))
    for name, run in [('up',up),('loop',loop),('bay',bay)]:
        legs = [[value(e) for e in pair.elts] for pair in src[name].args[1].elts]
        orig = tc.drive(up[-1] if name=='loop' else ast.literal_eval(src[name].args[0]), legs, V['step_m'])
        need(len(orig) == len(run) and max(math.dist(p,q) for p,q in zip(orig,run)) < EPS, '原轴轨迹', name)
    need(list(ast.literal_eval(src['park'].args[0])[:2])==n['park_m'] and
         ast.literal_eval(src['angle'].args[0])==.85 and n['loaded_m']==[5,5,1.1] and
         n['empty_m']==[2,5,1.1], '料车外廓', n)
    parked = (*n['park_m'],0)
    parked_box = (*tc.hull(parked, n['loaded_m'])[0], *tc.hull(parked, n['loaded_m'])[2])
    free = min(tc.rect_distance(p,n['empty_m'],parked_box) for p in down)
    dock = tc.rect_distance((*n['dock_m'],0), n['loaded_m'],n['walls_m'][-1])
    need(free > 1.35 and dock > 1.89, '让车与卸车', (free,dock))
    need(min(distance(parked,p) for p in bay) <= V['step_m']/2+EPS, '停位离轴', parked)
    need(R['PACK']['points'][0]=='I36' and R['PACK']['width_m'] < n['loaded_m'][2]*2+2*V['margin_m'],
         '车驮分界', n['trail_m'])
    W.out.update(pass_gap=free,dock_gap=dock,north_down=down)


# ------------------------ 施工构件与放样 ------------------------
# 类型限定默认材料与相机规则，单件可覆写。三围均为构造外包，不把斜坡包络当实心盒。
FABRIC = {
    'floor': ('青石甬面', 'Solid'), 'slab': ('架空杉板', 'FloorMask'),
    'yard': ('夯土细砾', 'Open'), 'field': ('草甸土坡', 'Open'),
    'path': ('凿岩踏道', 'Solid'), 'stair': ('錾纹石级', 'Solid'),
    'rock': ('崖体片岩', 'Solid'), 'wall': ('灰缝岩砌', 'Solid'),
    'partition': ('木骨灰壁', 'Cutout'), 'foot': ('覆盆石础', 'Solid'),
    'post': ('赭髹楠木', 'Cutout'), 'beam': ('桧木承梁', 'Solid'),
    'roof': ('黛瓦木椽', 'RoofShadow'), 'window': ('朱槛木棂', 'Cutout'),
    'door': ('包铁柏木', 'VisionBlocker'), 'metal': ('锻铁错铜', 'Solid'),
    'screen': ('木格绢屏', 'Cutout'), 'water': ('凿石蓄水', 'Solid'),
    'channel': ('防渗石渠', 'Solid'), 'pipe': ('陶胎铜管', 'Solid'),
    'earth': ('封泥石函', 'Solid'), 'hearth': ('耐火陶石', 'Solid'),
    'rack': ('榆木格架', 'Cutout'), 'case': ('防潮青石', 'Solid'),
    'table': ('榉木漆案', 'Cutout'), 'vessel': ('釉陶', 'Cutout'),
    'seal': ('朱砂错金', 'Cutout'), 'light': ('罩铜琉璃', 'Cutout'),
    'fence': ('栎木横枋', 'Cutout'), 'plant': ('实生木', 'Cutout'),
    'timber': ('油浸松木', 'Solid'), 'rail': ('栈道护木', 'Cutout'),
    'anchor': ('锻铁岩楔', 'Solid'), 'loom': ('木轴麻绳', 'Cutout'),
    'drum': ('漆木蒙皮', 'Cutout'), 'grass': ('编席草束', 'Cutout'),
    'boundary': ('镜头限界', 'CameraBounds'), 'black': ('暗面代理', 'GenBlack'),
    'stop': ('封崖石挡', 'Solid'), 'axle': ('车轮木铁', 'Cutout'),
}
@dataclass
class Item:
    row: dict
    kind: str
    label: str
    scope: str

    @property
    def local(self):
        return self.row['local_m']

    @property
    def world(self):
        return [q/100 for q in self.row['world_cm']]

    @property
    def size(self):
        return [q/1000 for q in self.row['size_mm']]

    @property
    def angle(self):
        return radians(self.row['yaw_deg'])

    def polygon(self, local=True):
        l, w, _ = self.size
        return tc.hull((*(self.local if local else self.world)[:2], self.angle), (l/2,l/2,w/2))


class Site:
    def __init__(self, suffix, caption, memo, axes=None):
        self.key = 'F_'+suffix
        self.id = suffix
        self.meta = lm[self.key]
        self.xyz = pt(self.key)
        self.l, self.w, self.h = self.meta['size_m']
        self.caption, self.memo = caption, memo
        self.parts = []
        self.halls = []
        self.axes = axes
        self.access = []
        self.leaves = []

    @property
    def name(self):
        return self.meta['name']

    @property
    def who(self):
        return '、'.join(self.meta['people']) or '南岸交界'

    def add(self, kind, name, pos, size, note, label='', *, yaw=0, group=None,
            material=None, rule=None, level=1, scope='main', absolute=False):
        """每次只发一件。小数毫米由局部计算结束后统一取整，世界毫米只做整数加法。"""
        if absolute:
            pos = offset(self.key, pos)
        vec = [round(v*1000) for v in pos]
        dims = [round(v*1000) for v in size]
        mat, cam = FABRIC[kind]
        suffix = group or kind.upper()
        record = dict(id=f'{ZONE}-{self.id}-{len(self.parts)+1:04}', name=name, zone=ZONE,
                      sheet=SHEET[self.key], sublevel=self.meta['sublevel'], building=self.key,
                      world_cm=[(mm(v,10)+i)/10 for v,i in zip(self.meta['world_cm'],vec)],
                      local_m=[v/1000 for v in vec], size_mm=dims, yaw_deg=round(yaw%360,6)%360,
                      fade_group=f"{self.meta['fade_group']}_{level:02}_{suffix}",
                      camera_rule=rule or cam, material_group=material or mat, arch_style=self.meta['arch_style'],
                      note=note)
        obj = Item(record, kind, label, scope)
        self.parts.append(obj)
        return obj

    def strip(self, kind, name, a, b, width, height, note, label='', **kw):
        angle = degrees(orient(a, b))
        return self.add(kind, name, ((a[0]+b[0])/2,(a[1]+b[1])/2,min(a[2],b[2])-(height if kind in ('stair','path','timber') else 0)),
                        (distance(a,b),width,height+abs(a[2]-b[2])), note, label, yaw=angle, **kw)

    def pad(self, name, x, y, l, w, top, depth, note, label='', kind='floor', **kw):
        return self.add(kind, name, (x,y,top-depth), (l,w,depth), note,label,**kw)

    def corral(self, name, x, y, l, w, side, opening, zz=0, height=1.6, kind='fence', gap_shift=0):
        """门垛内侧定宽，门外不设横栏，四角按搭接面截断。"""
        for d in '北南西东':
            vertical = d in '西东'
            sign = 1 if d in '东南' else -1
            h = (w-.32 if vertical else l)/2
            for i, (u, v) in enumerate([(-h,gap_shift-opening/2),(gap_shift+opening/2,h)] if d==side else [(-h,h)]):
                q = (u+v)/2
                center = (x+sign*(l-.16)/2,y+q,zz) if vertical else (x+q,y+sign*(w-.16)/2,zz)
                self.add(kind, f'{name}·{d}栏{i+1}', center,(v-u,.16,height),
                         f'门朝{side}，口内净 {fmt(opening)} m。转角对榫', yaw=90 if vertical else 0)
        return self

    def connect(self, title, start, end, width, note):
        a, b = offset(self.key, start), offset(self.key, end)
        self.access.append((title, a,b,width,note))

    def single(self, name):
        return next(p for p in self.parts if p.row['name']==name)


@dataclass
class Hall:
    name: str
    x: float
    y: float
    l: float
    w: float
    base: float
    height: float
    clear: float
    bays: int
    door: float
    side: str
    posts: list
    depth: list
    opened: bool


def hall(s, name, x, y, l, w, *, base=0., height=8., bays=3, door=3.2,
         side='南', open_shed=False, clear=None, windows=True, label='', depth=2):
    """柱心取墙内 0.75 m，砌墙、实开窗洞、梁枋和可切屋面分件。边界含出檐。"""
    clear = clear or s.meta.get('clear_m',WING)
    if side in '东西' and depth%2==0:
        depth=3 if (w-1.96)/3>=door+.9 else 1
    e = .6
    a, b, c, d = x-l/2+e, y-w/2+e, x+l/2-e, y+w/2-e
    xs = [a+.38+(l-2*e-.76)*i/bays for i in range(bays+1)]
    ys = [b+.38+(w-2*e-.76)*i/depth for i in range(depth+1)]
    h = Hall(name,x,y,l,w,base,height,clear,bays,door,side,xs,ys,open_shed)
    s.halls.append(h)
    first=len(s.parts)
    s.pad(name+'台面',x,y,l,w,base,.32,'石面找平，门槛嵌地。地板不随屋面消隐',label)
    for ri, yy in enumerate(ys):
        for ci, xx in enumerate(xs):
            if ri not in [0,depth] and ci not in [0,bays]:
                continue
            tag = f'{name}{chr(65+ri)}{ci+1}'
            s.add('foot',tag+'柱础',(xx,yy,base),(.66,.66,.18),'方趺承圆柱，角部与墙脚齿合')
            s.add('post',tag+'檐柱',(xx,yy,base+.18),(.42,.42,clear-.18),
                  f'圆径 420 mm，柱顶相对地坪 {fmt(clear)} m')
    for i, xx in enumerate(xs):
        if s.id=='WEI':
            # 楼板底在 +5.08。西井沿两端分截，避免穿过登楼人行净空。
            runs=[(b,-6),(6,d)] if -12<xx<-5.4 else [(b,d)]
            for j,(u,v) in enumerate(runs,1):
                s.add('beam',name+f'承板梁{i+1}-{j}',(xx,(u+v)/2,base+clear),(.34,v-u,.18),
                      '托望廊楼板，井内断梁，齐井口设边枋',group='SLAB',rule='FloorMask')
        else:
            s.add('beam',name+f'梁架{i+1}', (xx,y,base+clear),(.34,d-b,.44),
                  '承檩木梁，标高取梁底。开间按柱心量',group='ROOF',rule='RoofShadow')
    if not open_shed:
        # 实洞分段建墙，门扇收在内侧。墙顶实心封边归墙组。
        for direct in ('北','南','西','东'):
            vertical = direct in '西东'
            fixed = {'北':b+.16,'南':d-.16,'西':a+.16,'东':c-.16}[direct]
            cx = y if vertical else x
            half = (d-b-.64 if vertical else c-a)/2
            def panel(tag, kind, u,v, dz, wh, remark):
                q = cx+(u+v)/2
                center = (fixed,q) if vertical else (q,fixed)
                s.add(kind, name+direct+tag, (*center,base+dz),(v-u,.32,wh),remark,
                      yaw=90 if vertical else 0,group='WALL')
            if direct==side:
                raw = door+.24
                panel('左墙','partition',-half,-raw/2,0,clear,'木骨夹灰，顶封口')
                panel('右墙','partition',raw/2,half,0,clear,'木骨夹灰，顶封口')
                panel('门楣','partition',-raw/2,raw/2,3.8,clear-3.8,'槛下净高 3800 mm')
                for sign, tag in [(-1,'左'),(1,'右')]:
                    hinge = (cx+sign*raw/2,fixed) if not vertical else (fixed,cx+sign*raw/2)
                    s.add('door',name+tag+'门', (x+sign*raw/4,fixed,base+.02) if not vertical
                          else (fixed,y+sign*raw/4,base+.02), (raw/2,.12,3.76),
                          f'闭合态。向内开 90°，扣两扇后净 {fmt(door)} m。门闭保留视阻',
                          yaw=90 if vertical else 0)
                    s.leaves.append((hinge,sign,raw/2,side))
            elif windows and not vertical:
                span = min(3.6,half*.85)
                panel('左墙','partition',-half,-span/2,0,clear,'挡风山墙，实心墙顶')
                panel('右墙','partition',span/2,half,0,clear,'挡风山墙，实心墙顶')
                panel('窗台','partition',-span/2,span/2,0,1.2,'窗下槛')
                panel('槛窗','window',-span/2,span/2,1.2,2.35,'棂格可透，不作通路')
                panel('窗过梁','partition',-span/2,span/2,3.55,clear-3.55,'窗洞上沿')
            else:
                panel('山墙','wall',-half,half,0,clear,'山墙实砌，墙顶收口')
    s.add('roof',name+'悬山屋盖',(x,y,base+clear+.44),(l,w,height-clear-.44),
          '悬山举折，四边各出 600 mm。椽瓦整组隐，保留投影',group='ROOF')
    for obj in s.parts[first:]:
        obj.row['fade_group']=obj.row['fade_group'].replace('_01_',f'_01_B{len(s.halls):02}_',1)
    return h


def south_sites(sites):
    def make(k,*args):
        s = Site(k,*args)
        sites[s.key] = s
        return s
    s = make('JING','泉眼北侧上鞍，谷水东出后分流',
             '井木犴守西岸。北径先上腰道，井口给水沿东偏北凿槽。')
    s.pad('取水石台',-11,0,10,14,0,.6,'西边接守泉屋，临水止步','取水台')
    s.add('water','泉眼石窝',(0,0,-3),(8,8,3),'WELL 常水 +49，槽底 +46','井泉')
    s.add('metal','水衡镇尺槽',(-5.1,-1,-1.1),(.32,.36,2.35),'读水衡刻度，留握持侧净位','镇尺')
    hall(s,'守泉屋',-23,-6,13,10,side='东',label='守泉屋')
    s.add('rock','泉背开缝石',(-1,-9,-1),(13,4,5),'避开西行北坡，泉眼从石脚出露','石缝')
    s.add('rack','汲水木架',(-13,4,0),(3,.8,1.8),'空桶悬挂，槽口向东')
    s.add('channel','东引槽首',(14,-2.97,-3.8),(20.64,8,4.6),'随 WELL 至 FORK8 坡落，开口顺流',
          yaw=degrees(orient(pt('WELL'),pt('FORK8'))))
    s.add('metal','分泉双口堰鼻',pt('FORK8')[:2]+[nodes['FORK8']['bed_m']],(1.6,.45,1.7),
          'FORK8 鼻顶 +45.700，东西与南口分槽，不封断基流','分水堰',absolute=True,scope='water')
    s.add('water','南坡石潭底',pt('STONE')[:2]+[nodes['STONE']['bed_m']],(22,22,4),
          '南支独立收水，水面 +12。无下游管',absolute=True,scope='water')
    cx,cy,cz,_,_ = W.out['hydraulic']['RIDGE_S/FORK8']
    rise=10*abs(zipz(*road('RIDGE_S')[2:4]))
    s.add('floor','泉谷过渠岩桥',(cx,cy,cz-1-rise/2),(10,4,1+rise),
          '随岭路降坡，中心厚 1 m，渠上净空按斜板复核。仅跨 W8',
          yaw=degrees(orient(*road('RIDGE_S')[2:4])),absolute=True,scope='water')
    s.connect('北坡取泉',road('RIDGE_S')[1],[-923,857,49],3,'从泉西上北坡，西去 I27')

    s = make('GUI','北阶入祠，南廊望外坡','鬼金羊由祠阶入北庭。西库封存旧祀，南廊不通山外。')
    s.pad('祠上院',0,0,50,40,1,1,'北侧承 SHRINE 终点，净坪 +40')
    hall(s,'古祠',3,4,28,23,base=1,height=11.6,bays=5,side='北',door=4,label='古祠')
    hall(s,'祀库',-18,0,11,16,base=1,height=8,bays=2,side='东',windows=False,label='旧祀库')
    s.add('table','祭案',(3,8,1),(5.2,1.2,1.06),'三足承器，南留巡行面','祭案')
    s.add('vessel','黍稷祭簋',(3,8,2.06),(.62,.62,.44),'下口贴合祭案')
    s.add('case','旧祀录石匣',(-20,-3,1),(1.5,4.2,2.2),'经卷隔潮，朝东抽取')
    s.add('table','校录案',(-18,4,1),(3,1,1),'核旧祀册，与祭案分开')
    s.add('fence','外坡望栏',(0,19.6,1),(48,.25,1.26),'南沿止步','南望外坡')
    s.connect('祠阶',*road('SHRINE'),3,'北入 +40，南向眺望')

    s = make('LIU','北口受水，南坡运苗','柳土獐按水头自北向南分畦。渠西引头可关，末端不借天河。')
    s.pad('圃面基床',0,0,110,76,0,.4,'上畦高、下畦低，路沿南界',kind='field')
    s.add('water','灌口承池',(-4,-35,-2),(5,6,2),'北侧承 PLANT，底 +26','承池')
    s.add('channel','承池跌口',(-4,-31.375,-.65),(1.4,1.25,.72),'槽宽 1400，自承池南沿接入横渠')
    s.add('channel','圃内横渠',(-4,-30,-.65),(90,1.5,.72),'两头分灌，渠肩作挡水坎','北分渠')
    for i in range(7):
        x = -45+14*i
        s.pad(f'栽苗畦{i+1}',x,-5,10,39,.24,.38,'土垄分行，沟边让株',f'第{i+1}畦',kind='field')
        s.add('channel',f'渗灌支沟{i+1}',(x+5.8,-7,-.72),(.72,44.5,.7),'上接横渠，南端盲沟入土')
    hall(s,'移栽棚',26,26,36,12,bays=5,open_shed=True,label='移栽棚')
    s.add('rack','竹筐分苗架',(25,28,0),(18,1,1.3),'南沿集筐，出架向西')
    s.connect('运苗口',road('RIDGE_S')[5],[-440,891,28],3,'畦南接岭道')

    s = make('XING','坪南开口，西候东迎','星日马分开等候与接人。出北洞横道西折才到坪口。')
    s.pad('候关坪铺地',0,0,110,50,0,.4,'南口接 STAR，中央留空',kind='yard')
    hall(s,'候关长棚',-26,-9,45,17,bays=7,open_shed=True,label='下山候关')
    hall(s,'迎客长棚',26,-9,45,17,bays=7,open_shed=True,label='迎人等候')
    for j in (-1,1):
        for i in range(3):
            s.add('table',('候' if j<0 else '接')+f'长凳{i+1}',(j*(12+i*13),-12,0),
                  (9,.62,.5),'整凳靠棚北背风面')
    s.add('table','当差验次案',(9,10,0),(3.8,1.1,1),'东侧登记，南口中线放空','差役案')
    s.add('screen','迎候分列屏',(0,-8,0),(.36,18,2.4),'坪北分流，南端绕行')
    s.connect('坪口',*road('STAR'),4,'朝南开，接正路西侧')

    s = make('ZHANG','北出送食，东灶西膳','张月鹿在北门外接山道。出食向西，越十字后再进候关坪。')
    hall(s,'客膳堂',-16,3,39,28,bays=5,side='北',door=4,height=9.8,label='客膳堂')
    hall(s,'东厨',21,4,25,26,bays=3,side='北',height=9,label='东厨')
    for i in range(3):
        s.add('table',f'来客食案{i+1}',(-26+i*10,10,0),(6.4,1.35,.86),'案北通席，席间留步')
        s.add('hearth',f'背火釜灶{i+1}',(28,-3+i*7,0),(3,3.4,1.14),'东墙排烟，西侧添柴','釜灶' if not i else '')
    s.add('table','出膳长案',(14,-2,0),(2,6,1),'生熟分案，北出','出膳')
    s.add('water','清洗石槽',(14,12,-.2),(4,1.2,1.1),'独立换水，封桶外运')
    s.add('rack','食担架',(7,-15,0),(5,1.2,1.9),'留出中央北口','担架')
    s.pad('送膳前廊',0,-15.5,72,7,0,.18,'向北接正路')
    s.connect('送膳',road('RIDGE_S')[8],[476,895,10],4,'接候关坪，路口让行')

    s = make('YI','北装乐器，南列钟磬','翼火蛇由北庭收放礼乐大件。长匣东转，接轸宿车场。')
    hall(s,'习乐正坊',-9,2,54,30,height=11.4,bays=7,side='北',door=5,label='习乐正坊')
    hall(s,'匣库',30,3,16,22,height=8.8,side='北',label='匣库')
    for i in range(3):
        s.add('drum',f'建鼓{i+1}',(-29, -5+7*i,0),(2.4,2.4,3.1),'鼓面东向','建鼓' if not i else '')
    s.add('rack','编钟虡',(-16,11,0),(8,1.2,3.4),'木虡铜悬，离墙操作','钟')
    s.add('rack','编磬虡',(2,11,0),(7,1.2,3.2),'与钟列在同一演奏面','磬')
    s.add('table','校律案',(11,-3,0),(1.2,4,.96),'调弦区不占正门')
    s.add('case','长匣',(26,5,0),(1.2,8,1.1),'南北纵置，北出')
    s.pad('装运北埕',0,-17,74,6,0,.34,'东行运器经山道，不另开南口','北埕')
    s.connect('装运',road('RIDGE_S')[9],[664,891,15],4,'向东接轸')

    s = make('ZHEN','北口迎车，东肩换乘','轸水蚓在东排接出栈人，车泊在西。角栈不开放车驾。')
    s.pad('车场夯坪',0,0,120,72,0,.5,'中央回车地留空，北口净六',kind='yard')
    hall(s,'换乘东棚',43,0,21,50,open_shed=True,bays=3,depth=6,label='换乘棚')
    for i in range(5):
        y = -24+i*12
        s.pad(f'迎送泊位{i+1}',-41,y,25,8,0,.18,'车头向东，卸驾后退辕，独占一席',f'泊位 {i+1}',kind='floor')
        s.add('axle',f'轮挡{i+1}',(-52,y,0),(.45,5,.28),'泊位西端，不作横路门槛')
    s.add('rack','解辔架',(37,-15,0),(1,7,1.6),'换乘棚西侧交接')
    s.add('table','理乘案',(46,12,0),(4,1,1),'出栈后候车','理乘')
    s.add('fence','南端拦木',(0,35,0),(116,.28,1.5),'外坡断止')
    s.connect('北口',*road('ZHEN'),6,'I28 下东肩，先沿岭道向西')


def gate_sites(sites):
    def make(k,*args):
        s = Site(k,*args)
        sites[s.key] = s
        return s
    s = make('GATE','验诏在门南，关扇南启','王灵官居正关。验诏台退向西壁，鞭架设在东龛。人车停在扇端外。')
    s.axes = ([-16,-10,-4.7,4.7,10,16],[-7,0,7])
    for side, prefix in [(-1,'西'),(1,'东')]:
        s.add('wall',prefix+'外壁',(side*16.6,0,-.6),(.8,16,10.2),'贴崖实砌，外侧禁穿')
        s.add('wall',prefix+'闭关翼墙',(side*10.25,0,-.4),(11.9,1,9),
              '闭合分隔正关南北值室，扇轴随口内收边。不得绕翼墙')
        for tag,yy,run in [('北端',-7.4,1.2),('北门',-1.5,2.0),('南门',7.675,.65)]:
            s.add('wall',prefix+tag+'垛',(side*4.75,yy,-.4),(.90,run,9),
                  '内缘离中轴 4300。北室侧口 4300，南室扣止扣后侧口 2930')
        for i, y in enumerate((-4.2,4.2)):
            s.pad(prefix+('北卫室' if i==0 else '南值室'),side*10.7,y,11,7.4,0,.46,
                  '值室地坪与门心同标高，过槛以短坡接洞')
            if side>0 and not i:
                for k,(u,v) in enumerate([(5.2,10.3),(13.3,16.2)],1):
                    s.add('beam','东北侧室梁'+str(k),((u+v)/2,y,4.9),(v-u,.42,.60),
                          '登楼井两侧截梁，井口 3000 mm')
            else:
                s.add('beam',prefix+('北' if i==0 else '南')+'侧室梁',(side*10.7,y,4.9),
                      (11,.42,.6),'梁下 4900 mm，不伸进通车界')
        s.add('door',prefix+'扇巨门',(side*PIVOT/2,-THICK/2,.04),(PIVOT,THICK,8.16),
              '闭态。轴在 X±4300，尖端背角退 12 mm，向南启 90° 落锁，扣厚后净八米',group='LEAF')
        s.add('metal',prefix+'扇止扣',(side*4.38,4.36,0),(.16,.12,.42),'靠净界外缘，闭锁后才放车')
        for i,yy in enumerate((-6.3,6.3)):
            s.add('post',prefix+f'卫柱{i+1}',(side*15.2,yy,0),(.62,.62,4.9),'梁下净空 4900')
        s.add('light',prefix+'嵌壁灯',(side*5.4,5.95,3.1),(.32,.42,.66),'贴龛照门枕，不悬在车列上')
    s.add('table','王灵官验诏台',(-8.9,3.5,0),(2,4.2,1.1),'面向入关队伍。台端离开扇区','验诏台')
    s.add('seal','诏牒匣',(-8.9,3.5,1.1),(.82,1.2,.36),'随案落位，离开各扇扫掠')
    s.add('rack','九节金鞭兵器架',(10.6,4,0),(.9,3.6,2.5),'横托留槽，架与王灵官随身兵器分开','九节金鞭架')
    s.add('table','卫卒交更案',(-9,-4,0),(3.4,1,1),'门北值守，交更不穿门','交更案')
    s.add('beam','正关过梁',(0,0,LINTEL),(10.4,16,.65),'平底跨口，北边扣五米爬升的局部高差')
    s.pad('楼上望廊西板',-2.85,0,26.3,15,9.6,.35,'楼梯洞口以西，分层拾取',kind='slab',level=2)
    s.pad('楼上望廊东板',14.65,0,2.7,15,9.6,.35,'留 3000 mm 净宽梯井',kind='slab',level=2)
    s.pad('楼上望廊补板',11.8,3.45,3,8.1,9.6,.35,'楼梯井南缘接上层',kind='slab',level=2)
    s.add('stair','北室登楼折梯',(11.8,-4.05,0),(3,6.9,9.6),
          '四跑各 15 级 160×280，两端平台各 1350。仅从北室登楼','折梯')
    for side,tag in [(-1,'北'),(1,'南')]:
        for index,x in enumerate(range(-15,16,5),1):
            s.add('post',f'望廊{tag}排檐柱{index}',(x,side*7.2,9.6),(.44,.60,4.9),
                  '望廊上下柱头同轴，梁底净 4900，井侧留 80 mm 安装边',level=2)
        s.add('beam','望廊'+tag+'檐枋',(0,side*7.2,14.5),(32,.6,.65),
              '整根顺檐通长，顶托叠檐',level=2,group='ROOF',rule='RoofShadow')
    s.add('beam','望廊梁',(0,0,14.5),(32,.6,.65),'上层净高 4900 mm',level=2,group='ROOF',rule='RoofShadow')
    s.add('roof','关楼叠檐',(0,0,15.15),(34,16,3.85),'脊到 +14，关城总高 19 m，山腔上方保留覆岩',level=2)
    s.add('rock','关楼覆岩',(0,0,19),(34,16,2),'山腔顶实盖厚 2 m，外侧禁穿。门上无岭道入口',scope='tunnel')
    for i,(lo,hi) in enumerate(pairs(BLACK),1):
        q = tunnel_pose((lo+hi)/2)
        s.add('black',f'洞段遮黑 B{i:02}',(q[0],q[1],q[3]),
              (hi-lo,8,8),f'桩 {lo:.3f}~{hi:.3f}。沿圆曲线展开的触发体，非实体或水平盒',
              absolute=True,yaw=degrees(q[2]),group=f'B{i:02}_MASK',scope='tunnel')
    for i,leg in enumerate(TUNNEL,1):
        # 两洞口、关腔处切断洞壁和拱顶，路面连续。按中线切面定起讫。
        left=max(leg.start,.8,GATE_S+8 if leg.start>=GATE_S else 0)
        right=min(leg.start+leg.length,TOTAL-7.5,GATE_S-8 if leg.start<GATE_S else TOTAL)
        need(left<right,'开挖接缝',(i,left,right))
        span=right-left
        q=leg.pose((left+right)/2-leg.start)
        ground=min(tunnel_pose(t)[3] for t in (left,right))
        rise=abs(tunnel_pose(right)[3]-tunnel_pose(left)[3])
        cut=f'沿 K{left:.3f} 至 K{right:.3f} 扫掠。中线 R{fmt(leg.r)}，按端截面接齐'
        for sign,title in [(-1,'左'),(1,'右')]:
            a,b = shift(q,q[2],0,sign*4.4)
            s.add('rock',f'洞壁 {i:02}{title}',(a,b,ground),
                  (span,.8,8+rise),cut+'。设灯段按灯龛反扣',
                  absolute=True,yaw=degrees(q[2]),scope='tunnel',group=f'T{i:02}_WALL')
        s.add('rock',f'洞顶 {i:02}',(q[0],q[1],ground+8),(span,9.6,2+rise),
              cut+'。净洞 8 m，覆岩实厚 2 m，岩顶不可行走',absolute=True,
              yaw=degrees(q[2]),scope='tunnel',group=f'T{i:02}_VAULT')
        q=leg.pose(leg.length/2)
        s.add('path',f'洞底 {i:02}',(q[0],q[1],min(leg.p[2],leg.end_z)-.36),
              (leg.length,8,.36+abs(leg.end_z-leg.p[2])),
              f'展开长。取中线带宽扫掠，起终铺面 {leg.p[2]:+.3f} 至 {leg.end_z:+.3f}，厚 360 mm',
              absolute=True,yaw=degrees(q[2]),scope='tunnel',group=f'T{i:02}_FLOOR')
    for i in range(12,math.floor(TOTAL),16):
        if abs(GATE_S-i) < 10:
            continue
        x,y,a,zz = tunnel_pose(i)
        side = (-1 if (i//16)%2 else 1)
        b,c = shift((x,y),a,0,side*4.29)
        s.add('light',f'凹壁行灯 K{i:03}',(b,c,zz+2.6),(.52,.32,.76),
              '凿龛埋灯，面退净界 130 mm。只亮所在洞段',absolute=True,
              yaw=degrees(a),scope='tunnel',group='WALL_LIGHT')

    s = make('SE','I30 东南麓第一道天光','高明居进山右，高觉居进山左。两台后靠岩肩，前缘退开洞界。')
    a = orient(*road('SOUTH')[:2])
    for sign,who,tool in [(1,'高明望台','方天戟'),(-1,'高觉听台','板斧')]:
        x,y = shift((0,0),a,-.1,sign*6.2)
        s.pad(who,x,y,6.6,3.3,.48,.68,'台口望向下界，侧接三步踏石',who,yaw=degrees(a))
        x1,y1 = shift((x,y),a,1.8,sign*.8)
        s.add('rack',tool+'插座',(x1,y1,.48),(1.6,.48,1.6),'兵器靠台背放置',yaw=degrees(a))
        x2,y2 = shift((x,y),a,-3.78,0)
        s.add('stair',who+'登台阶',(x2,y2,0),(.96,2.6,.48),'三级 160×320 mm',yaw=degrees(a))
    s.add('boundary','外坡限镜面',(0,0,-.15),(12,8,8.3),'视口渐入，面法线沿进洞轴，禁穿崖背',
          yaw=degrees(a))
    s.add('beam','首券拱脚以上',(0,0,8.3),(1.6,14,2.5),'券底高于净洞，岩顶切界收暗',yaw=degrees(a))
    s = make('N','I32 北洞口见光，尚未到十字','巡关先横过东西山道。候关坪在西，三岔仍在更北。')
    for sign,txt in [(-1,'西'),(1,'东')]:
        s.add('wall',txt+'护壁',(sign*5.2,0,-.6),(2.4,15,9.6),'内缘 X±4，北端承拱')
        s.add('light',txt+'照路灯',(sign*6.95,-6,1),(.52,.6,2.6),'设于侧台，退开车道')
        s.pad(txt+'巡关侧坪',sign*7.7,-2,2.6,11,0,.5,'洞外侧坪，南端收于岩背')
    s.add('beam','北口券额',(0,0,8.48),(16,15,1.8),'北端铺面升 425 mm，口净高不减八')
    s.add('boundary','北口相机止面',(0,0,0),(8,2,8),'由暗入明，洞外无入顶攀路')
    s = make('ROOT','I35 南岸支路上接枝梢','枝尖承人，北岸、海泉与木栈均不接入。建木根部及跨海段归外域。')
    start,end = road('TREE')[1:]
    s.strip('timber','顺枝引板',start,end,4,.36,'沿 TREE 升 3 m，顺枝开凿，末端标高 +8',
            '引板',absolute=True)
    s.pad('枝头承口',0,-33,7,6,-4,.45,'接板至 +8，向南起步','承口',kind='timber')
    s.add('stair','借枝凿阶',(0,-26,-4),(4,8,4),'25 级，每级 160×320 mm。仅接上层枝背','枝阶')
    s.pad('枝背驻足台',0,-17,8,10,0,.6,'顶 +12，南缘不可下至树根','驻足',kind='timber')
    s.add('plant','横生主枝',(0,0,-6),(10,48,5.4),'顺树纹凿去登台段，下缘仅作实体碰撞','主枝')
    s.add('plant','东上斜枝',(15,18,-3),(42,6,24),'向外域抬升，切视保影。无可走碰撞','侧枝',yaw=35)
    s.add('boundary','外域交接限镜',(0,-11,0),(12,.4,5),'步道止于站台。无向东崖岩棚导航')


def north_sites(sites):
    def make(k,*args):
        s=Site(k,*args)
        sites[s.key]=s
        return s
    s=make('BI','墙东隔干沟，南开避车坪','壁水貐护卷。石柜架高，秘府不置明火。门外留二米过渡，不在车路排队。')
    hall(s,'秘府',0,0,30,11,bays=5,door=3.2,height=10,windows=False)
    for i in range(5):
        x=(i-2)*5.35
        s.add('case',f'隔火石柜{i+1}',(x,-2.9,0),(3.5,1.18,2.85),
              '石脚架空 240 mm，柜后通风，南向开扉','石柜' if i==0 else '')
    s.add('table','总目案',(-7,1,0),(3.8,1.2,.96),'壁水貐点卷，入门后向西','总目案')
    s.add('rack','晾卷架',(8,1,0),(4.6,1.26,2.1),'阴干，东墙不辟向火作的门','晾卷')
    s.add('seal','护卷水幕符座',(-3.72,3.65,0),(.6,.44,1.6),'在门旁护卷，不接斗渠')
    s.pad('南门过渡板',0,6.5,3,2,0,.28,'接至避车坪北沿，车动时人停',scope='cart')
    s.add('rock','隔火干沟东崖',(32.5,29,-5),(2,11,5),'下切五米，仅在沟头北侧过车',
          '隔火干沟',scope='cart')
    s=make('BAY','坪北停满车，坪南下空车','壁水貐门前放行。两弯与工场西口间只准一车。')
    s.pad('避车坪石面',0,0,52,11,0,.48,'本地北边对应旧图 y=23，轮轴停 80,26.4',kind='yard')
    s.pad('北泊位刻线',0,-2.1,11,.1,0,.012,'仅刻线，不能以轮挡凸入扫掠',kind='yard')
    s=make('SHI','沟西隔火，东棚直出长木','室火猪掌开料。沟侧只码石，向北横移卸料，回转期间不再放车。')
    hall(s,'营造棚',0,0,18,10,height=10.8,bays=1,open_shed=True)
    s.add('table','开料长案',(-1,-1,0),(7.2,1.34,.92),'东西向锯木。案东端不出棚','开料长案')
    s.add('rack','锯凿架',(5,2.4,0),(4.3,.68,2.1),'向南出料，工具靠东侧','锯凿')
    s.add('rock','临沟石料垛',(-6,1,0),(2.1,3,1.4),'西侧限石材','石料')
    s.pad('卸料台',-1,8.5,12,3,.92,.92,'旧坐标 127,24 至 139,27。南缘不越车道','卸料台',scope='cart')
    s.pad('出棚移料板',-1,6,3,2,.92,.25,'板宽三米，方木居中横置。与台北沿齐平',kind='timber',scope='cart')
    s=make('YARD','西口净六，东缘下车换驮','室火猪止车于坪。先右转让出回转心，再左转原路返程。')
    s.pad('南坪耐压面',0,0,38,30,0,.6,'南坪只回空车，不放长料和驮架',kind='yard')
    for i,box in enumerate(NORTH['walls_m'][2:4]):
        a,b,c,d=box
        x,y,_=NORTH['origin_m']
        s.add('wall',('北' if not i else '南')+'口石垛',(x+(a+c)/2,y+(b+d)/2,z('I36')),
              (c-a,d-b,3.6),'保留原车驾碰撞边，内缘相距 6 m',scope='cart',absolute=True)
    s.add('rack','解载驮架',(21,6,0),(2.2,3.6,1.8),'东缘外卸为驮包，坪内留空','换驮架',scope='cart')
    # 离坪即收阶，模型仅占驮道，不能延伸空车碰撞。
    a,b=road('PACK')[:2]
    s.strip('stair','东缘首驮阶',a,b,2.4,.18,'沿 I36 后折线按 8 级等分，踏高 169 mm',
            absolute=True,scope='cart')

    s=make('WEI','驮道不断，人阶独登','危月燕由南阶上楼。北窗察北海，东南望窗只指向低鞍和北墙。')
    hall(s,'望楼下层',0,0,32,24,bays=5,height=8.8,windows=True,door=4)
    # 下层以楼板收顶，取消重复屋盖。楼心为实体台座，顶部为值望层。
    s.parts.pop()
    s.pad('南阶上落脚',0,13.75,7,3.5,0,.38,'上接 +78，下接驮道人阶')
    for x in (-12.17,-5.23):
        s.add('beam','井口边枋 '+fmt(x),(x,0,4.90),(.34,12,.18),'沿井边齐板底，置于井外',group='SLAB',rule='FloorMask')
    s.add('stair','楼内双跑梯',(-9,0,0),(4.8,12,5.6),'两跑各 16 级 175×320，北返南上。井内其余长度留作平台','登楼梯')
    s.add('table','风向抄录案',(8,-3,0),(5,1.2,1),'风向牌归案','记风')
    s.pad('上层东楼面',4.8,0,20.4,23.2,5.6,.52,'西侧避开楼梯井',kind='slab',level=2)
    s.pad('上层西楼面',-13.5,0,3,23.2,5.6,.52,'同层环望廊',kind='slab',level=2)
    for sign in (-1,1):
        s.pad(('北' if sign<0 else '南')+'楼梯平台',-8.7,sign*8.8,6.6,5.6,5.6,.52,
              '与楼面同高，连通两侧',kind='slab',level=2)
    for side,tag in [(-1,'北'),(1,'南')]:
        s.add('wall',tag+'望窗矮槛',(0,side*(10.8-.2*side),5.6),(28,.36,1.05),
              '沿望廊设低槛，托窗下沿',level=2,rule='Cutout')
        s.add('fence',('西' if side<0 else '东')+'临崖横栏',(side*14,0,5.6),(20,.18,1.3),
              '连两侧角柱，望廊端部禁越',yaw=90,level=2)
    s.add('window','北海望窗',(0,-11,6.65),(9,.36,3.3),'望向北海，窗下实墙', '北窗',level=2)
    s.add('window','东南望窗',(10,10.6,6.65),(7,.36,3.3),'指向低鞍上的墙影','东南窗',level=2)
    for x in (-14,14):
        for y in (-10,10):
            s.add('post',f'上层望柱 {x}/{y}',(x,y,5.6),(.65,.65,4.9),'临栏顶托望檐',level=2)
    s.add('beam','上层望梁',(0,0,10.5),(30,.6,.55),'上层净 4.9 m',level=2)
    s.add('roof','双层望檐',(0,0,11.05),(36,27,6.65),'切顶保影，不遮双窗',level=2)
    s.add('metal','候风竿',(0,0,17.7),(.34,.34,6.3),'最高 +102 m，屋脊分件',level=2,group='ROOF',rule='RoofShadow')
    s.connect('人行阶',*road('TOWER'),2.4,'驮道止于阶下分岔，向东续行')

    s=make('XU','祭场居北，南脊抵墙','虚日鼠用北台。队伍在南阶下过低鞍，送水向西上行至高位储瓮。')
    s.pad('祭场石面',0,0,100,70,0,.48,'南边开阶，北石壁止步',kind='yard')
    s.add('rock','背靠岩屏',(0,-30,0),(92,8,8.5),'北崖不可翻','岩屏')
    s.pad('祀日方台',0,-5,34,25,1.2,1.2,'低坛，南侧八级','祭坛')
    s.add('stair','坛前祀阶',(0,8.78,0),(12,2.56,1.2),'八级 150×320，北上')
    s.add('table','牲礼祭案',(0,-11,1.2),(7,1.2,1.05),'向南行礼','祭案')
    for i in range(3):
        s.add('vessel',f'贮水瓮{i+1}',(32+i*5,15,0),(2,2,2.3),'东坳驮水补给，未接高渠', '储瓮' if i==1 else '')
    s.add('drum','祭场立鼓',(-30,-4,0),(3,3,4),'临西侧停列线','立鼓')
    s.connect('祭场南阶',road('PACK')[7],[0,-1001,86],10,'高差四米，分四段各六级，歇脚设平台')
    s.add('stop','北墙前实心止石',(0,-900.25,z('I56')),(9,.5,2.1),
          'I56 接墙脚。挡石占本区末段，绝无墙洞，界外测点不生成道路',absolute=True,scope='wall')

    s=make('NV','北机南帛，东院净污分池','女土蝠在北排向阳安机。东墙外沉沙，东南封池收洗水。南门只接驮架。')
    s.pad('织院院坪',0,0,82,64,0,.4,'院南接 WEAVE 支路，水院单独下沉',kind='yard')
    hall(s,'机房',-9,-17,58,22,bays=7,door=4.2,height=10.4,label='北排机房')
    for i in range(6):
        x=-32+i*9
        s.add('loom',f'投梭织机{i+1}',(x,-21,0),(3.4,4,2.65),'机面朝南，机脚独立垫木')
    s.pad('展帛石埕',-12,10,48,24,0,.28,'朝南敞晒，到水院沿东侧走','展帛场')
    for i in range(3):
        s.add('rack',f'绷帛架{i+1}',(-29+i*14,8,0),(.8,15,1.7),'沿南北张帛，横撑离地')
    for key,nm in [('GIRL','沉沙池'),('WEAVE','濯纱池')]:
        node=nodes[key]
        s.add('water',nm,(*pt(key)[:2],node['bed_m']),
              (node['width_m'],node['width_m'],node['flood_m']-node['bed_m']+.9),
              f'{key} 按水面定位。池底 {fmt(node["bed_m"])} m，进水断接',nm,absolute=True,
              scope='water' if key=='GIRL' else 'main')
    s.add('channel','洗水落沟',(35,9,-1.5),(.68,11,1.6),'池侧闸底 +71.60，向南至 +70.50，跌至封池，池满停洗','落沟')
    s.add('earth','独立污水池',(35,19,-3.2),(8,9,3.6),'底 +68.8，满 +70.0，沿 +72.4。无常流出口，停洗后清运','污水池')
    s.add('stop','隔污实堤',(28,11,-.4),(.8,28,1.6),'水院与展帛埕分隔，北端留入口')
    s.add('wall','东水院北段墙',(41,-19,0),(.48,20,3.5),'南端止在进水管北侧，墙外为沉沙池',scope='water')
    s.add('water','路边汲水槽',(319,-977,69.5),(6,2.4,2.4),
          '净管另取，运往虚宿须驮运。无向高处自流管','汲水槽',absolute=True,scope='water')
    tap=tc.nearest((319,-977),pt('GIRL'),pt('OX'))
    s.strip('pipe','汲水短管',(*tap[:2],tap[2]-.4),(319,-978.2,71.7),.22,.22,
            '西渠独立短分管，汲水槽不接洗水',absolute=True,scope='water')
    s.connect('进驮门',*road('WEAVE'),2.4,'驮架南进，不走水院')
    s=make('NIU','上段牧草，下栏就饮','牛金牛收畜于南门。上草带与栏内饮槽同在渠南，侧管向南落水。')
    s.pad('上坡留草',0,-5.25,191,7.5,.5,.50,'主渠南侧留草，牲畜不穿渠','上草坡',kind='field')
    s.pad('下栏缓坡',-2,22,194,46,0,3,'北高南低至 +72，粗面防滑','下栏',kind='field')
    s.corral('牧坡围',-2,17.5,194,55,'南',6,zz=-.1,height=1.7)
    s.add('water','饮槽',(*pt('OX_USE')[:2],nodes['OX_USE']['bed_m']),(8,2,1.8),
          'OX_USE 北侧接侧管，槽前南面就饮','饮槽',absolute=True)
    s.add('pipe','牛饮侧管',(445,-1033.5,76.6),(.36,29,.76),'管底 +77 至 +76.6，口底高于槽汛水 100 mm，主渠不入栏',
          '侧管',absolute=True)
    s.add('metal','分槽闸芯',pt('OX'),(.54,.9,1.3),'向南启闭，主渠仍西供',absolute=True)
    s.add('fence','分栏东挡',(36,19,-.4),(.24,31,1.9),'栏间两端可回牧')
    s.add('rack','冬草槽',(65,27,-1),(21,2.8,1.5),'离水口分食','冬草')
    s.add('rack','清蹄木架',(-59,30,-1.5),(7,2,1.9),'靠南栏，不压主门','清蹄')
    s.connect('入栏',*road('OX'),2.4,'先到下栏，北饮不跨主渠')
    s=make('DOU','西岸出闸，东肩溢洪','斗木獬从坝脚登至巡坪，再折上西肩。溢口以下无人，石沟转向东崖。')
    s.add('water','库底岩盆',(0,0,-15),(128,128,16),'按直径 128 m 放圆岸，底 +71，汛 +87','斗库')
    # 将背水侧三米拆开。巡坪向坝内让出实位，不覆盖末段巡坝阶。
    s.add('wall','坝心砌体',(0,56.5,-17),(92,9,20),'谷南收口，基脚 +69，顶 +89。临水九米实心到底','主坝')
    for name,u,v,hh in [('坝背西翼',-46,-20.5,20),('坝背东翼',1.5,46,20),
                        ('登顶阶基',-20.5,-4.5,15),('巡坪实基',-4.5,1.5,14.4)]:
        s.add('wall',name,((u+v)/2,62.5,-17),(v-u,3,hh),'坝背三米分块，踏口齐巡坪，不作暗洞')
    s.pad('巡坝落坪',-1.5,62.5,6,3,-2,.6,'接 CLIFF 末点 +84，西折登顶','巡坪',scope='water')
    s.add('stair','西坝肩登顶阶',(-12.5,62.5,-2),(16,3,5),'西上 32 级，踏高 156 与 157 按 3 比 1 交替，踏宽 500',
          '登顶',scope='water')
    s.strip('stair','巡坝石阶',*road('CLIFF')[1:],2.4,.38,
            '坝脚先北行五米，100 级 150×400，上达 +84。无车辙',absolute=True,scope='water')
    s.add('metal','西闸升板',(*pt('SLUICE')[:2],nodes['SLUICE']['bed_m']),(.44,4,4.2),'落板态。升程 3.60，开时板底 +84.60。西出水面 +83，独立启闭','西闸',absolute=True,scope='water')
    for i in (-1,1):
        s.add('wall',('南' if i>0 else '北')+'闸墩',(674,-1062+i*2.55,80),(5,1.1,9),
              '闸墩内净四米，闸槽嵌壁',absolute=True,scope='water')
    s.add('metal','闸顶绞梁',(674,-1062,89),(.7,7.4,.4),'起板用绞梁，梁下 +89，开板顶余 200 mm',absolute=True,scope='water')
    s.add('metal','吊闸丝杆',(674,-1062,85.2),(.15,.15,6.8),'穿绞梁轴套，随板上提',absolute=True,scope='water')
    s.add('seal','控水符印座',(674,-1058,87),(.86,.86,1.1),'西闸操作，巡视不走溢口',absolute=True,scope='water')
    s.pad('东肩堰顶',*pt('SPILL7')[:2],4,10,nodes['SPILL7']['bed_m'],5.4,'常态越堰，降至 +85.4 即断流','东溢堰',absolute=True,scope='water')
    for i in (-1,1):
        s.add('wall',('北' if i<0 else '南')+'溢口壁',(820,-1068+i*5.55,80),(4,1.1,9),
              '岩肩收口至十米，顶齐坝顶',absolute=True,scope='water')
    s.add('stop','坝脚禁车石',(751,-963,69),(.8,6,1.1),'驮道止于 I26，石阶仅供巡坝','断止',absolute=True,scope='water')


def west_sites(sites):
    def make(k,*args):
        s=Site(k,*args)
        sites[s.key]=s
        return s
    s=make('KUI','西南金阙旁，背崖设哨','奎木狼守崖。门面朝东出岗，沿刻崖外缘回西磴。双阙属 TG-D。')
    s.add('rock','奎崖石屏',(-16,-1,0),(12,42,15),'崖背限镜，东面錾刻','石刻崖')
    for i in range(4):
        s.add('wall',f'錾文石面{i+1}',(-9.8,-16+i*10,1),(.4,7.5,8.6),'东向刻面，浅凿 80 mm')
    hall(s,'守关哨亭',9,-5,19,16,side='东',bays=3,height=10.4,label='奎哨')
    s.add('rack','钢刀架',(5,-7,0),(.75,2.4,2),'西壁立刀，东门放空')
    s.add('table','巡牌台',(10,-2,0),(3,1,1),'可见金阶山口')
    s.pad('望阙脚台',9,14,23,8,.3,.3,'北接哨亭，东望西南金阙','望阙')
    s.connect('刻崖岔',pt('I24'),[-1113,-798,42],3,'由山口上段转入')
    s=make('LOU','祭牲独圈，东门接腰道','娄金狗从东门迎牲。郊祀待选栏和山口驿马草场隔着山肩。')
    s.pad('牧草坪',0,0,116,108,0,4.2,'按外栏折线裁东南角。东口 +47.5，入内缓升 +51',kind='field')
    # 外栏东南角沿弯下的腰道内退，东门两垛净六米。
    for i,(a,b) in enumerate(pairs([(55,3),(35,53.8),(-58,53.8),(-58,-53.8),(55,-53.8),(55,-3)])):
        s.strip('fence','祭牧外栏'+str(i+1),(*a,0),(*b,0),.16,1.68,'栏脚随坪面走，东南收边避腰道')
    for i in range(2):
        y=-26+52*i
        s.corral(f'祭牲分圈{i+1}',-24,y,58,44,'东',4)
        s.add('rack',f'分圈草架{i+1}',(-44,y,0),(3,21,1.2),'靠西添草','供草')
        s.add('water',f'净水砵{i+1}',(-14,y+10,0),(6,2,.82),'人工换水，独立槽','净水')
    hall(s,'择牲棚',32,-27,34,24,bays=5,open_shed=True,label='择牲棚')
    s.add('table','验牲案',(27,-29,0),(4,1,1),'郊祀拣选，避东门通道')
    s.add('rack','束缰架',(39,24,0),(7,1.5,1.5),'东南等候','束缰')
    s.connect('东口',road('RIDGE_W')[2],[-1087,-565,47.5],4,'进门后沿内坡升至草坪')
    s=make('WEI3','仓房居西，晒场朝东','胃土雉由东口核粮。军粮向南走腰道，入市粮沿仓道东下西渡。')
    s.pad('仓前晒场',31,0,50,72,0,.45,'留中轴运粮，东西晒区分开','东晒场',kind='yard')
    hall(s,'西仓',-27,0,56,66,base=1.2,height=12.8,bays=7,door=5,side='东',depth=7)
    # 架空层，不将上层可走面设为可穿透。
    s.parts[1].row.update(material_group='双层榫接仓板',note='板厚 320，底离地 880 mm，板面 +29.20。梁间通风')
    for i in range(6):
        y=-27.5+i*11
        for j in range(6):
            s.add('foot',f'通风石墩 {i+1}-{j+1}',(-51+j*9.6,y,0),(1.1,1.1,.88),
                  '托板至架空层底，顺坡排湿',scope='under')
    for i in range(3):
        for j in range(2):
            s.add('case',f'干谷仓格{i+1}-{j+1}',(-45+i*17,-17+j*34,1.2),(11,17,3.7),
                  '榫板隔仓，底垫竹箅。朝向中央运粮道',f'谷仓 {i*2+j+1}',material='楠木竹箅')
    s.add('seal','镇仓防潮土符',(-2.1,-6,2.4),(.32,1.1,1.6),'面向入仓东门，低位检视','镇仓土符')
    s.add('table','五谷总账案',(-11,6,1.2),(5,1.25,.96),'记收发，移出门扇范围','总账')
    s.add('stair','仓口台阶',(2.92,0,0),(3.84,5,1.2),'八级 150×480，军粮用肩担','上仓')
    for i in (-1,1):
        s.pad(('北' if i<0 else '南')+'摊谷竹席',31,21*i,36,20,.04,.04,
              '展晒止于中道外缘','摊谷',kind='grass')
    s.add('table','斗量发粮案',(48,-6,0),(5,1.2,1.1),'东门内偏北，主道净宽六米','发粮')
    s.connect('下仓道',road('GRAIN')[1],road('GRAIN')[0],6,'东门平接腰道，再下 I21')
    s=make('MAO','转坡分巡，正路从亭东过','昴日星官面东察晨。西坡下猎场，运粮仍沿东线。')
    hall(s,'关亭',-3,-1,33,24,bays=5,open_shed=True,height=11,label='转坡亭')
    s.add('metal','司晨铜表',(-10,1,0),(.72,.72,3.6),'立影面留空','司晨表')
    s.add('table','巡检案',(2,-6,0),(4,1,.96),'离开东向过亭步带','巡检')
    s.pad('东向看坪',19,0,10,24,0,.4,'不堵山腰运粮主路','看坪')
    s.add('rock','转坡界石',(-22,11,0),(4,3,2.2),'西下猎场时辨别去向','西下')
    s.connect('东线',road('RIDGE_W')[8],[-1110,121,42],4,'腰道西折到亭')
    s=make('BI2','林洼围猎，东出石梁','毕月乌用西洼。东侧腰道留给军粮，不把围猎驱赶线布到路上。')
    s.pad('林洼草地',0,0,90,120,0,.38,'北高南低，浅洼留草',kind='field')
    hall(s,'猎棚',17,-40,36,18,bays=5,open_shed=True,label='猎棚')
    s.add('rack','解弓架',(10,-39,0),(4,.76,1.8),'猎棚靠北收器')
    s.add('fence','止驱篱',(34,21,0),(.2,53,2.2),'到篱停止，外侧行粮','止驱')
    for i in range(7):
        s.add('plant',f'古松{i+1}',(-34+(i%3)*7,-46+i*15,0),(7,7,8.5),'贴洼西缘，冠下不布主路')
    s.add('rock','石梁北根',(0,54,0),(72,9,5.4),'石梁向南延伸至觜宿','石梁')
    s.add('timber','辨迹下台',(1,12,0),(7,5,1.2),'供巡猎暂驻','辨迹')
    s.connect('猎场口',road('RIDGE_W')[9],[-1148,322,41],3,'沿西侧支坡入林洼')
    s=make('ZI','东口入隙，运粮东绕','觜火猴看守裂隙。两壁向西收口，最深处封岩，无穿山出口。')
    for sign in (-1,1):
        s.add('rock',('北' if sign<0 else '南')+'隙壁',(-1,sign*13,0),(52,20,10.4),
              '相向壁脚净距六米，顶部不抠穿','石梁')
    s.add('rock','隙顶盖岩',(-.58,0,9),(51.84,6,1.4),'石梁顶封实，近侧按限镜收边，底净九米',group='ROOF',scope='cap')
    s.add('stop','西端封岩',(-24,0,0),(5,6,9),'崖背封实，无暗门','封岩')
    s.pad('隙底踏面',3.5,0,50,4,0,.18,'东入西止，保留折返')
    s.add('light','警隙壁灯',(12,-2.72,2.3),(.6,.48,.86),'凹龛置灯')
    s.add('rack','登隙绳架',(19,2.48,0),(3,.74,1.8),'留在隙内，不伸入运粮道')
    s.connect('入隙',road('RIDGE_W')[10],[-1088,522,45],3,'正路东绕')
    s=make('SHEN','营门东开，门外接粮','参水猿在门外点验。运粮从北坡来，绕营南下越鞍到井宿。')
    s.pad('操练营坪',0,0,100,86,0,.45,'中列空坪，北住南储',kind='yard')
    s.corral('营垣',0,0,100,86,'东',8,height=4.6,kind='wall')
    for i in (-1,1):
        hall(s,'北营' if i<0 else '南营',-5,26*i,73,22,bays=9,door=4,side='南' if i<0 else '北',
             height=10,label='营舍' if i<0 else '军粮库')
        for j in range(5):
            s.add('rack' if i<0 else 'case',('兵械架' if i<0 else '粮格')+str(j+1),
                  (-34+j*14,i*30,0),(7,2.6,2.8),'不得侵入操练中庭')
    s.add('drum','营鼓',(-34,2,0),(3,3,3.4),'向东发令','营鼓')
    s.add('table','营外接粮案',(51.2,-6,0),(1.25,4.5,1.05),'东门外偏北，避开山腰道','接粮',scope='approach')
    for sign in (-1,1):
        s.add('post',('南' if sign>0 else '北')+'营门承柱',(49.5,4.56*sign,0),(1,1.12,5.2),
              '嵌入东营垣，垛内缘定净八米',rule='Solid')
    s.add('metal','东门过梁',(49.5,0,5.2),(1,11,.8),'营口净八，横梁离地 5200')
    s.connect('东门',road('RIDGE_W')[11],[-1069,722,54],4,'门外向南接 I27')


def east_sites(sites):
    def make(k,*args):
        s=Site(k,*args)
        sites[s.key]=s
        return s
    s=make('JI','北沿临峡，南沿卸谷','箕水豹从南面接草谷。扬净后从西南角出，北坎不设桥头。')
    s.pad('扬场夯面',0,0,96,70,0,.6,'中部迎风，西南角出料',kind='yard')
    s.pad('峡南石梁',0,-53,96,14,10,14,'岩脊顶 +66，北侧拦水，南侧落向扬场断坎。无下峡蹬道',kind='rock',scope='bank')
    s.add('stop','北沿断坎',(0,-32,-4),(94,5,5.3),'外侧直落峡岸，禁止桥桩与暗渡','临峡石坎')
    for i in range(3):
        s.pad(f'扬谷席{i+1}',-27+i*27,-8,21,29,.04,.04,'风道两侧留净带',f'扬谷 {i+1}',kind='grass')
    s.add('rack','扬箕架',(-39,12,0),(4,9,1.8),'靠西成排收箕','收箕')
    hall(s,'南卸棚',14,22,48,16,bays=7,open_shed=True,label='南卸草谷')
    s.add('table','验草案',(25,22,0),(4,1.2,1.1),'散草不占西南下坡面')
    s.connect('草谷下送',road('LOWLAND')[1],road('LOWLAND')[2],3,'西南卸口接西腰道')
    s=make('WEI2','支径东上，长岭向南探出','尾火虎从西腰道登脊。长岭南端与烽台隔坡相望。')
    s.add('rock','长岭东脊',(28,-3,-2),(23,45,12),'外坡禁穿，脊西成径','脊石')
    s.pad('登脊石带',-9,0,70,5,0,.42,'西入，至岩前分南北')
    hall(s,'巡岭棚',-14,-14,28,15,bays=5,open_shed=True,label='巡岭棚')
    s.add('rack','警旗靠架',(-23,-12,0),(3.2,.8,2.4),'风背储旗')
    s.add('metal','南端信柱',(4,16,0),(.6,.6,7.2),'望心宿，非升降机位','信柱')
    s.add('fence','南崖栏',(0,24,0),(57,.2,1.25),'临壁止步')
    s.connect('登脊',*road('TAIL'),3,'西腰另行草谷')
    s=make('XIN','山嘴起台，烽火在露台','心月狐从西入台基，哨室看守南侧火梯。草谷顺西坡绕开。')
    s.pad('烽台墩身',4,-4,32,25,6,6,'石心上收，顶层露天，西侧起步','上台')
    s.add('stair','登烽石梯',(-18,-4,0),(12,4,6),'西上 40 级 150×300 mm','登烽')
    s.add('hearth','烽火灶台',(8,-4,6),(7,7,2.4),'四面进风，火膛居中，烟向上散','烽火灶')
    s.add('case','引火石匣',(-3,-10,6),(4,2,1.2),'隔开火塘，干料单放','引火')
    s.add('metal','识烽竿',(14,3,6),(.62,.62,12.4),'顶 +64.4 m，分组切视')
    hall(s,'守卒哨室',-13,12,18,12,bays=3,side='西',height=8.8,label='守卒哨室')
    s.add('table','当班案',(-9,14,0),(3.2,1,1),'正对登台支径')
    s.connect('登台',*road('HEART'),3,'只接台基，西线不停')
    s=make('FANG','近山东育驹，西坡分批轮牧','房日兔把轮换马引向西口。育驹在坡上，草谷在交马坪北卸。')
    s.pad('轮牧西坡',-31,0,89,168,0,2,'西口 +16，入坡升到 +18，北南轮休','轮牧坡',kind='field')
    for i in (-1,1):
        y=i*40
        s.corral(('北' if i<0 else '南')+'轮牧',-30,y,83,74,'西',10 if i<0 else 9,gap_shift=4 if i<0 else 0)
        s.add('rack',('北' if i<0 else '南')+'饲槽',(-47,y+19,0),(20,2.8,1.3),'马首留向圈内','草槽')
        s.add('water',('北' if i<0 else '南')+'饮槽',(-3,y-17,0),(12,3,1),'封槽就地供饮，人工换水','饮水')
    for i in range(3):
        y=i*52-52
        s.corral(f'育驹圈{i+1}',47,y,50,46,'西',5,height=1.8)
        s.pad(f'幼驹卧地{i+1}',42,y,30,28,.12,.3,'软土覆草，赶马口朝西',f'育驹 {i+1}',kind='field')
        s.add('fence',f'母驹分栏{i+1}',(56,y,0),(.25,31,1.5),'端部留空，母驹可回转')
    s.pad('西口踏坪',-75,-36,6,10,-2,.36,'承 HORSE 末端 +16，进入围栏前转向偏北四米','西口')
    s.strip('path','轮牧引坡',(-72,-36,-2),(-52,-40,0),6,.36,'口内前引至北栏，取直线宽 6 m，绕开两槽。其余各批沿西侧栏外通行')
    s.add('metal','天驷牧哨架',(-73,-26,-1.5),(.48,.64,1.7),'引马口侧，不占放马线')
    s.connect('西口',pt('I44'),road('HORSE')[-1],8,'先到交马坪，再下东路')
    s=make('HAND','卸草在北，交缰在南','房日兔与造父星君在坪侧核交。马队分批走东路，未轮到者留在牧栏。')
    s.pad('交马坪地面',0,0,64,54,0,.5,'坪心保留原坡向，石缝咬蹄不设台阶',kind='yard')
    # 草谷棚在北界外，地标 +2 仅框定坪面。
    s.pad('草谷卸台',-10,-34,20,10,.9,.9,'草谷自西北入棚，坪内不堆料','北卸草谷',scope='approach')
    s.add('roof','草谷卸棚',(-10,-34,5.8),(22,12,2.4),'台上净 4.9 m，独立切顶','卸棚',scope='approach')
    for i in (-1,1):
        for j in (-1,1):
            s.add('post',f'卸棚柱 {i}/{j}',(-10+i*8,-34+j*4,.9),(.46,.46,4.9),
                  '台边落柱，避开驮运西路',scope='approach')
    s.add('table','轮牧核籍案',(-14,16,0),(5,1.1,1.04),'在南侧下风处，交接凭籍','核籍')
    s.add('fence','交缰横木',(-15,22,0),(21,.28,1.4),'交缰时停马，路中禁拴','交缰')
    for i in range(3):
        s.add('fence',f'待交短隔栏{i+1}',(17+i*5,-16,0),(.21,12,1.48),'未放一批留栏，西口放行')
    s.add('rack','备用辔架',(26,-23,0),(4,1,1.8),'南北交通分离')
    s=make('DI','西缘随山道，台基东止','氐土貉守西口。自台外折向东南，过天河岩盖后再登亢宿。')
    s.pad('古台石基',0,0,86,66,0,2.4,'西沿接支路，中央上台','氐台')
    s.pad('台中露座',4,-4,46,35,1.2,1.2,'石面铺装，向西下阶','露座')
    s.add('stair','台西踏步',(-20.6,-4,0),(3.2,7,1.2),'八级 150×400，上抵露座')
    for x in (-12,20):
        for y in (-14,6):
            s.add('foot',f'残柱基 {x}/{y}',(x,y,1.2),(2,2,1.6),'古基石础，中央不立高屏')
    s.add('rock','镇台界石',(33,18,0),(6,3,4.1),'刻山道走向，不作下潜入口','界石')
    s.connect('上台',*road('STAGE'),3,'西巡道东出')
    s=make('KANG','两壁夹风，外缘止步','亢金龙东望高崖。回西口才可沿内坡南行，风口向海不下栈。')
    for i in (-1,1):
        s.add('rock',('北' if i<0 else '南')+'风壁',(1,i*15,0),(62,11,13.6),'夹口通风，后壁限镜','风壁')
    s.pad('风道晒石',0,0,66,11,0,.4,'缺口向东，西口接 PASS_E')
    s.add('metal','候风铜旌',(18,-5,0),(.46,.46,6.6),'哨位北侧，风口无遮','风旌')
    s.add('fence','临海止栏',(31,0,0),(.36,19,1.46),'东崖只望，封下坡面','东崖')
    s.add('rock','亢金龙哨位',(13,1,0),(5,4,.42),'西侧上台，两级踏实','哨位')
    s.add('stair','上哨二踏', (9.8,1,0),(1.4,3,.42),'从西上哨位，二级 210 × 700')
    s.add('rack','值守挂架',(-6,7,0),(4,.8,2.1),'南壁内收')
    s.connect('西口',*road('PASS_E'),3,'风口支路向东爬升')
    s=make('JIAO','崖背受锚，海侧起栏','角木蛟守崖腰。沿木栈南出 I29，绕崖嘴下 I28。上肩哨位高于栈面。')
    sx,sy=offset(s.key,board_point(57,-13.1))[:2]
    s.pad('岩肩值守台',sx,sy,9,19,0,.8,'+39 岩肩，与登肩南跑沿同一法向收边','守栈台',yaw=degrees(AZ)-90)
    s.add('rack','天关令符架',(-17,-5,0),(3,.72,1.6),'岩肩发令，不借建木','令架')
    s.add('boundary','西崖后界',(-23.4,0,-12),(1.2,119,22),'挡镜头，禁过崖背')
    for i in range(BAYS+1):
        t=i*PITCH
        ang=degrees(AZ)-90
        def member(typ,name,x,dz,size,txt,turn=0.,at_s=t,mode='board'):
            s.add(typ,f'{name} {i:02}',board_point(at_s,x,dz),size,txt,absolute=True,
                  yaw=ang+turn,scope=mode)
        member('timber','穿崖横梁',-.7,-.86,(5.8,.34,.58),'内端入岩 1.4 m，外端承纵枋。横距按栈轴法向')
        member('post','岩面承柱',-2.36,-3.98,(.32,.42,3.12),'崖侧竖承，柱脚抵下石窝')
        member('timber','三角撑',-.22,-3.86,(4.04,.30,3.0),'斜木包络，节点高差 3 m，木料截面 300×340')
        for j, dz in enumerate((-.52,-3.52)):
            for k, side in enumerate((-1,1)):
                member('anchor',f'第{j+1}排岩锚{k+1}',-3.0,dz-.026,(2.0,.052,.052),
                       '杆径 52，岩内 1800，端头靠垫板。上排抗拔，下排限滑',at_s=t+side*.22)
                member('metal',f'第{j+1}排垫板{k+1}',-2.179,dz-.16,(.042,.28,.32),
                       '厚 42，贴岩面承压。中心随锚孔放样',at_s=t+side*.22)
                member('metal',f'第{j+1}排锁帽{k+1}',-2.113,dz-.06,(.09,.12,.12),
                       '紧固端外凸 90，宽 120，与垫板同轴',at_s=t+side*.22)
        for side in (-1,1):
            title='临海' if side>0 else '靠山'
            # 斜接 I29 时将内侧最后一柱按折角后移，避免矩形柱角侵占南段净带。
            post_s=t-CORNER_RETURN if i==BAYS and side<0 else t
            member('post',title+'栏柱',side*2.10,0,(.16,.16,1.3),
                   '内缘退让净带，末柱按 I29 斜交回收' if post_s!=t else '内缘退让净带 20 mm，栏柱距 4 m',
                   at_s=post_s)
        if i==BAYS:
            continue
        rise=PITCH*TILT
        member('timber','栈板铺段',0,-.16-rise/2,(4.4,PITCH,.16+rise),
               '顺坡剪切，实厚 160，缝口齐平。末端按 I29 斜交线裁接',at_s=t+PITCH/2)
        for side in (-1,1):
            title='临海' if side>0 else '靠山'
            member('timber',title+'纵枋',side*1.47,-.28-rise/2,(.32,PITCH,.12+rise),
                   '顺坡通长承板，端接横梁',at_s=t+PITCH/2)
            rail_l=PITCH-(CORNER_RETURN if i==BAYS-1 and side<0 else 0)
            gate=(i==14 and side<0)
            member('rail',title+('启闭护栏' if gate else '护栏'),side*2.10,1.12-rail_l*TILT/2,(.16,rail_l,.18+rail_l*TILT),
                   '向岩面上提后进入登台阶，不向栈心转' if gate else '内缘至轴 2020，净带 4000 另留安装缝',
                   at_s=t+rail_l/2)
            member('timber',title+'护栏中档',side*2.10,.58-rail_l*TILT/2,(.10,rail_l,.08+rail_l*TILT),
                   '随提栏一同上收' if gate else '中心离地 620，端部接栏柱',at_s=t+rail_l/2)
    def stair_box(name,typ,trans,run,span,length,z0,z1,note):
        x,y,_=board_point(run,trans)
        s.add(typ,name,(x,y,z0),(span,length,z1-z0),note,absolute=True,
              yaw=degrees(AZ)-90,scope='approach')
    base=round(board_point(58)[2],3)
    stair_box('第十五跨落脚石','floor',-3.83,58,3.26,3,base-.24,base,'K58 靠山栏上提，原地转向北')
    stair_box('上肩北跑','stair',-4,53.62,2.8,5.76,base,36.28,'北上 18 级，踏宽 320，末端 +36.28')
    stair_box('折返石坪','floor',-5.6,49.24,6,3,36.04,36.28,'西转折向南，落坪不占锚孔')
    stair_box('上肩南跑','stair',-7.2,53.62,2.8,5.76,36.28,39,'南上 17 级 160×320，另留 320 齐平收口')
    stair_box('上肩平台','floor',-7.2,58,2.8,3,38.76,39,'与守栈台齐平，接缝处裁齐')
    s.add('floor','崖嘴斜交托石',(*pt('I29')[:2],z('I29')-.5),(5.6,5.6,.5),
          '按 I29 两侧边线裁成转角石，栈板压口、南段坡面同缝。不可拿方盒作导航面',
          absolute=True,scope='joint')


def build_sites():
    sites={}
    for f in (south_sites,gate_sites,north_sites,west_sites,east_sites):
        f(sites)
    need(set(sites)==set(SHEET)=={k for k,v in lm.items() if v['zone']==ZONE}
         and len(sites)==35 and sum(map(len,D['constellations'].values()))==28,
         '地标齐套',set(sites)^set(SHEET))
    # 以地标为父节点收录支路。主线由总控样条放样，这些段只接至相应院口。
    for s in sites.values():
        # 同一院落中每间屋单独切顶。院内摆件按所在屋面分栋，露天设备保留院组。
        for o in s.parts:
            if o.scope!='main' or '_01_B' in o.row['fade_group'] or o.kind in ('yard','field','floor','path'):
                continue
            for n,h in enumerate(s.halls,1):
                if (abs(o.local[0]-h.x)<h.l/2 and abs(o.local[1]-h.y)<h.w/2 and
                        o.local[2]<h.base+h.clear):
                    o.row['fade_group']=o.row['fade_group'].replace('_01_',f'_01_B{n:02}_',1)
                    break
        for title,a,b,width,note in s.access:
            need(any(a==offset(s.key,q) for name in ' '.join(ROUTES).split()
                     for q in part_route(name)), '院口断接', (s.key,a))
            kind='stair' if s.id in ('GUI','XU','WEI','XIN','WEI2','KANG','ZI') else 'path'
            s.strip(kind,title+'接段',a,b,width,.24,
                    f'局部 {xyz(a)} 至 {xyz(b)} m，随坡放样，厚 240 mm。'+note,scope='approach')
    return sites


# ------------------------ 工况和反例 ------------------------
def audit_objects(rows, sites):
    tc.check_objects(W, rows)
    need(len(rows)>=130 and {r['building'] for r in rows}==set(SHEET),'单件覆盖',len(rows))
    for r in rows:
        b=r['building']
        need(r['sheet']==SHEET[b] and r['arch_style']=='ROC' and
             r['id'].startswith('TG-F-'+b[2:]+'-') and
             re.fullmatch(lm[b]['fade_group']+r'_\d{2}_[A-Z0-9_]+',r['fade_group']),
             '片码归属',r['id'])
    for b,site in sites.items():
        for j in site.parts:
            need(all(inside_f(p) for p in j.polygon(False)) and
                 -90<=j.world[2] and j.world[2]+j.size[2]<=160, '分块越界', j.row['id'])
            if j.scope=='main':
                need(all(abs(x)<=site.l/2+.001 and abs(y)<=site.w/2+.001 for x,y in j.polygon())
                     and j.local[2]+j.size[2] <= site.h+.001,'包络', j.row['id'])
        need(len({o.row['fade_group'] for o in site.parts if o.kind=='roof'})>=len(site.halls),
             '串栋切顶',b)
        for h in site.halls:
            lo,hi=D['architecture']['ROC']['clear_m']
            need(lo<=h.clear<=hi and h.clear==site.meta.get('clear_m',h.clear) and
                 h.door>=2.8 and h.height>h.clear+.44 and
                 min(b-a for seq in (h.posts,h.depth) for a,b in pairs(seq))-.66>=2.8,
                 '柱网净空',(b,h))
            centers,axis=(h.depth,h.y) if h.side in '东西' else (h.posts,h.x)
            need(min(abs(c-axis) for c in centers)-.33>=h.door/2+.12,'门内无柱',h.name)
    return collections.Counter(a['sheet'] for a in rows)


def corridor_min(path, width, edges, water_half):
    return min(tc.clearance(a,b,c,d)-width/2-water_half for a,b in pairs(path) for c,d in edges)


def roads_guard(net, closed=False):
    """按实际中心线排除过峡、穿墙与上盖捷径，闭门时不允许从外围伪造通路。"""
    line = net['PACK']
    need(line[-1]==pt('I26') and net['CLIFF'][0]==line[-1],'坝脚断止',line[-1])
    need(net['A_STOP'][-1]==pt('I56') and
         all(max(p[1] for p in rr if abs(p[0])<100 and p[1]<-850)<=pt('I56')[1]
             for rr in net.values() if any(abs(p[0])<100 and p[1]<-850 for p in rr)),
         '北垣无门',net['A_STOP'])
    for name, rr in net.items():
        for a,b in pairs(rr):
            for m,n in pairs(['SPILL7','GORGE','LIP','WHITE']):
                margin = tc.clearance(a,b,pt(m),pt(n)) - max(nodes[m]['width_m'], nodes[n]['width_m'])/2
                need(margin > R.get(name,{'width_m':4})['width_m']/2, '峡上无桥', (name,a,b))
            if name not in ('PACK','CLIFF'):
                need(min(distance(pt('I26'),p) for p in (a,b))>EPS, '峡上无桥', name)
            if name!='TREE':
                need(tc.edge_box(a,b,W.rect('F_ROOT'))>0, '仅接枝梢', name)
    need(net['TREE']==[road('ARCH_S')[2],pt('I35'),road('TREE')[-1]],'仅接枝梢',net['TREE'])
    need(net['CROSS']==[pt('I32'),pt('I33'),pt('I34')] and net['SOUTH'][-2:]==[pt('I31'),pt('I32')]
         and pt('I33') in net['RIDGE_S'] and pt('F_XING')[0]<pt('I33')[0], '出关次序',net['CROSS'])
    # 两条路没有投影交点，先验扫出的整个路带；不得只拿相互无关的 Z 作差。
    ridge_gap=corridor_min(net['RIDGE_S'],R['RIDGE_S']['width_m'],pairs_list(net['SOUTH']),4.8)
    need(ridge_gap > 0, '洞岭分层', ridge_gap)
    west_gap = corridor_min(net['RIDGE_W'],R['RIDGE_W']['width_m'],[(pt('SOURCE'),pt('H01'))],
                            max(nodes[n]['width_m'] for n in ('SOURCE','H01'))/2)
    need(west_gap>0 and net['RIDGE_W'][4][0]<pt('SOURCE')[0], '石罅背坡',west_gap)
    # 只对本区建图。以 3D 端点判连通，锁门时移去含门心的边。
    edges=[(a,b) for seq in net.values() for a,b in pairs(seq)
           if not closed or pt('I31') not in (a,b)]
    graph=collections.defaultdict(set)
    for a,b in edges:
        graph[tuple(a)].add(tuple(b))
        graph[tuple(b)].add(tuple(a))
    def visit(k):
        todo=[tuple(pt(k))]
        seen=set()
        while todo:
            u=todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(graph[u]-seen)
        return seen
    upper=visit('I33')
    need(all(tuple(pt(k)) in upper for k in 'I27 I28 I29 I32 I34 I15 I16 I35 I52 I21 I17'.split()),
         '岭上通路','断路')
    need((tuple(pt('I30')) in upper) != closed, '闭关绕行',closed)
    need(tuple(pt('I26')) not in upper,'峡上无桥','坝脚误连东山')
    return ridge_gap,west_gap


def pairs_list(line):
    return list(pairs(line))


def water_guard(routes, wash, tide, state):
    """对实际有向水边做源到末端追踪，绝不把洗水倒接净水系统。"""
    net=collections.defaultdict(set)
    for k,edges in routes.items():
        for u,v in edges:
            net[u].add(v)
    def reach(start):
        todo,seen=[start],set()
        while todo:
            u=todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(net[u]-seen)
        return seen
    need(not reach('DOU')&reach('SOURCE') and not reachable_both(reach,'WELL','DOU','SOURCE'),
         '两海口隔离','存在共管')
    for a,b in wash:
        net[a].add(b)
    need(reach('WASTE')=={'WASTE','SUMP'} and not net['SUMP'] and not reach('WASTE')&reach('DOU'),
         '洗水回接',wash)
    need(net['FORK8']=={'PLANT','STONE'} and reach('WELL')=={'WELL','FORK8','PLANT','STONE'}
         and net['DOU']=={'SLUICE','SPILL7'} and net['OX']=={'GIRL','OX_USE'} and
         net['HEAD']=={'JET_N','JET_S'} and not net['WHITE'] and
         all(not net[n] for n in ('JET_N','JET_S','WEAVE','OX_USE','PLANT','STONE')), '分水端点',dict(net))
    for sys,edges in routes.items():
        for a,b in edges:
            need((z(a)>z(b) or (a,b)==('YAO','SILL')) and nodes[a]['flood_m']>nodes[b]['flood_m'],
                 '水头倒置',(sys,a,b))
    crest=W.waters['W7']['overflow_crest_m']
    need(crest==nodes['SPILL7']['bed_m']==85.4 and
         [(q>crest) for q in state]==[True,True,False,False], '溢口停挂',state)
    gaps,heads=[],[]
    for k in ('JET_N','JET_S'):
        edge=distance(pt('WHITE'),pt(k))-(nodes['WHITE']['width_m']+nodes[k]['width_m'])/2
        need(edge>928,'白瀑海泉间距',edge)
        need(nodes[k]['bed_m']<tide['rock_crown_m']<tide['surface_m']<tide['high_m'] and
             z(k)-tide['high_m']>=tide['min_pressure_margin_m'],'高潮水头',k)
        gaps.append(edge)
        heads.append(z(k)-tide['high_m'])
    return gaps,heads


def reachable_both(reach, main, a, b):
    return bool(reach(main)&(reach(a)|reach(b)))


def check_crossings():
    # 平面桥宽内的最差角：把渠边与桥边各向两侧平移后重算交点和板底。
    a,b=road('RIDGE_S')[2:4]
    c,d=pt('FORK8'),pt('PLANT')
    fb=nodes['FORK8']['flood_m']
    samples=[]
    for sy in (-2,2):
        for sw in (-2,2):
            aa,bb=[shift(p,orient(a,b),0,sy) for p in (a,b)]
            cc,dd=[shift(p,orient(c,d),0,sw) for p in (c,d)]
            t,u=tc.intersection(aa,bb,cc,dd)
            samples.append((mix(a,b,t)[2]-1-(fb+u*(nodes['PLANT']['flood_m']-fb)),mix(aa,bb,t)))
    minimum,corner=min(samples)
    need(minimum>=1,'岩桥边角',samples)
    x,y,zz,fw,gap=W.out['hydraulic']['RIDGE_E/SINK']
    need(gap>=10 and x==1048,'岩盖净隔',gap)
    return minimum,corner


def test_board(s, q=5., allowance=65., count=2):
    rails=[o for o in s.parts if o.kind=='rail']
    posts=[o for o in s.parts if o.kind=='post' and '栏柱' in o.row['name']]
    anchors=[o for o in s.parts if o.kind=='anchor']
    beams=[o for o in s.parts if '穿崖横梁' in o.row['name']]
    need(len(rails)==2*BAYS and len(anchors)==4*(BAYS+1) and len(posts)==2*(BAYS+1)
         and len(beams)==BAYS+1, '栈桥少件',len(anchors))
    def frame(p):
        dx,dy=p[0]-pt('I29')[0],p[1]-pt('I29')[1]
        return dx*sin(AZ)-dy*cos(AZ),DECK+dx*cos(AZ)+dy*sin(AZ)
    sides=[[],[]]
    for o in rails+posts:
        x,_=frame(o.world)
        sides[int(x>0)].append(min(abs(frame(p)[0]) for p in o.polygon(False)))
    width=2*min(min(side) for side in sides)
    need(width>=ports['I29']['width_m'] and R['RIDGE_E']['clear_m']>=ports['I29']['clear_m'],
         '栈面缩窄',width)
    need(distance(board_point(DECK),pt('I29'))<EPS and abs(board_point(DECK)[2]-z('I29'))<EPS
         and abs(TILT)*100<=R['RIDGE_E']['grade_max_pct'], '栈面坡脚',board_point(DECK))
    need(sum('排垫板' in o.row['name'] for o in s.parts)==len(anchors)
         and sum('排锁帽' in o.row['name'] for o in s.parts)==len(anchors),'锚件漏装',len(anchors))
    for o in anchors:
        xs=[frame(p)[0] for p in o.polygon(False)]
        need(min(xs)<-3.99 and max(xs)>-2.2 and o.size[1]>=.052,'岩锚埋长',o.row['id'])
    # 仅用于关卡白盒的等效试载。暂不计斜撑分担，梁用无撑悬臂上界。
    piece=s.single('栈板铺段 00')
    width_a, pitch,_=piece.size
    neck=min(j.size[1]*j.size[2]**2/6 for j in beams)
    point=12.0
    shear=q*width_a*pitch+point
    moment=q*width_a**2*pitch/2+point*(width_a-.2)
    separation=abs(s.single('第1排岩锚1 00').world[2]-s.single('第2排岩锚1 00').world[2])
    pull=moment/separation/count
    stress=moment/neck/1000
    demand=(pull/allowance)**2+(shear/4/45.)**2
    need(demand<1 and stress<16, '岩锚试载',(demand,stress))
    return dict(clear=width,F=shear,M=moment,T=pull,S=stress,ratio=demand)


def check_tangents(sites):
    # 料车所有动作对新增实物再量，特别是满载料尾与换驮架。
    n=NORTH
    x,y,_=n['origin_m']
    boxes={}
    for key,name in [('F_YARD','解载驮架'), ('F_SHI','卸料台'),('F_BI','隔火干沟东崖')]:
        o=sites[key].single(name)
        a,b=o.world[:2]
        l,w,_=o.size
        boxes[name]=[a-x-l/2,b-y-w/2,a-x+l/2,b-y+w/2]
    need(boxes['卸料台']==n['walls_m'][-1] and boxes['解载驮架'][0]>n['yard_m'][2],
         '工场净坪',boxes)
    result=[]
    for k,load in [('poses','loaded_m'),('loop','empty_m'),('down','empty_m'),('bay','loaded_m')]:
        r=tc.narrowest(W.out['north_'+k],n[load],boxes,10,V['step_m'])
        need(r[0]>.5,'新障碍料车',(k,r))
        result.append(r)
    # 核对实际开扇、洞口与灯腔的放样。沿各自法线取内缘。
    gate=sites['F_GATE']
    for o in gate.parts:
        if o.kind=='light' and o.scope=='tunnel':
            q=tunnel_pose(float(o.row['name'].split('K')[-1]))
            need(min(distance(p,tc.nearest(p,shift(q,q[2],-1),shift(q,q[2],1)))
                     for p in o.polygon(False))>4.10, '灯侵洞道',o.row['id'])
        if o.kind=='door':
            need(o.size[:2]==[PIVOT,THICK] and abs(o.local[0])==PIVOT/2,'门板反算',o.row['id'])
    need(gate.single('正关过梁').local[2]==LINTEL, '关梁反算', LINTEL)
    return result


def part_clearance(parts, paths):
    """以实际旋转的构件四边查每条净带。路径中心落在构件内时直接拒绝。"""
    best=(math.inf,'')
    for item in parts:
        poly=item.polygon(False)
        for a,b,half in paths:
            dx,dy=a[0]-item.world[0],a[1]-item.world[1]
            u,v=shift((0,0),-item.angle,dx,dy)
            inner=abs(u)<=item.size[0]/2 and abs(v)<=item.size[1]/2
            d=0 if inner else min(tc.clearance(a,b,p,q) for p,q in pairs(poly+poly[:1]))
            best=min(best,(d-half,item.row['name']))
    need(best[1],'无检测件',paths)
    return best


def actual_clearances(sites):
    answers={}
    def measure(name,parts,paths,lim):
        gap,culprit=part_clearance(parts,paths)
        need(gap>=lim, name, (culprit,gap))
        answers[name]=(gap,culprit)
    def edges(k):
        return [(a,b,R[k]['width_m']/2) for a,b in pairs(part_route(k))]
    def members(k,*kinds):
        return [o for o in sites['F_'+k].parts if o.kind in kinds]
    measure('牛栏留渠',members('NIU','fence','field'),
            [(pt(a),pt(b),max(nodes[a]['width_m'],nodes[b]['width_m'])/2)
             for a,b in [('SLUICE','OX'),('OX','GIRL')]],.5)
    measure('祭栏避路',members('LOU','fence'),edges('RIDGE_W'),.5)
    measure('营前接粮',members('SHEN','wall','table'),edges('RIDGE_W'),.5)
    for k in ('RIDGE_E','HORSE'):
        measure('交马坪'+k,members('HAND','post','table','fence','rack','floor'),edges(k),.50)
    measure('牧圈西口',members('FANG','fence','metal','rack'),edges('HORSE'),.5)
    measure('哨亭退路',members('KUI','wall','post','rock'),edges('RIDGE_W'),.5)
    measure('望听台让洞',members('SE','floor','stair','rack'),edges('SOUTH'),.5)
    # 考察同层小门实扇，90 个角区间，扣去一整扇厚及端点最大半步弧长。
    door_min=(math.inf,'')
    n=0
    for s in sites.values():
        for hinge,sgn,r,d in s.leaves:
            u={'南':-pi/2,'北':pi/2,'西':0,'东':pi}[d]
            v=atan2(0,-sgn) if d in '南北' else -sgn*pi/2
            da=(u-v+pi)%(2*pi)-pi
            n+=1
            for o in s.parts:
                if o.kind in ('door','wall','partition','window','slab','floor','yard','field',
                              'path','beam','roof','boundary') or o.scope!='main':
                    continue
                box=bounds(o.polygon())
                if tc.edge_box(hinge,hinge,box)>r+1:
                    continue
                gap=min(tc.edge_box(hinge,shift(hinge,v+da*k/90,r),box)
                        for k in range(91))-.12-r*pi/360
                door_min=min(door_min,(gap,o.row['name']))
    need(door_min[0]>.01 and n>0,'小门扫掠',door_min)
    answers[f'{n} 扇小门']=door_min
    for b,k in [('F_GATE','北室登楼折梯'),('F_WEI','楼内双跑梯')]:
        st=sites[b].single(k)
        stairwell=tc.pad(bounds(st.polygon()),-.001)
        need(all(not box_overlap(stairwell,bounds(q.polygon())) for q in sites[b].parts
                 if q.kind in ('beam','slab') and q.local[2]<st.size[2]),'登楼井穿梁',b)
    return answers


def water_hardware(sites):
    """取清册中水口和池位回算标高，跌水的净污两端只允许单向交接。"""
    gate=sites['F_DOU']
    nv=sites['F_NV']
    drink=sites['F_NIU'].single('牛饮侧管')
    inlet=nv.single('濯纱池')
    waste=nv.single('洗水落沟')
    pond=nv.single('独立污水池')
    crest=gate.single('东肩堰顶')
    need(abs(crest.world[2]+crest.size[2]-nodes['SPILL7']['bed_m'])<EPS and
         gate.single('西闸升板').world[2]==nodes['SLUICE']['bed_m'] and
         sites['F_JING'].single('分泉双口堰鼻').world[2]==nodes['FORK8']['bed_m'],
         '分流堰顶',crest.world)
    def span(o,side):
        return o.world[1]+side*o.size[1]/2
    need(span(drink,-1)==pt('OX')[1] and span(drink,1)==pt('OX_USE')[1]
         and z('OX')>drink.world[2]>nodes['OX_USE']['flood_m'],'饮口断接',drink.world)
    need(span(inlet,1)==span(waste,-1) and span(waste,1)==span(pond,-1)
         and inlet.world[0]==pond.world[0]==waste.world[0]
         and z('WEAVE')>71.6>waste.world[2]>pond.world[2]+1.2 and
         pond.world[2]+pond.size[2]>z('WEAVE'),'污池倒灌',waste.world)
    landing=gate.single('巡坝落坪')
    flight=gate.single('巡坝石阶')
    west=gate.single('西坝肩登顶阶')
    need(abs(max(q[1] for q in landing.polygon(False))-min(q[1] for q in flight.polygon(False)))<EPS
         and abs(landing.world[2]+landing.size[2]-west.world[2])<EPS
         and abs(west.world[2]-flight.world[2]-flight.size[2])<EPS
         and landing.world[0]-landing.size[0]/2==west.world[0]+west.size[0]/2
         and landing.size[1]==west.size[1]>=R['CLIFF']['width_m'],'坝阶接坪',landing.world)
    return drink.world[2]-nodes['OX_USE']['flood_m'],waste.world[2]-pond.world[2]-1.2


def approach_check(sites):
    s=sites['F_JIAO']
    rails=[o for o in s.parts if o.kind=='rail' or '栏柱' in o.row['name']]
    gap=part_clearance(rails,[(pt('I29'),pt('I28'),ports['I29']['width_m']/2)])
    need(gap[0]>=.015,'栈角侵限',gap)
    # 复量 K58 → 北跑 → 折返 → 南跑 → +39。踏石与栈板在坡边用 30 mm 收水斜口对接。
    pieces=[s.single(n) for n in ('第十五跨落脚石','上肩北跑','折返石坪','上肩南跑','上肩平台','岩肩值守台')]
    top=[j.world[2]+j.size[2] for j in pieces]
    need(abs(top[0]-board_point(58)[2])<=.0005 and
         all(abs(top[i]-pieces[i+1].world[2])<EPS for i in (0,2)) and
         all(abs(top[i]-top[i+1])<EPS for i in (1,3,4)), '登肩错台',top)
    for a,b in pairs(pieces):
        pa,pb=a.polygon(False),b.polygon(False)
        d=min(tc.clearance(u,v,x,y) for u,v in pairs(pa+pa[:1]) for x,y in pairs(pb+pb[:1]))
        need(d<=.001,'登肩平面断开',(a.row['name'],d))
    sides=[min(v[0]*sin(AZ)-v[1]*cos(AZ) for v in q.polygon(False)) for q in (pieces[2],pieces[3],pieces[4])]
    edge=max(v[0]*sin(AZ)-v[1]*cos(AZ) for v in pieces[-1].polygon(False))
    need(all(abs(v-edge)<=.001 for v in sides),'岩台侵占折梯',sides)
    need(min(pieces[i].size[0] for i in (1,3,4))>=2.8,'登肩梯宽',pieces[1].size)
    root=sites['F_ROOT']
    toe,head,step,rest=[root.single(k) for k in ('顺枝引板','枝头承口','借枝凿阶','枝背驻足台')]
    need(abs(toe.world[2]+toe.size[2]-8)<EPS and head.world[2]+head.size[2]==step.world[2]==8
         and step.world[2]+step.size[2]==rest.world[2]+rest.size[2]==z('F_ROOT')
         and head.world[1]+3==step.world[1]-4 and step.world[1]+4==rest.world[1]-5,
         '枝头断接',head.row)
    return gap,top


def test_transfer(sites):
    """横木从车上转到卸台，居中越过 3 m 板，再抬至长案，扫掠体为平移包络。"""
    shop=sites['F_SHI']
    a=shop.single('开料长案')
    dock=shop.single('卸料台')
    board=shop.single('出棚移料板')
    timber=(6.,1.20,.52)
    need(board.size[0]==sites['F_BI'].single('南门过渡板').size[0]==3 and
         a.world[0]==dock.world[0]==board.world[0] and a.size[2]==dock.size[2]
         and abs(board.world[2]+board.size[2]-a.world[2]-a.size[2])<EPS,
         '长料台阶',board.row)
    x=round(a.world[0]-shop.xyz[0],3)
    y=NORTH['origin_m'][1]+NORTH['dock_m'][1]-shop.xyz[1]
    path=(x-timber[0]/2, a.local[1]-timber[1]/2, x+timber[0]/2,y+timber[1]/2)
    need(abs(a.world[0]-(NORTH['origin_m'][0]+NORTH['dock_m'][0]))<EPS and
         timber[0]<a.size[0] and timber[1]<a.size[1], '横移端头',path)
    blockers=[j for j in shop.parts if j.kind in ('rock','post','rack','foot')]
    d,lim=min((min(tc.edge_box(u,v,path) for u,v in pairs(j.polygon()+j.polygon()[:1])),
               j.row['name']) for j in blockers)
    head=shop.halls[0].clear-1.22-timber[2]
    need(d>=.50 and head>=.5,'长料碰架',(d,lim,head))
    return d,lim,head,path


def moving_animals(k, dims, radius, tall, half=None):
    """只在四山段计算。走廊中心线过折角作圆切，端点不变，入口与出口各外推 8 m。"""
    path=part_route(k)
    legs=alignment(path,radius)
    step=V['step_m']
    half=R[k]['width_m']/2 if half is None else half
    need(R[k]['clear_m']>=tall+.30 and tc.grade(path)<=R[k]['grade_max_pct']+EPS,
         '人马通高',k)
    q=[]
    axis=[]
    for leg in legs:
        n=ceil(leg.length/step)
        q.extend(leg.pose(leg.length*i/n)[:3] for i in range(n))
        axis.extend(leg.samples(.08)[:-1])
    axis.append(legs[-1].pose(legs[-1].length))
    q.append(axis[-1][:3])
    def side(sg):
        return ([shift(q[0],q[0][2],-8,sg*half)]+
                [shift(p,p[2],0,sg*half) for p in axis]+[shift(q[-1],q[-1][2],8,sg*half)])
    rim=side(1)+side(-1)[::-1]
    sag=(radius+half)*(1-cos(.04/radius))
    result=[]
    for trial in [q,[(x,y,u+pi) for x,y,u in reversed(q)]]:
        row=tc.swept_boundary(trial,dims,rim,radius,step,sag)
        need(row[0]>=.25,'人马转弯',(k,row))
        result.append(row)
    return dict(key=k,dims=dims,poses=q,ring=rim,r=radius,results=result,height=tall)


def camera_check(sites):
    # 从门外沿中轴斜视地面目标。预切距离含 600 mm 出檐和 0.40 m 入门缓冲。
    samples=[]
    for s in sites.values():
        for h in s.halls:
            if s.id=='WEI':
                continue
            roof=s.single(h.name+'悬山屋盖')
            need(roof.row['camera_rule']=='RoofShadow' and
                 abs(roof.local[2]-h.base-h.clear-.44)<EPS,'屋檐切影',h.name)
            for angle in (35,45,60):
                run=(roof.local[2]-h.base)/math.tan(radians(angle))+.6+.40
                samples.append((run,h.name,angle))
    need(all(q.row['camera_rule']=='VisionBlocker' for s in sites.values() for q in s.parts if q.kind=='door')
         and all(q.row['camera_rule']=='Solid' for s in sites.values() for q in s.parts
                 if q.kind in ('stair','floor','path')), '承重碰撞','楼道')
    return max(samples),min(samples)


def bank_check(yard):
    a,b=pt('GORGE'),pt('LIP')
    top0,top1=[nodes[q]['flood_m'] for q in ('GORGE','LIP')]
    u=(yard.xyz[0]-a[0])/(b[0]-a[0])
    mid=mix(a,b,u)
    water=top0+u*(top1-top0)
    bed=nodes['GORGE']['bed_m']+u*(nodes['LIP']['bed_m']-nodes['GORGE']['bed_m'])
    lip=yard.single('峡南石梁')
    # 最不利水头在西端，岸带宽度再按沿干流的投影修正。
    lo=lip.world[0]-lip.size[0]/2-6*abs(sin(orient(a,b)))
    limit=top0+(lo-a[0])/(b[0]-a[0])*(top1-top0)
    need(lip.world[2]+lip.size[2]>=limit+1 and tc.edge_box(a,b,bounds(lip.polygon(False)))>6,
         '峡南阻水',limit)
    return mid,water,bed


def analyze():
    need((ROOT/D['zones'][ZONE]['objects']).resolve()==BOM and
         (ROOT/D['zones'][ZONE]['svg_dir']).resolve()==OUT and
         (ROOT/D['zones'][ZONE]['manual']).resolve()==BOOK,'专属路径',ZONE)
    tc.check_ports(W)
    tc.water(W)
    tc.connectivity(W)
    north_check()
    faces={k:face(k) for k in sorted(set(' '.join(PORTS).split()))}
    check_faces(faces)
    tunnel=test_tunnel()
    net={n:part_route(n) for n in ' '.join(ROUTES).split()}
    gaps=roads_guard(net)
    roads_guard(net,True)
    wat={k:list(W.runs(k)) for k in ('W1','W3','W7','W8')}
    tide=W.waters['W1']['sea']
    states=[z('DOU'),nodes['DOU']['flood_m'],nodes['SPILL7']['bed_m'],85.30]
    wash=[('WASTE','SUMP')]
    coast,heads=water_guard(wat,wash,tide,states)
    crossing=check_crossings()
    sites=build_sites()
    rows=[o.row for k in SHEET for o in sites[k].parts]
    info=audit_objects(rows,sites)
    fixture=check_tangents(sites)
    board=test_board(sites['F_JIAO'])
    checks=[]
    bank=bank_check(sites['F_JI'])
    spaces=actual_clearances(sites)
    transfer=test_transfer(sites)
    camera=camera_check(sites)
    herd=moving_animals('HORSE',(1.5,1.5,.65),10.,2.8)
    pack=moving_animals('PACK',(1.2,1.4,.54),4.,2.65)
    returns=water_hardware(sites)
    elbow=approach_check(sites)
    def reject(reason, code, call, *args):
        try:
            call(*args)
        except tc.Invalid as e:
            need(e.code==code,'反证误判',(reason,code,e))
            checks.append((reason,code))
        else:
            raise AssertionError('漏拦 '+reason)
    case=copy.deepcopy(faces)
    case['I30']=tuple((x+1,y,u) if not i else (x,y,u) for i,(x,y,u) in enumerate(case['I30']))
    reject('东南口中心东偏 1 mm','接面毫米',check_faces,case)
    case=copy.deepcopy(faces)
    case['H03']=tuple((x,y,u-1) if i==4 else (x,y,u) for i,(x,y,u) in enumerate(case['H03']))
    reject('伏口水面接界左上角低 1 mm','接面毫米',check_faces,case)
    reject('斗箕新设车桥','峡上无桥',roads_guard,dict(net,BRIDGE=[pt('I26'),pt('F_JI')]))
    reject('门洞缩至 3.1 m 撞龙车','门扇占道',door_test,1.85,THICK,LINTEL,pi/2)
    reject('梁底降至相对 8.50 m','梁下净空',door_test,PIVOT,THICK,8.50,pi/2)
    reject('门扇未到止扣','未锁定全开',door_test,PIVOT,THICK,LINTEL,radians(87))
    reject('岭道折入山腹关顶','洞岭分层',roads_guard,dict(net,RIDGE_S=net['RIDGE_S']+[[340,989,14]]))
    reject('穿北墙向内续一级','北垣无门',roads_guard,dict(net,A_STOP=road('A_STOP')))
    reject('腰道直切河源','石罅背坡',roads_guard,dict(net,RIDGE_W=net['RIDGE_W']+[[ -1144,-193,48]]))
    reject('角栈旁接建木','仅接枝梢',roads_guard,dict(net,SHORT=[pt('I29'),pt('F_ROOT')]))
    reject('海泉北隙并入白瀑','两海口隔离',water_guard,dict(wat,W1=wat['W1']+[('HEAD','WHITE')]),wash,tide,states)
    reject('女宿封池回接牛饮','洗水回接',water_guard,wat,wash+[('SUMP','OX_USE')],tide,states)
    reject('高潮抬到 −66.3 m','高潮水头',water_guard,wat,wash,dict(tide,high_m=-66.3),states)
    reject('上排有效锚仅剩一支','岩锚试载',test_board,sites['F_JIAO'],5.,65.,1)
    case=copy.deepcopy(sites['F_JIAO'])
    case.single('临海护栏 00').row['size_mm'][0]=280
    reject('加厚护栏挤占净界','栈面缩窄',test_board,case)
    for k,tag in [('world_cm','OBJECT_MM'),('fade_group','OBJECT_REF')]:
        r=copy.deepcopy(rows[0])
        if k=='world_cm':
            r[k][1]=round(r[k][1]+.1,1)
        else:
            r[k]='FG_TG_F_SHI_01_ROOF'
        reject('物件 Y 偏 1 mm' if k=='world_cm' else '井宿件错列室宿屋面',tag,tc.check_objects,W,[r])
    case=copy.deepcopy(sites['F_JIAO'])
    case.single('靠山栏柱 30').row['world_cm']=[round(100*v,1) for v in board_point(DECK,-2.10)]
    reject('I29 内角末柱放到折点切线','栈角侵限',approach_check,dict(sites,F_JIAO=case))
    case=copy.deepcopy(sites['F_WEI'])
    case.single('望楼下层承板梁2-1').row['size_mm'][1]=16000
    reject('危楼承板梁穿过西井','登楼井穿梁',actual_clearances,dict(sites,F_WEI=case))
    case=copy.deepcopy(sites['F_NIU'])
    case.single('牧坡围·北栏1').row['world_cm'][1]-=400
    reject('北围栏向高渠推四米','牛栏留渠',actual_clearances,dict(sites,F_NIU=case))
    case=copy.deepcopy(sites['F_NV'])
    case.single('洗水落沟').row['world_cm'][2]=6990
    reject('污池满水淹没落沟出口','污池倒灌',water_hardware,dict(sites,F_NV=case))
    case=copy.deepcopy(sites['F_SHI'])
    case.single('锯凿架').row['local_m'][0]-=1
    reject('锯凿架挤入横木东端','长料碰架',test_transfer,dict(sites,F_SHI=case))
    reject('首驮弯减到 1.6 米','人马转弯',moving_animals,'PACK',(1.2,1.4,.54),4.,2.65,.8)
    case=copy.deepcopy(sites['F_JIAO'])
    case.single('岩肩值守台').row['world_cm'][0]+=30
    reject('岩台向东侵入登肩梯','岩台侵占折梯',approach_check,dict(sites,F_JIAO=case))
    case=copy.deepcopy(sites['F_DOU'])
    case.single('巡坝落坪').row['world_cm'][1]+=50
    reject('落坪南推覆盖末级','坝阶接坪',water_hardware,dict(sites,F_DOU=case))
    case=copy.deepcopy(sites['F_JI'])
    case.single('峡南石梁').row['size_mm'][2]-=6000
    reject('箕北石梁下削六米','峡南阻水',bank_check,case)
    shrink=copy.deepcopy(D)
    shrink['legacy']['north']['road_m']=4
    reject('甲乙弯缩至四米','NORTH_OUTER',tc.north,tc.World(shrink))
    return SimpleNamespace(faces=faces,bank=bank,net=net,water=wat,gaps=gaps,coast=coast,heads=heads,cross=crossing,
                           transfer=transfer,camera=camera,herd=herd,pack=pack,
                           spaces=spaces,returns=returns,elbow=elbow,
                           tunnel=tunnel,board=board,checks=checks,sites=sites,counts=info,rows=rows,fixture=fixture)


# ------------------------ 图版原语。全纸幅以毫米建图 ------------------------
INK='#193946'
DARK='#122e3b'
PAPER='#fcfaf3'
MUTE='#526b70'
SOFT='#e8efec'
BONE='#f6f2e6'
RED='#a23e2d'
TEAL='#17736e'
RIVER='#126d90'
WET='#bce1e4'
GOLD='#a46a29'
TRACK='#edd6a3'
ROCK='#c4cfc9'
LEAF='#dbe6c8'
TIMBER='#af7646'
LITE='#e9dfc6'
SKY='#edf5f5'
LAC='#88442d'
AXIS='#a38571'
NONE='none'
PW=3600
M=36
BW=PW-2*M
G=20
TINT=[RED,TEAL,'#866329','#22597c']


def f(v):
    return f'{v:.3f}'.rstrip('0').rstrip('.') or '0'


def length_est(txt, size):
    return size*sum((.34 if a==' ' else .38 if a in ':.|il/！，' else .68 if a.isdigit()
                     else .94 if a in 'WM@' else .79 if a.isascii() else 1.04) for a in str(txt))


def box_overlap(r,s):
    return r[0]<s[2] and r[2]>s[0] and r[1]<s[3] and r[3]>s[1]


def touch(a,b,box):
    lo,hi=0,1
    for j in (0,1):
        d=b[j]-a[j]
        if abs(d)<EPS:
            if a[j]<box[j] or a[j]>box[j+2]:
                return False
            continue
        t,u=(box[j]-a[j])/d,(box[j+2]-a[j])/d
        lo,hi=max(lo,min(t,u)),min(hi,max(t,u))
        if lo>hi:
            return False
    return True


def bounds(pts):
    return tuple(fun(p[i] for p in pts) for fun in (min,max) for i in (0,1))


def circlepts(x,y,r,n=24):
    return [(x+r*cos(pi*2*j/n),y+r*sin(pi*2*j/n)) for j in range(n)]


class Panel:
    """不设白底遮字蒙版，细线、图框、投影和建筑边一并入索引。"""
    def __init__(self,page,x,y,w,h,num='',title='',scale='',tag=''):
        self.page=page
        self.x,self.y,self.w,self.h=x,y,w,h
        self.num=str(num)
        self.title=title
        self.out=[]
        self.labels=[]
        self.symbols=[]
        self.boxes=[]
        self.grid=collections.defaultdict(list)
        self.key=page.key+'-'+(self.num or 'p'+str(len(page.panels)))
        page.panels.append(self)
        if title:
            self.rect(0,0,w,h,PAPER,'#93a6a5',1.1,'frame')
            self.rect(0,0,w,55,SOFT)
            self.rect(0,0,62,55,page.color)
            self.txt(31,26.5,num,20,'middle',PAPER,True,53)
            self.txt(79,25.5,title,17,'start',INK,True,w-110-(154 if scale else 0))
            if scale:
                self.txt(w-17,26.5,scale,12,'end',page.color,True,150)
            self.line([(0,55),(w,55)],'#95aaa7',.85,'frame')
            if tag:
                self.txt(21,79,tag,10,'start',MUTE,False,w-42)

    def cells(self,r):
        for j in range(floor(r[1]/48),floor(r[3]/48)+1):
            for i in range(floor(r[0]/48),floor(r[2]/48)+1):
                yield i,j

    def edges(self,pts,sw):
        for a,b in pairs(pts):
            for q in self.cells(tc.pad(bounds([a,b]),sw/2)):
                self.grid[q].append((a,b,sw/2))

    def clear(self,r):
        if min(r[0],r[1])<2 or r[2]>self.w-2 or r[3]>self.h-2 or any(box_overlap(r,b) for b in self.boxes):
            return False
        return not any(touch(a,b,tc.pad(r,d)) for q in self.cells(r) for a,b,d in self.grid[q])

    def shape(self,kind,pts,fill,col,sw,role,dash='',op=1,attrs=''):
        stroke=col and col!=NONE and sw>0
        extra=f' fill="{fill}"'
        if stroke:
            extra+=f' stroke="{col}" stroke-width="{f(sw)}" data-check="{role}"'
            self.edges(pts+pts[:1] if kind!='polyline' else pts,sw)
        if dash:
            extra+=f' stroke-dasharray="{dash}"'
        if op!=1:
            extra+=f' opacity="{f(op)}"'
        if kind=='rect':
            a,b=pts[0]
            c,d=pts[2]
            arg=f'x="{f(self.x+a)}" y="{f(self.y+b)}" width="{f(c-a)}" height="{f(d-b)}"'
        else:
            arg='points="'+' '.join(f'{f(self.x+a)},{f(self.y+b)}' for a,b in pts)+'"'
        self.out.append(f'<{kind} {arg}{extra}{attrs}/>')

    def line(self,pts,col=INK,sw=1,role='detail',dash='',op=1):
        self.shape('polyline',list(pts),NONE,col,sw,role,dash,op)

    def poly(self,pts,fill,col=NONE,sw=.85,role='building',dash='',op=1,attrs=''):
        self.shape('polygon',list(pts),fill,col,sw,role,dash,op,attrs)

    def rect(self,x,y,w,h,fill=NONE,col=NONE,sw=.8,role='building',dash='',op=1):
        need(w>0 and h>0,'图元尺寸',(self.key,x,y,w,h))
        self.shape('rect',tc.corners((x,y,x+w,y+h)),fill,col,sw,role,dash,op)

    def dot(self,x,y,r,fill,col=NONE,sw=.75,role='detail'):
        self.poly(circlepts(x,y,r,20),fill,col,sw,role)

    def arrow(self,a,b,col=RED,sw=1.15,size=6,role='direction'):
        theta=orient(a,b)
        self.line([a,b],col,sw,role)
        self.poly([b,shift(b,theta,-size,size*.48),shift(b,theta,-size,-size*.48)],col)

    def txt(self,x,y,s,size=9,anchor='middle',col=INK,bold=False,maxw=0):
        value=str(s)
        if maxw:
            size=min(size,maxw/length_est(value,1))
        need(size>=3.2,'字过小',(self.key,value,size,maxw))
        width=length_est(value,size)+1
        left=x if anchor=='start' else (x-width if anchor=='end' else x-width/2)
        self.boxes.append((left-1,y-size*.88,left+width+1,y+size*.88))
        self.labels.append(f'<text x="{f(self.x+x)}" y="{f(self.y+y+size*.34)}" font-size="{f(size)}" '
                           f'text-anchor="{anchor}" fill="{col}" font-weight="{700 if bold else 400}">{html.escape(value)}</text>')

    def near(self,x,y,label,h=8,col=INK,bold=True,zone=None,leader=True):
        if label:
            self.symbols.append((x,y,str(label),h,col,bold,zone,leader))

    def place(self):
        # 先布定位点，再只在真空白处放字。引线收至字框外，不覆盖其它文字。
        for x,y,text,height,color,bold,zone,leader in self.symbols:
            chosen=None
            for sz in (height,height*.88,height*.76):
                w=length_est(text,sz)+3
                h=sz*2.06
                for n in range(24):
                    offsets=[(0,0)] if n==0 else [(0,-n*h*.7),(0,n*h*.7),
                             (w/2+(n-1)*h*.7,0),(-w/2-(n-1)*h*.7,0)]
                    if n:
                        for dx in (1,-1):
                            for dy in (-1,1):
                                offsets.extend([(dx*(w/2+n*h*.36),dy*n*h*.6),
                                                (dx*n*h*.6,dy*n*h*.8)])
                    for dx,dy in offsets:
                        xx,yy=x+dx,y+dy
                        r=(xx-w/2,yy-h/2,xx+w/2,yy+h/2)
                        if zone and (r[0]<zone[0] or r[1]<zone[1] or r[2]>zone[2] or r[3]>zone[3]):
                            continue
                        if not self.clear(r):
                            continue
                        ln=None
                        if leader and (abs(dx)>w/2+6 or abs(dy)>h/2+6):
                            length=hypot(dx,dy)
                            ux,uy=dx/length,dy/length
                            back=min(w/2/max(.0001,abs(ux)),h/2/max(.0001,abs(uy)))+2
                            ln=((x,y),(xx-back*ux,yy-back*uy))
                            if any(touch(*ln,tc.pad(box,.75)) for box in self.boxes):
                                continue
                        chosen=(xx,yy,sz,ln)
                        break
                    if chosen:
                        break
                if chosen:
                    break
            need(chosen is not None,'注字无空位',(self.key,text,x,y))
            xx,yy,sz,ln=chosen
            if ln:
                self.line(ln,color,.6,'leader')
                self.dot(x,y,1.36,color)
            self.txt(xx,yy,text,sz,'middle',color,bold)

    def scale(self,x,y,den,amount=10):
        full=1000/den*amount
        for j in range(4):
            self.rect(x+full*j/4,y-4,full/4,4,INK if not j%2 else PAPER,INK,.55,'ruler')
        for j,s in [(0,'0'),(2,fmt(amount/2)),(4,fmt(amount)+' m')]:
            self.txt(x+full*j/4,y+9,s,6.8,col=MUTE)

    def rule(self,y,x=18,end=None):
        self.line([(x,y),(end or self.w-18,y)],'#9badad',.68,'frame')

    def caption(self,x,y,s,width,size=11,accent=INK):
        self.rect(x,y-6,3,12,self.page.color)
        self.txt(x+10,y,s,size,'start',accent,True,width-10)

    def table(self,x,y,width,head,rows,ratio=None,dy=24,fs=9):
        if ratio is None:
            ratio=[1]*len(head)
        for j,data in enumerate([head]+list(rows)):
            yy=y+j*dy
            if not j or j%2==1:
                self.rect(x,yy,width,dy,INK if not j else SKY)
            xx=x
            for i,t in enumerate(data):
                w=width*ratio[i]/sum(ratio)
                self.txt(xx+7,yy+dy*.49,t,fs,'start',PAPER if not j else (self.page.color if not i else INK),
                         not j or not i,w-13)
                xx+=w
        return y+(len(rows)+1)*dy

    def note(self,y,lines,width=None,x=22,dy=21,size=10):
        for i,txt in enumerate(lines):
            self.txt(x,y+i*dy,txt,size,'start',MUTE,False,width or self.w-x-20)

    def dimx(self,xs,y,from_y,ss):
        for x in xs:
            self.line([(x,from_y),(x,y+math.copysign(3,y-from_y))],AXIS,.55,'dimension')
            self.line([(x-2.1,y+2.1),(x+2.1,y-2.1)],GOLD,1,'dimension')
        self.line([(xs[0],y),(xs[-1],y)],GOLD,.75,'dimension')
        for (a,b),s in zip(pairs(xs),ss):
            self.txt((a+b)/2,y-8,s,7.45,col=GOLD,bold=True,maxw=b-a-3)

    def dimy(self,ys,x,from_x,ss):
        for y in ys:
            self.line([(from_x,y),(x+math.copysign(3,x-from_x),y)],AXIS,.55,'dimension')
            self.line([(x-2.1,y+2.1),(x+2.1,y-2.1)],GOLD,1,'dimension')
        self.line([(x,ys[0]),(x,ys[-1])],GOLD,.75,'dimension')
        for (a,b),s in zip(pairs(ys),ss):
            self.near(x+(-1 if x<from_x else 1)*(7+length_est(s,7)/2),(a+b)/2,s,7,GOLD,True,leader=False)

    def axis(self,x,y,s):
        self.dot(x,y,9.4,PAPER,RED,.8,'axis')
        self.txt(x,y,s,7.8,col=RED,bold=True)

    def close(self):
        self.place()
        bbox=' '.join(map(f,(self.x,self.y,self.x+self.w,self.y+self.h)))
        return '\n'.join([f'<g id="{self.key}" data-panel="{bbox}">',*self.out,*self.labels,'</g>'])


class Page:
    def __init__(self,no,head,sub):
        self.no=no
        self.key=f'TG-F-{no:03}'
        self.panels=[]
        self.color=TINT[no-1]
        self.y=164
        self.serial=0
        p=Panel(self,0,0,PW,138)
        p.rect(0,0,PW,138,DARK)
        p.rect(M,28,88,81,self.color)
        p.rect(M+5,33,78,71,NONE,'#fcebd1',1.2,'frame')
        p.txt(M+44,66,'南北西东'[no-1],44,col=PAPER,bold=True)
        p.txt(158,48,head,36,'start',PAPER,True,1540)
        p.txt(160,99,sub,14,'start','#bad8d6',False,1600)
        p.txt(1840,40,'钟山天庭     /     外山营造',18,'start','#edd4a4',True)
        p.txt(1840,77,'K8     ·     ROC     ·     L_TG_SiShan',12.5,'start',PAPER)
        p.txt(1840,104,'定位与标高用 m     |     构件与轴距用 mm     |     原幅实尺',11.5,'start','#c9ddda')
        # 图签中用等距岩层线刻出四山剪影，不介入量测区。
        for j in range(7):
            pts=[(2440+q*15, 77+j*7-49*math.exp(-((q-13)/5)**2)-32*math.exp(-((q-27)/6)**2)
                  -18*math.exp(-((q-35)/4)**2)+3*sin(.78*q+.23*j)) for q in range(41)]
            p.line(pts,'#769b9a',1.05,'seal')
        p.txt(3290,45,self.key,33,col='#f3d399',bold=True)
        p.txt(3290,96,'施工图     /     02     ·     '+str(no)+'  /  4',14,col=PAPER)
        p.poly([(3503,28),(3484,83),(3503,71),(3522,83)],PAPER)
        p.txt(3503,103,'北',13,col=PAPER,bold=True)

    def panel(self,x,y,w,h,title,scale='',tag=''):
        self.serial+=1
        return Panel(self,x,y,w,h,f'{self.serial:02}',title,scale,tag)

    def band(self,h,*widths):
        need(abs(sum(widths)+G*(len(widths)-1)-BW)<.01,'行宽',(h,widths))
        x=M
        out=[]
        for w in widths:
            out.append((x,self.y,w,h))
            x+=w+G
        self.y+=h+G
        return out

    def finish(self):
        h=self.y+88
        p=Panel(self,0,self.y,PW,88)
        p.rect(0,0,PW,88,DARK)
        p.txt(M,30,'天宫舆图    /    '+self.key+'     ·     '+MOUNTAINS[self.no-1]+'     |     先按图尺校准，正北朝上，东为 +X，南为 +Y',15,'start',PAPER,True)
        p.txt(M,62,'剖切粗线  1.8     /     可见轮廓  1.1     /     投影虚线  0.75     /     轴网与尺寸线  0.55 mm',11,'start','#bfd9d8')
        p.txt(1260,30,'总控 '+D['contract_version']+'     ·     '+digest[:12]+'     |     门扇实线为开启位置，虚线为行程',13,'start',PAPER)
        p.txt(1260,61,'蓝为水面与水头，茶色为坡道，朱线为限制或剖切。局部放大以分图标比为准。',11,'start','#bfd9d8')
        p.txt(PW-M,31,f'{PW} × {h} mm    /    100% 原幅',15,'end','#f3d399',True)
        p.txt(PW-M,61,f'{A.counts[self.key]} 件    ·    图、量、位同源    /    {self.serial:02} 幅分图',12,'end',PAPER)
        body='\n'.join(panel.close() for panel in self.panels)
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{PW}mm" height="{h}mm" viewBox="0 0 {PW} {h}" '
                f'role="img" aria-labelledby="title desc" lang="zh-CN" stroke-linejoin="round" stroke-linecap="round">\n'
                f'<title id="title">{self.key} · {MOUNTAINS[self.no-1]}建筑施工图</title>\n'
                f'<metadata id="survey">{pack_plate(self.no-1,self.panels)}</metadata>\n'
                f'<desc id="desc">{"。".join(p.title for p in self.panels if p.title)}。按原幅打印，以分图比例和图内毫米尺寸复核。</desc>\n'
                '<style>text{font-family:"Microsoft YaHei","Microsoft YaHei UI","SimSun",sans-serif}</style>\n'
                f'<rect width="{PW}" height="{h}" fill="#e0e6e2"/>\n{body}\n</svg>\n')


def split_box(box,direction,*lengths):
    x,y,w,h=box
    need(sum(lengths)+(len(lengths)-1)*G==(w if direction=='x' else h),'分图排版',(box,direction,lengths))
    ans=[]
    for d in lengths:
        if direction=='x':
            ans.append((x,y,d,h))
            x+=d+G
        else:
            ans.append((x,y,w,d))
            y+=d+G
    return ans


class Map:
    def __init__(self,p,x,y,den,ox=0,oy=0):
        self.p=p
        self.x,self.y,self.s=x,y,1000/den
        self.ox,self.oy=ox,oy
        self.den=den

    def __call__(self,q):
        a=pt(q)
        return self.x+(a[0]-self.ox)*self.s,self.y+(a[1]-self.oy)*self.s

    def line(self,points,*args,**kwargs):
        self.p.line([self(q) for q in points],*args,**kwargs)

    def poly(self,points,*args,**kwargs):
        self.p.poly([self(q) for q in points],*args,**kwargs)

    def rect(self,box,*args,**kwargs):
        x,y=self(box)
        self.p.rect(x,y,(box[2]-box[0])*self.s,(box[3]-box[1])*self.s,*args,**kwargs)

    def label(self,point,text,h=9,col=INK,bold=True,**kwargs):
        self.p.near(*self(point),text,h,col,bold,**kwargs)

    def marker(self,q,txt,col=RED,r=3,h=9):
        x,y=self(q)
        self.p.dot(x,y,r,PAPER,col,1.25)
        self.p.near(x,y,txt,h,col)

    def arrow(self,a,b,col=RED,size=6):
        self.p.arrow(self(a),self(b),col,1.15,size)


# ------------------------ 单体轴测定位与投影 ------------------------
COLOR={
    'floor':('#ebdfc8','#8f7854'),'slab':('#f3ead9','#9c8059'),
    'yard':('#f3e8cf','#a0875a'),'field':(LEAF,'#7a9066'),
    'path':('#e1d3b3','#867958'),'stair':('#f3e9d3','#776742'),
    'rock':(ROCK,'#425961'),'wall':('#637673',INK),'partition':('#8a6759','#4f3d36'),
    'foot':('#d7c5a8','#70583b'),'post':(LAC,'#523722'),'beam':('#c8aa82','#996541'),
    'window':('#b3d5d6',INK),'door':('#c16a4c',RED),'metal':('#d6a350','#714923'),
    'water':(WET,RIVER),'channel':(WET,RIVER),'pipe':('#7cc2cf',RIVER),'earth':('#dcc6bc',RED),
    'plant':('#a8c891','#446d57'),'rack':('#d6b185','#674325'),'case':('#d4d8ce',INK),
    'vessel':('#9ac1bb',TEAL),'drum':('#d48959',LAC),'hearth':('#d9a589',RED),
    'table':('#e6bd91','#8f582b'),'seal':('#c4583f',RED),'light':('#f7cc71',GOLD),
    'timber':('#dfb37f',LAC),'rail':('#ae7847',LAC),'anchor':('#43494d',INK),
    'grass':('#ebd393','#97713a'),'stop':('#b66a55','#763b2f'),'loom':('#edcfa4',GOLD),
    'fence':('#ae8153','#76502d'),'boundary':(NONE,RED),'screen':('#ca8b5a','#744724')
}


def object_plan(m,o,world=False,labels=True):
    p=m.p
    kind=o.kind
    if kind in ('black','beam','roof') or (kind in ('door','partition') and '门楣' in o.row['name']):
        return
    if kind=='door' and o.row['building']!='F_GATE':
        return
    coord=o.world if world else o.local
    x,y=m(coord)
    l,w,h=o.size
    a=o.angle
    polygon=[m(q) for q in o.polygon(not world)]
    op=.95
    color,stroke=COLOR.get(kind,(LITE,TIMBER))
    def loc(u,v):
        return shift((x,y),a,l*m.s*u,w*m.s*v)
    def mark(points,col=stroke,sw=.65):
        p.line([loc(u,v) for u,v in points],col,sw,'detail')
    if o.row['name']=='牧草坪':
        polygon=[m(a) for a in [(55,3),(35,53.8),(-58,53.8),(-58,-53.8),(55,-53.8),(55,-3)]]
    if kind in ('post','drum','vessel') or o.row['name'].startswith('古松') or (kind=='water' and o.row['name'] in ('泉眼石窝','库底岩盆','沉沙池')):
        polygon=circlepts(x,y,min(l,w)*m.s/2,48 if w>4 else 24)
    if kind=='door':
        color=NONE
    p.poly(polygon,color,stroke,1.3 if kind in ('wall','rock','stop') else .8,'building',
           '5 3' if kind in ('boundary','slab','door') else '',op,attrs=' data-object="'+o.row['id']+'"')
    if kind=='stair':
        # 轴向与箭头由上下口决定。折梯平面画两跑，按平台折回。
        title=o.row['name']
        if title in ('北室登楼折梯','楼内双跑梯'):
            count,run=(15,4.2) if title.startswith('北') else (16,5.12)
            half=run/(2*w)
            mark([(0,-half),(0,half)])
            for i in range(count+1):
                yy=half*(2*i/count-1)
                mark([(-.49,yy),(.49,yy)])
            p.arrow(loc(-.25,half+.04),loc(-.25,-half-.04),RED,1,4)
            p.arrow(loc(.25,-half-.04),loc(.25,half+.04),RED,1,4)
        else:
            count,axis={'高明望台登台阶':(3,1),'高觉听台登台阶':(3,1),'借枝凿阶':(25,2),
                        '上哨二踏':(2,1),'仓口台阶':(8,-1),'台西踏步':(8,1),'登烽石梯':(40,1),
                        '坛前祀阶':(8,-2),'上肩北跑':(18,-2),'上肩南跑':(17,2),
                        '西坝肩登顶阶':(32,-1),'巡坝石阶':(100,1),
                        '东缘首驮阶':(8,1)}.get(title,(max(4,min(40,round(max(l,w)/.36))),1 if l>w else -2))
            for j in range(1,count):
                u=j/count-.5
                mark([(u,-.5),(u,.5)] if abs(axis)==1 else [(-.5,u),(.5,u)])
            u=math.copysign(.35,axis)
            aa,bb=((-u,0),(u,0)) if abs(axis)==1 else ((0,-u),(0,u))
            p.arrow(loc(*aa),loc(*bb),RED,1,4)
    elif kind=='rock':
        for j in range(1,9):
            u=j/9-.5
            mark([(u,-.49),(u-.02,-.40),(u+.035,-.34-(j%2)*.06)],'#778c84',.82)
            mark([(u,.5),(u+.02,.39),(u-.02,.28+(j%3)*.035)],'#778c84',.82)
    elif kind=='field':
        for i in range(7):
            for j in (1,-1):
                u=-.42+i*.14
                v=j*(.39-.03*(i%3))
                xx,yy=loc(u,v)
                r=min(l*m.s/38,w*m.s/18,5.8)
                p.line([(xx-r,yy-r),(xx,yy),(xx+r*.6,yy-r*1.55)],'#779872',.75,'detail')
    elif kind in ('case','rack','loom','table','grass','earth','hearth'):
        mark([(-.435,-.425),(.435,-.425),(.435,.425),(-.435,.425),(-.435,-.425)])
        if kind=='loom':
            for i in range(-3,4):
                mark([(i/10,-.43),(i/10,.43)],TIMBER)
            mark([(-.5,-.12),(.5,-.12)],RED,1.4)
        if kind=='rack':
            for i in range(-2,3):
                mark([(i/6,-.45),(i/6,.45)])
        if kind=='grass':
            for i in range(-6,7):
                mark([(i/15,-.41),(i/15,.41)],'#c19347',.53)
        if kind=='hearth':
            p.dot(x,y,.31*min(l,w)*m.s,LAC,RED,.95)
            p.dot(x,y,.23*min(l,w)*m.s,INK,GOLD,.8)
    elif kind=='drum':
        p.dot(x,y,.37*l*m.s,TRACK,LAC,.7)
    elif kind=='water':
        for j in (-1,1):
            mark([(-.27,.27*j),(-.1,.24*j),(.04,.27*j),(.13,.24*j),(.26,.27*j)],RIVER,.8)
    elif kind=='fence':
        n=max(1,round(l/3))
        r=min(m.s*.18,2.8)
        for j in range(n+1):
            p.dot(*loc(j/n-.5,0),r,TIMBER,LAC,.55)
    elif kind=='light':
        p.dot(x,y,1.75,GOLD)
    if labels and o.label:
        p.near(x,y,o.label,9.8 if min(l,w)>8 else 7.9,
               RIVER if kind in ('water','pipe','channel') else RED if kind=='stop' else INK)


def swing(m,hinge,sgn,r,face_dir):
    u={'南':-pi/2,'北':pi/2,'西':0,'东':pi}[face_dir]
    v=atan2(0,-sgn) if face_dir in '南北' else -sgn*pi/2
    da=(u-v+pi)%(2*pi)-pi
    p=m.p
    m.line([hinge,shift(hinge,v,r)],RED,.66,'door','3 2')
    m.line([shift(hinge,v+da*i/24,r) for i in range(25)],RED,.77,'door','3 2')
    m.line([hinge,shift(hinge,u,r)],RED,.12*m.s,'door')
    p.dot(*m(hinge),1.34,RED)


def dim_labels(seq):
    return [str(round((b-a)*1000)) for a,b in pairs(seq)]


def frame_axes(m,s,xx,yy,box,section=True):
    p=m.p
    x1,y1=m(box)
    x2,y2=m(box[2:])
    xs=[m((v,0))[0] for v in xx]
    ys=[m((0,v))[1] for v in yy]
    for j,x in enumerate(xs):
        p.line([(x,y1-19),(x,y2+6)],AXIS,.55,'axis','8 3 2 3')
        p.axis(x,y1-29,str(j+1))
    for i,y in enumerate(ys):
        p.line([(x1-18,y),(x2+6,y)],AXIS,.55,'axis','8 3 2 3')
        p.axis(x1-28,y,chr(65+i))
    p.dimx(xs,y1-46,y1-40,dim_labels(xx))
    p.dimy(ys,x1-45,x1-38,dim_labels(yy))
    p.dimx([x1,x2],y2+(77 if s.id=='DOU' else 26),y2+3,[str(round((box[2]-box[0])*1000))])
    p.dimy([y1,y2],x2+21,x2+3,[str(round((box[3]-box[1])*1000))])
    if section:
        # 以实际过厅中心为剖切位置。只画剖切端头，轴圈和尺寸留在外侧。
        cx,cy=m((s.halls[0].x,s.halls[0].y) if s.halls else (0,4.2 if s.id=='GATE' else 0))
        for i in (-1,1):
            if section!='B':
                x=x1-9 if i<0 else x2+9
                y=cy
                p.line([(x,y-4),(x,y+9),(x-7*i,y+9)],RED,1.8,'cut')
                p.poly([(x,y-6),(x-3.2,y+1),(x+3.2,y+1)],RED)
                p.near(x,y-13,'A',6.8,RED,True,leader=False)
            if section in ('B','AB'):
                y=y1-11 if i<0 else y2+10
                p.line([(cx-4,y),(cx+9,y),(cx+9,y-7*i)],RED,1.8,'cut')
                p.poly([(cx-6,y),(cx+1,y-3.2),(cx+1,y+3.2)],RED)
                p.near(cx-14,y,'B',6.8,RED,True,leader=False)


def draw_site(m,site,cut=True):
    l,w=site.l,site.w
    box=(-l/2,-w/2,l/2,w/2)
    p=m.p
    m.rect(box,BONE,MUTE,1.05,'site','7 4')
    if site.axes:
        xs,ys=site.axes
    elif site.halls:
        h=site.halls[0]
        xs,ys=h.posts,h.depth
    else:
        xs=[-l/2,0,l/2]
        ys=[-w/2,0,w/2]
    # 主轴按整件面层之后叠画，避免铺地盖掉网格。
    main=[o for o in site.parts if o.scope=='main']
    priority={'floor':0,'yard':0,'field':1,'slab':1,'path':2,'water':2 if site.id=='DOU' else 8,'rock':3,'wall':4,'partition':5,
              'window':6,'foot':6,'post':7,'table':7,'door':9,'metal':9}
    for o in sorted(main,key=lambda t:priority.get(t.kind,8)):
        object_plan(m,o)
    frame_axes(m,site,xs,ys,box,cut)
    for h in site.halls:
        m.rect((h.x-h.l/2,h.y-h.w/2,h.x+h.l/2,h.y+h.w/2),NONE,LAC,.75,'projection','6 3')
    for hinge,side,r,d in site.leaves:
        swing(m,hinge,side,r,d)
    if site.id=='GATE':
        for d in (-1,1):
            m.poly(leaf(d,pi/2),'#ab5037',RED,1.2,'door')
            m.line([leaf(d,j*pi/80)[1] for j in range(41)],RED,.9,'door','4 2')
        m.line([(0,-8),(0,8)],RED,.9,'axis','8 3 2 3')
        for d in (-1,1):
            m.line([(d*4,-8),(d*4,8)],TEAL,1.05,'travel','6 3')
        m.poly(tc.hull((0,.6,-pi/2),(V['rear_m'],V['front_m'],V['width_m']/2)),NONE,TEAL,1.2,'vehicle')
        m.label((0,0),'净 8 000',8,TEAL)
        m.label((-10.5,-4.6),'北卫室',8.5)
    if site.id in ('SE','N'):
        q=orient(*road('SOUTH')[:2]) if site.id=='SE' else -pi/2
        d=7.5 if site.id=='N' else 7.7
        for sy in (-4,4):
            m.line([shift((0,0),q,-d,sy),shift((0,0),q,d,sy)],TEAL,1,'travel')
        m.arrow(shift((0,0),q,-d),shift((0,0),q,d),RED)
        m.label((0,0),'I30' if site.id=='SE' else 'I32',9,RED)

    if site.id=='ZHEN':
        m.line([(-25,-20),(-25,20)],GOLD,1,'travel','7 4')
        for y in (-24,0,24):
            m.poly(tc.hull((-39,y,0),(3.5,5.5,1.6)),NONE,TEAL,1,'vehicle')
        m.arrow((0,-34),(0,-15))
        m.label((0,5),'中央留空',12.5,TEAL)
    if site.id=='NIU':
        a,b,c=(pt(k) for k in ('SLUICE','OX','GIRL'))
        def ity(p,q,x):
            return mix(p,q,(x-p[0])/(q[0]-p[0]))
        line=[offset(site.key,q) for q in (ity(c,b,358),b,ity(b,a,566))]
        m.line(line,WET,3*m.s,'water')
        m.line(line,RIVER,1,'water')
        m.arrow((69,-27.2),(51,-26.1),RIVER)
        m.label((50,-26),'栏北高渠  ← 西行',11,RIVER)
    if site.id=='HAND':
        draw_horse(m,site)
    if site.id=='JIAO':
        for i in site.parts:
            if i.scope in ('board','approach'):
                object_plan(m,i)
        m.label(offset(site.key,board_point(58,-4)),'提栏西登',8.5,RED)
        m.label(offset(site.key,board_point(30)),'栈面',8.5,TEAL)
        m.label(offset(site.key,board_point(100)),'南出 I29',9,RED)
    if site.id=='FANG':
        m.arrow((-57,-40),(-76,-36))
        m.label((-62,-46),'西出交马',10,RED)
    if site.id=='DOU':
        # 西、东两口在圆岸外，不把库径误当整套水工的外接矩形。
        for k,edge,tail in [('SLUICE',(-77.5,10),(-54,7.3)),('SPILL7',(76,4),(55,3.1))]:
            a=offset(site.key,pt(k))
            m.line([tail,a,edge],WET,nodes[k]['width_m']*m.s,'water')
            m.line([tail,a,edge],RIVER,1.3,'water','8 4')
        for o in site.parts:
            if o.scope=='water' and o.row['name'] not in ('巡坝石阶','坝脚禁车石'):
                object_plan(m,o)
        for x0,x1,yy in [(-32,-52,6),(32,52,3)]:
            m.arrow((x0,yy),(x1,yy),RIVER,8)
        for k in range(8):
            t=-44+k*12
            m.line([(t,60.5),(t+9,52.5)],MUTE,.78,'hatch')
        m.line([(-26,57),(26,57)],INK,1.35,'detail')
        m.rect((-4,-64,4,-35),WET)
        m.arrow((0,-61),(0,-43),RIVER,10)
        m.marker((0,-35),'汇水谷南入',RIVER)
        m.label((0,28),'常 +86.00   /   汛 +87.00',13,RIVER)
        m.label((-45,15),'西闸  → 牛、女',12,RIVER)
        m.label((42,13),'东溢  → 岩峡',12,RIVER)
        m.label((0,42),'南坝 92 × 12    ·    巡阶自 I26 北上',12,INK)
        m.label((0,-21),'库底 +71.00    /    蓄深 15.00 m',12,RIVER)
    if site.id=='JING':
        m.arrow((5,-1.06),(22,-4.67),RIVER)
        m.label((27,-5.7),'至分泉堰',9,RIVER)
    if site.id=='LIU':
        m.arrow((-4,-35),(-4,-30),RIVER)
    if site.id=='NV':
        m.arrow((0,31),(0,23),TEAL)
        m.arrow((35,4),(35,14),RIVER)
        object_plan(m,site.single('东水院北段墙'))
    if site.id=='ROOT':
        m.marker(offset(site.key,pt('I35')),'I35 · +5')
        m.marker(offset(site.key,road('TREE')[-1]),'枝尖 +8')
    if site.id in ('ZHANG','YI','SHEN','WEI3','LOU','KUI','GUI','JI','XING','XU','FANG','JING','KANG'):
        for title,start,end,width,note in site.access:
            b=end
            if tc.within(b,box,1.1):
                m.marker(b,title+' '+fmt(width)+' m',RED,3,8.5)


def draw_horse(m,site):
    line=[offset(site.key,v) for v in road('HORSE')[-3:]]
    def crop(point,stop,half,width):
        t=min(1,half/abs(point[0]-stop[0]),width/abs(point[1]-stop[1]))
        return mix(stop,point,t)
    a,b,c=line
    u,v=crop(a,b,29,22),crop(c,b,29,22)
    m.line([u,b,v],TRACK,8*m.s,'travel')
    m.line([u,b,v],GOLD,1.3,'travel','7 4')
    m.arrow(v,b,TEAL)
    m.arrow(b,u,TEAL)
    m.marker(b,'I44  +12',RED,3,10)
    for t in (.26,.49,.72):
        q=mix(v,b,t)
        m.poly(tc.hull((*q[:2],orient(v,b)),(1.5,1.5,.65)),TEAL,DARK,1,'vehicle')


def facade(p,x,ground,hall0,scale,cut=False,side=False):
    """正投影。侧剖时取进深，梁下取成面，双坡屋脊和柱础独立量测。"""
    h=hall0
    w=(h.w if side else h.l)*scale
    y=ground-h.clear*scale
    top=ground-h.height*scale
    eave=y-.44*scale
    xs=[x+(v-(h.y if side else h.x))*scale for v in (h.depth if side else h.posts)]
    width=.42*scale
    p.rect(x-w/2,ground,w,.32*scale,INK,INK,1,'cut')
    p.line([(x-w/2-8,ground),(x+w/2+8,ground)],INK,1.4,'cut')
    if not cut and not h.opened:
        p.rect(xs[0],y,xs[-1]-xs[0],ground-y,'#f0dfbe',LAC,.8)
        for a,b in pairs(xs):
            if a<x<b:
                continue
            p.rect(a+width,y+5,b-a-2*width,ground-y-13,LITE,LAC,.82)
            for j in range(1,7):
                value=a+width+(b-a-2*width)*j/7
                p.line([(value,y+5),(value,ground-8)],LAC,.52)
    for xx in xs:
        if cut and xx not in (xs[0],xs[-1]):
            continue
        p.rect(xx-width/2,y,width,ground-y-.18*scale,LAC,INK,.85)
        p.rect(xx-.33*scale,ground-.18*scale,.66*scale,.18*scale,ROCK,INK,.6)
        for i in range(3):
            p.rect(xx-(i+2)*.125*scale,y+i*1.5,(i+2)*.25*scale,1.5,TIMBER,LAC,.48)
    p.rect(xs[0]-4,eave,xs[-1]-xs[0]+8,y-eave,TIMBER,INK,1.15,'cut')
    r=w*(.015 if side else .26)
    p.poly([(x-w/2,eave-3),(x-w*.36,eave-4),(x-r,top+2),(x+r,top+2),
            (x+w*.36,eave-4),(x+w/2,eave-3),(x+w*.46,eave+1),(x-w*.46,eave+1)],
           '#d5b690' if cut else '#355965',INK,1.25,'cut' if cut else 'building')
    p.line([(x-r-3,top),(x+r+3,top)],GOLD,2,'detail')
    if cut:
        p.line([(xs[0],eave),(x,top+4),(xs[-1],eave)],LAC,1,'cut')
        p.line([(x,top+4),(x,eave)],LAC,1.3,'cut')
        p.txt(x,(y+ground)/2,'净 '+str(round(h.clear*1000)),7.6,col=TEAL,bold=True,maxw=w-38)
    else:
        n=max(5,min(60,round(w/5)))
        for i in range(1,n):
            q=i/n-.5
            p.line([(x+2*q*r,top+3),(x+.72*w*q,eave-4)],'#769293',.53,'detail')
        if not h.opened and ((side and h.side in '东西') or (not side and h.side in '南北')):
            p.rect(x-h.door*scale/2,ground-3.8*scale,h.door*scale,3.8*scale,DARK,LAC,.85)
    p.dimy([y,ground],x+w/2+12,x+w/2+2,[str(round(h.clear*1000))])
    p.dimy([top,ground],x-w/2-12,x-w/2-2,[str(round(h.height*1000))])


def site_panel(page,box,key,den=100,extra=None,*,section=None):
    s=A.sites['F_'+key]
    x,y,w,h=box
    p=page.panel(*box,s.name+'   /   '+s.who,'1 ∶ '+str(den),s.key+'     '+s.caption)
    scale=1000/den
    ph=s.w*scale
    pw=s.l*scale
    free=h-ph-265
    need(w>=pw+166 and free>=-6,'单体图幅',(s.key,box,w-pw,free))
    if section is None:
        section=bool(s.halls and free>=s.halls[0].height*scale+58 and not extra)
    middle=153+ph/2+(0 if extra or section else free/2)
    m=Map(p,w/2+8,middle,den)
    cut={'GATE':'AB','JIAO':'A','DOU':'B','WEI':'A'}.get(key)
    if section:
        b=s.halls[0]
        cut='B' if w>=(b.l+b.w)*scale+238 else 'A'
    draw_site(m,s,cut)
    if extra:
        extra(p,ph+208,free)
    elif section:
        b=s.halls[0]
        maxw=b.l*scale+b.w*scale+238
        top=ph+210+max(0,(free-b.height*scale-54)*.42)
        gy=top+b.height*scale+38
        if w>=maxw:
            x0=(w-maxw)/2
            for i,(side,mid) in enumerate([(False,x0+60+b.l*scale/2),
                                        (True,x0+175+b.l*scale+b.w*scale/2)]):
                p.txt(mid,top+9,(b.name+' · 正投影' if not i else '进深剖面   B — B'),10,
                      col=INK,bold=True)
                facade(p,mid,gy,b,scale,side,side)
        else:
            p.txt(w/2,top+9,b.name+'   /   A — A 横剖',10,col=INK,bold=True)
            facade(p,w/2,gy,b,scale,True)
    p.rule(h-64)
    p.txt(20,h-43,f'{s.key}   ·   XYZ   {xyz(s.xyz)} m     /     外廓   {" × ".join(map(fmt,(s.l,s.w,s.h)))} m',
          9,'start',TEAL,True,w-214)
    p.txt(20,h-18,s.memo,9.1,'start',INK,False,w-42)
    p.scale(w-163,h-46,den,10)
    return p


# ------------------------ 总平与路线剖面 ------------------------
def cut_segment(a,b,rect):
    lo,hi=0,1
    for i in (0,1):
        d=b[i]-a[i]
        if abs(d)<EPS:
            if a[i]<rect[i] or a[i]>rect[i+2]:
                return None
            continue
        t,u=(rect[i]-a[i])/d,(rect[i+2]-a[i])/d
        lo=max(lo,min(t,u))
        hi=min(hi,max(t,u))
    if lo+EPS<hi:
        return mix(a,b,lo),mix(a,b,hi)


def map_border(m,box,step=100):
    p=m.p
    m.rect(box,'#f4f2e6',MUTE,1,'frame')
    x0,y0=m(box)
    x1,y1=m(box[2:])
    for x in range(ceil(box[0]/step)*step,box[2],step):
        xx,_=m((x,0))
        p.line([(xx,y0),(xx,y0+5)],MUTE,.7)
        p.line([(xx,y1-5),(xx,y1)],MUTE,.7)
        p.txt(xx,y0-11,fmt(x),8,col=MUTE)
        for y in range(ceil(box[1]/step)*step,box[3],step):
            _,yy=m((0,y))
            p.line([(xx-2,yy),(xx+2,yy)],'#b6c6c1',.58,'grid')
            p.line([(xx,yy-2),(xx,yy+2)],'#b6c6c1',.58,'grid')
    for y in range(ceil(box[1]/step)*step,box[3],step):
        _,yy=m((0,y))
        p.line([(x0,yy),(x0+6,yy)],MUTE,.8)
        p.line([(x1-6,yy),(x1,yy)],MUTE,.8)
        p.txt(x0-9,yy,fmt(y),8,'end',MUTE)


def blue(m,path,frame=None,under=False,tag=True):
    for a,b in pairs(path):
        coords=(pt(a),pt(b))
        w=min(nodes[a]['width_m'] if nodes[a].get('kind')!='pond' else nodes[b]['width_m'],
              nodes[b]['width_m'] if nodes[b].get('kind')!='pond' else nodes[a]['width_m'])
        span=cut_segment(*coords,tc.pad(frame,-w/2-1)) if frame else coords
        if not span:
            continue
        u,v=span
        if not under:
            m.line([u,v],WET,max(2,w*m.s),'water')
        m.line([u,v],RIVER,1.35,'water','6 5' if under else '')
        if distance(u,v)*m.s>22:
            m.arrow(mix(u,v,.46),mix(u,v,.57),RIVER,5)
    if tag:
        for k in path:
            if not frame or tc.within(pt(k),frame):
                m.marker(k,nodes[k]['name']+' '+fmt(z(k)),RIVER,2.8,9.2)


def overview(page,box,world,den,links,wet,notes):
    i=page.no-1
    p=page.panel(*box,MOUNTAINS[i]+'   /   分区放样与交接面','1 ∶ '+str(den),
                 '图边取世界 X、Y 米网     ·     ■ 为地标包络     /     空心点为端面中心     /     虚蓝线仅示伏流')
    midx=(world[2]+world[0])/2
    m=Map(p,p.w/2+12,123,den,midx,world[1])
    map_border(m,world)
    for line in wet:
        blue(m,line.split(),world,line.startswith(('SINK','HEAD')),False)
    for key in SITES[i]:
        b=W.rect(key)
        if not tc.within(b,world) or not tc.within(b[2:],world):
            continue
        m.rect(b,'#e4c697' if key!='F_DOU' else WET,INK,1.15)
        if key=='F_DOU':
            m.p.dot(*m(key),64*m.s,WET,RIVER,.9)
    # 分院通道向主路敞开。角栈南端、北山圆曲线均按实际轨迹续画。
    for key in SITES[i]:
        for _,a,b,width,_ in A.sites[key].access:
            aa,bb=([v+u for v,u in zip(q,pt(key))] for q in (a,b))
            edge=cut_segment(aa,bb,tc.pad(world,-6))
            if edge:
                m.line(edge,TRACK,width*m.s,'travel')
                m.line(edge,GOLD,.86,'travel')
    if i==1:
        x,y=NORTH['origin_m'][:2]
        track=[(x+u,y+v) for u,v,_ in W.out['north_poses']]
        m.line(track,TRACK,NORTH['road_m']*m.s,'travel')
        m.line(track,GOLD,.9,'travel')
    for k in ROUTES[i].split()+(['RIDGE_S'] if i==3 else []):
        line=A.net[k][-2:] if k=='RIDGE_S' and i==3 else A.net[k]
        for a,b in pairs(line):
            edge=cut_segment(a,b,tc.pad(world,-6))
            if edge:
                m.line(edge,TRACK,max(R[k]['width_m']*m.s,2.7),'travel')
                m.line(edge,RED if k=='SOUTH' else GOLD,1.1,'travel','6 4' if k=='SOUTH' else '')
    for key in SITES[i]:
        if tc.within(pt(key),world):
            m.label(key,lm[key]['name'],12.5,INK)
    for k in PORTS[i].split():
        if tc.within(pt(k),world):
            m.marker(k,k+'  '+fmt(z(k)),RIVER if k.startswith('H') else RED,3.6,10)
    for q,t in links:
        m.label(q,t,10.9,TEAL)
    for k in sorted(set(' '.join(wet).split())):
        if not k.startswith('H') or k=='HEAD':
            if tc.within(pt(k),world) and k in ('SOURCE','SINK','JET_N','WHITE','GORGE','WELL','FORK8','STONE','PLANT','SLUICE','SPILL7'):
                m.marker(k,nodes[k]['name'],RIVER,2.6,8.6)
    bottom=m(world[2:])[1]
    p.scale(p.w-158,bottom+18,den,100)
    p.txt(24,bottom+24,notes[0],10.4,'start',TEAL,True,p.w-222)
    for j,txt in enumerate(notes[1:]):
        p.txt(24,bottom+49+j*21,txt,10,'start',INK,False,p.w-46)
    need(bottom+51+max(0,len(notes)-2)*21<=p.h-6,'地图高度',(page.key,p.h,bottom))
    if i==2:
        p.rule(2110)
        p.caption(21,2143,'山腰道纵坡控制点   /   I24 至 I27',p.w-42,12)
        line=A.net['RIDGE_W']
        z0=station(line)
        p.table(21,2179,p.w-42,['点位','累计 m','世界 X, Y','Z','入坡 %'],
                [[code,fmt(z0[j]),xyz(q[:2]),fmt(q[2]),'起点' if not j else f'{100*zipz(line[j-1],q):+.3f}']
                 for j,(code,q) in enumerate(zip(
                     ['I24','西磴','祭牧','绕源北','背坡','绕源南','接仓北','仓口','关亭','猎场','入隙','营门','南转','I27'],
                     line))],[1,1.1,1.5,.8,1],31,11.4)
        p.note(2683,['累计取水平距离。正号为沿表列方向上坡，负号为下坡。'],size=10.4)
    return p


def profile(p,rect,points,labels,den,exag=1,col=GOLD,draw_ground=True,limit=None,level_step=10):
    x,y,w,h=rect
    chain=station(points)
    k=1000/den
    zz=[q[2] for q in points]
    low=min(zz)
    high=max(zz)
    need(chain[-1]*k<=w and (high-low)*k*exag<h-15,'剖面超幅',(p.key,chain[-1]*k,(high-low)*k*exag,w,h))
    x+=(w-chain[-1]*k)/2
    base=y+h-14
    pp=[(x+t*k,base-(q[2]-low)*k*exag) for t,q in zip(chain,points)]
    if draw_ground:
        p.poly([*pp,(pp[-1][0],base+14),(x,base+14)],'#d8dfd4')
    p.line([(x,base+14),(pp[-1][0],base+14)],MUTE,.86,'projection')
    p.line(pp,col,1.8,'cut')
    for j,((xx,yy),label) in enumerate(zip(pp,labels)):
        if limit is None or j in limit:
            p.line([(xx,yy),(xx,base+14)],MUTE,.72,'projection','4 3')
            p.dot(xx,yy,2.4,PAPER,col,.8)
            if label:
                p.near(xx,yy-5,label+'  '+fmt(zz[j]),9.8,col,True)
    return pp


def tube_map(page,box):
    p=page.panel(*box,'穿山平面   /   东南麓至北洞口','1 ∶ 250',
                 '折点按总控落钉。三弯以内切圆顺接，蓝绿为双向分时扫掠，方框为门址。')
    m=Map(p,90,120,250,314,897)
    map_border(m,(314,897,665,1124),50)
    for key in ('F_GATE','F_SE','F_N'):
        m.rect(W.rect(key),LITE,INK,1.35)
    for q in road('SOUTH')[1:-2]:
        m.marker(q,'折点 '+xyz(q),GOLD)
    t=A.tunnel
    m.poly(t['ring'],'#dfdfcd',INK,1.2,'travel')
    swept(m,t['poses'],t['dims'],TEAL,stride=8)
    m.line(t['poses'][::15],DARK,.85,'travel','6 3')
    for j,k in enumerate(BLACK[:-1]):
        q=tunnel_pose((k+BLACK[j+1])/2)
        m.label(q,f'B{j+1:02}   ·   {BLACK[j+1]-k:.2f} m',10,TEAL)
    for i in A.sites['F_GATE'].parts:
        if i.kind=='light' and i.scope=='tunnel':
            p.dot(*m(i.world),2.3,GOLD,LAC,.48)
    for k in 'I30 I31 I32'.split():
        m.marker(k,k+'  '+ports[k]['name']+'   '+fmt(z(k)),RED,3.1,10.4)
    for i,j in enumerate([1,3,5]):
        seg=TUNNEL[j]
        m.marker(seg.pose(seg.length/2),f'弯 {i+1}   R12',RED,2.6,9.7)
    for pos in t['results']:
        m.poly(tc.hull(pos[3],t['dims']),NONE,RED,1.6,'vehicle')
    # 在平面空白处放转弯参数，不挡洞线。
    p.caption(653,185,'圆弯放样   /   切点桩号及坡面高程',650,15)
    p.table(653,212,685,['弯位','进弯 K','出弯 K','起点 Z','终点 Z','转角'],
            [[str(i+1),fmt(t0.start),fmt(t0.start+t0.length),fmt(t0.p[2]),fmt(t0.end_z),
              f'{degrees(t0.length/t0.r):+.3f}°'] for i,t0 in enumerate(j for j in TUNNEL if j.r)],
            [1,1.7,1.7,1.5,1.5,1.7],31,11.4)
    p.note(365,['里程取圆弯实际平距。转角俯视顺时针为正。','外侧岩皮退到净宽以外，灯龛底距坡面 2.60 m，口面退 130 mm。',
                'I32 出洞向北 53 m 才到 I33。十字在地表，未从洞顶接上岭道。'],width=705,x=655,dy=24,size=11.2)
    p.scale(1205,510,250,50)
    p.caption(329,196,'净洞横断    /    K12   ·   1 ∶ 80',294,11)
    x0,y0=462,395
    p.rect(x0-82,y0-128,164,140,ROCK,INK,1.6,'cut')
    p.rect(x0-50,y0-100,100,100,SKY,INK,1.8,'cut')
    for j in range(7):
        p.line([(x0-74+21*j,y0-102),(x0-60+21*j,y0-125)],MUTE,.7,'hatch')
    p.rect(x0-20,y0-60,40,60,TEAL,DARK,.95,'vehicle')
    p.rect(x0-20,y0-65.625,40,5.625,NONE,RED,.9,'vehicle','4 2')
    p.rect(x0+51.625,y0-42,4,9.5,GOLD,LAC,.8,'cut')
    p.dimx([x0-50,x0+50],y0+34,y0+14,['8 000'])
    p.dimy([y0-100,y0],x0-99,x0-85,['8 000'])
    p.txt(x0,y0-28,'龙车',8.5,col=PAPER,bold=True)
    p.near(x0+54,y0-38,'行灯',8.5,LAC)
    p.txt(x0,y0+62,'梁下实余 2 750   ·   灯龛后退 130',9.4,col=TEAL,bold=True)
    p.txt(23,p.h-24,'金点为凹壁行灯    /    暗段按桩逐段切换    /    R12 转向时双向轮放，不在弯中交会',11,'start',INK,True,p.w-46)


def swept(m,path,dims,color,stride=6):
    # 每段取相邻姿态角点的凸包包络。只做图形简化，验算仍用原步距。
    rear,front,half=dims
    lim=ceil(len(path)/stride)
    samples=path[::stride]+[path[-1]]
    def hull(points):
        ps=sorted(set(points))
        def upper(q):
            ans=[]
            for x in q:
                while len(ans)>1:
                    a,b=ans[-2:]
                    if (b[0]-a[0])*(x[1]-b[1])-(b[1]-a[1])*(x[0]-b[0])>0:
                        break
                    ans.pop()
                ans.append(x)
            return ans[:-1]
        return upper(ps)+upper(ps[::-1])
    for aa,bb in pairs(samples):
        m.poly(hull(tc.hull(aa,dims)+tc.hull(bb,dims)),color)
    for a in (-half,half):
        for b in (-rear,front):
            m.line([shift(q,q[2],b,a) for q in samples],INK,.54,'vehicle',op=.48)


def gate_projection(p,x,y,den,cut=False):
    """横剖或南向正立面，梁底和门洞均从本体推进到纸面。"""
    sc=1000/den
    def q(a,b):
        return x+a*sc,y-b*sc
    def brick(a,b,c,d,fill,edge=INK):
        p.rect(*q(a,d),sc*(c-a),sc*(d-b),fill,edge,1.3,'cut' if cut else 'building')
    p.line([q(-18,0),q(18,0)],INK,1.8,'cut')
    for sign in (-1,1):
        lo,hi=sorted([sign*4.3,sign*16.6])
        brick(lo,0,hi,8.6,ROCK if not cut else BONE)
        if cut:
            brick(lo,4.9,hi,5.5,TIMBER)
            brick(lo,0,lo+.7,4.9,INK)
            brick(hi-.7,0,hi,4.9,INK)
            p.txt(*q((lo+hi)/2,2.25),'4 900',8.1,col=TEAL,bold=True)
            for j in range(4):
                v=lo+1+j*2.6
                p.line([q(v,5.5),q(v+1.8,8.6)],'#94a29e',.72,'hatch')
        else:
            for j in range(1,12):
                p.line([q(lo,j*.695),q(hi,j*.695)],'#89988c',.48,'hatch')
                for k in range(4):
                    v=lo+1+k*3+1.15*(j%2)
                    p.line([q(v,(j-1)*.695),q(v,j*.695)],'#89988c',.48,'hatch')
        lo,hi=sorted([sign*4,sign*4.30])
        brick(lo,.04,hi,8.2,RED)
    brick(-16.6,8.6,16.6,9.6,INK)
    for v in (-15,-10,-5,0,5,10,15):
        brick(v-.22,9.6,v+.22,14.5,LAC)
        for j in range(3):
            brick(v-.45-j*.23,13.6+.29*j,v+.45+j*.23,13.89+.29*j,TIMBER)
    brick(-16.3,14.5,16.3,15.15,LAC)
    p.poly([q(-17,15.6),q(-14,15.4),q(-8,18.72),q(8,18.72),q(14,15.4),q(17,15.6),
            q(16.2,15.15),q(-16.2,15.15)],'#355663',DARK,1.5,'cut')
    for j in range(-32,33):
        p.line([q(j*.25,18.72),q(j*.43,15.45)],'#799595',.56,'detail')
    p.line([q(-8.3,18.92),q(8.3,18.92)],GOLD,1.7)
    p.dimx([x-4*sc,x+4*sc],y+25,y+3,['8 000'])
    p.dimy([y-19*sc,y],x-17*sc-13,x-17*sc-2,['19 000'])
    p.dimy([y-LINTEL*sc,y],x+17*sc+13,x+17*sc+2,['8 600'])
    # 限界内叠加龙车横断，以车顶俯仰余量作第二道虚线。
    brick(-1.6,0,1.6,4.8,TEAL)
    p.line([q(-2.25,5.25),q(2.25,5.25)],TEAL,1.1,'vehicle','3 2')
    p.txt(*q(0,6.5),'限高 8 000',7.4,col=TEAL,bold=True)
    p.txt(*q(0,2.4),'龙车',7.8,col=PAPER,bold=True)


def gate_long(p,x,y):
    sc=12.5
    def q(s,h):
        return (x+s*sc,y-h*sc)
    a,b=zipz(*road('SOUTH')[-3:-1]),zipz(*road('SOUTH')[-2:])
    floor0=[q(-8,-8*a),q(0,0),q(8,8*b)]
    p.poly([*floor0,q(8,-1),q(-8,-1)],INK,INK,1.2,'cut')
    p.line([q(-8,LINTEL),q(8,LINTEL)],INK,1.8,'cut')
    p.rect(*q(-8,9.6),16*sc,sc,ROCK,INK,1.1,'cut')
    p.rect(*q(0,8.2),.3*sc,8.16*sc,LAC,RED,.8,'door')
    p.line([q(-8,8-8*a),q(0,8),q(8,8+8*b)],TEAL,1,'travel','5 3')
    p.rect(*q(-7.5,14.5),.6*sc,4.9*sc,LAC,INK,1,'cut')
    p.rect(*q(6.9,14.5),.6*sc,4.9*sc,LAC,INK,1,'cut')
    p.poly([q(-8,14.5),q(-8,15.1),q(0,19),q(8,15.1),q(8,14.5)],ROCK,INK,1.35,'cut')
    p.dimx([x-8*sc,x,x+8*sc],y+30,y+14,['8 000','8 000'])
    p.dimy([y-14.5*sc,y-9.6*sc],x-8*sc-10,x-8*sc-2,['4 900'])
    p.txt(*q(-4,3.7),f'{100*a:.3f}%',8.2,col=TEAL)
    p.txt(*q(4,3.7),f'{100*b:.3f}%',8.2,col=TEAL)
    p.txt(*q(0,12),'上廊',8.5,col=INK,bold=True)


def gate_details(p,y,h):
    p.rule(y)
    p.caption(25,y+31,'南向立面   /   开扇后车体投影',p.w-45,12)
    gate_projection(p,p.w/2,y+312,80)
    p.rule(y+377)
    p.caption(25,y+408,'A — A   /   值室梁横剖与门心叠投影',p.w-45,12)
    gate_projection(p,p.w/2,y+684,80,True)
    p.note(y+750,['双侧值室与望廊净高各 4 900。车道另量至石梁。',
                  '闭态门板 4 300 × 300 × 8 160，双扇向南转足 90° 后落扣。'],dy=22)


def long_tunnel(page,box):
    p=page.panel(*box,'洞道全长纵剖   /   K0 为东南麓，向西北折北展开','1 ∶ 80',
                 '横竖同尺，三行接读。K 按水平累计米数。深灰为岩体剖切，浅青为净洞，洞外地表从北口续起。')
    sc=12.5
    x0=93
    def strip(lo,hi,y0,sign):
        ks=sorted(set([lo,hi]+[v.start for v in TUNNEL if lo<v.start<hi]+
                      [q for q in [GATE_S-8,GATE_S+8] if lo<q<hi]))
        Z0=tunnel_pose(lo)[3]
        def point(s,dz=0):
            return x0+sc*(s-lo),y0-(tunnel_pose(s)[3]-Z0+dz)*sc
        # 局部加高只限关楼段；洞口到正关保留连续通车限界。
        road0=[point(t) for t in ks]
        top=[point(t,8) for t in ks]
        outer=[]
        for t in ks:
            if abs(t-GATE_S+8)<.001:
                outer.extend([point(t,10),point(t,20)])
            elif abs(t-GATE_S-8)<.001:
                outer.extend([point(t,20),point(t,10)])
            elif abs(t-GATE_S)<.001:
                outer.append(point(t,21))
            else:
                outer.append(point(t,10))
        p.poly(road0+top[::-1],SKY)
        p.poly(outer+top[::-1],ROCK,INK,1.15,'cut')
        p.poly(road0+[(x,y+10) for x,y in reversed(road0)],ROCK,INK,1.4,'cut')
        p.line(top,INK,1.8,'cut')
        p.line(road0,INK,1.8,'cut')
        for t in range(ceil(lo),floor(hi),2):
            if abs(t-GATE_S)>9:
                p.line([point(t,8),point(t+1,9.9)],'#647c7f',.58,'hatch')
        if lo<GATE_S<hi:
            xx,yy=point(GATE_S)
            p.rect(xx-8*sc,yy-19*sc,16*sc,10.4*sc,BONE,INK,1.65,'cut')
            p.rect(xx-8*sc,yy-9.6*sc,16*sc,sc,TIMBER,INK,1.35,'cut')
            p.line([(xx-8*sc,yy-14.5*sc),(xx+8*sc,yy-14.5*sc)],INK,1.5,'cut')
            p.line([point(GATE_S),point(GATE_S,19)],RED,1.35,'axis','5 3')
            p.near(xx,yy-16.5*sc,'I31   ·   关楼 19 m',10,RED)
        for o in A.sites['F_GATE'].parts:
            if o.kind=='light' and o.scope=='tunnel':
                t=int(o.row['name'].split('K')[-1])
                if lo<t<hi:
                    xx,yy=point(t,2.6)
                    p.rect(xx-3,yy-9,6,9,'#edc66f',GOLD,.8,'detail')
        for i,(u,v) in enumerate(pairs(BLACK)):
            a,b=max(u,lo),min(v,hi)
            if b<=a:
                continue
            q=point(a)
            p.line([q,point(a,8)],RED,.95,'axis','6 3')
            p.near(*point((a+b)/2,5.85),f'B{i+1:02}    ·    {fmt(b-a)} m',10.5,TEAL)
        for j,t in enumerate(ks):
            if j not in (0,len(ks)-1) and (min(t-ks[j-1],ks[j+1]-t)<6 or abs(t-GATE_S)<9):
                continue
            p.near(*point(t,-1.8),f'K {t:.3f}   /   Z {tunnel_pose(t)[3]:+.3f}',9,INK)
        for a,b in pairs(ks):
            if b-a>20:
                ratio=(tunnel_pose(b)[3]-tunnel_pose(a)[3])/(b-a)
                xx,yy=point((a+b)/2)
                p.near(xx,yy+41,f'i = {ratio*100:.3f} %',10.4,GOLD)
        xx,yy=point(hi)
        p.dimy([y0-100,y0],x0-14,x0-2,['8 000'])
        p.dimy([yy-100,yy],xx+10,xx+1,['8 000'])
        p.txt(x0,y0-157,sign,12,'start',RED,True)
    strip(0,204,362,'01    I30   /   入山')
    p.rule(434)
    strip(204,TOTAL,830,'02    K204   /   连续')
    p.rule(901)
    x=102
    base=1096
    line=road('CROSS')
    seq=station(line)
    pts=[(x+d*sc,base-zz*sc) for d,(_,_,zz) in zip(seq,line)]
    p.caption(25,937,'03   I32 见光    /    地表十字与盆地三岔',1300,14)
    p.poly(pts+[(xx,yy+16) for xx,yy in reversed(pts)],ROCK,INK,1.7,'cut')
    for j,((a,b),t) in enumerate(zip(pts,['I32   北口  ±0.000','I33   横道  +3.000','I34   三岔  ±0.000'])):
        p.line([(a,b+16),(a,b-49)],RED,1,'axis','5 2')
        p.txt(a,b-67,t,11,'middle',RED,True)
    p.dimx([q[0] for q in pts],base+50,base+24,['53 000','126 000'])
    p.txt((pts[0][0]+pts[1][0])/2,1030,'+5.660 %',10,col=GOLD)
    p.txt((pts[1][0]+pts[2][0])/2,1030,'−2.381 %',10,col=GOLD)
    p.scale(p.w-275,1086,80,15)
    p.rule(1172)
    p.table(26,1197,p.w-52,['分段','起点 / 终点','水平展开','起点 Z','终点 Z','有效净宽 × 高','工况'],
        [['山腹前段','I30 → I31',fmt(GATE_S),fmt(z('I30')),fmt(z('I31')),'8 × 8','三处 R12，洞内分段遮黑'],
         ['过关后段','I31 → I32',fmt(TOTAL-GATE_S),fmt(z('I31')),fmt(z('I32')),'8 × 8','正关双扇全开，北出口升 5 m'],
         ['地表正路','I32 → I33 → I34',fmt(seq[-1]),'0','0','8 × 7','三岔分市道、津路、朝天道']],
        [1.1,1.6,1.25,1,1,1.6,2.7],34,13)
    p.note(1362,[f'岭路与洞壁带平面净隔 {A.gaps[0]:.3f} m。岩背设实碰撞，门上开凿的楼腔不向岭道打孔。洞顶外皮为局部开挖预留，远脊不参与通行。'],size=12)


def bend_panel(page,box):
    p=page.panel(*box,'最窄弯与门心纵剖','1 ∶ 80','实线框为两向最不利姿态，分时叠画。')
    m=Map(p,p.w/2,380,80,350,1017)
    t=A.tunnel
    center=TUNNEL[5]
    q0=shift(center.p,center.a,0,center.r)
    trial=[q for q in t['poses'] if 997<q[1]<1030 and q[0]<368]
    trial=[q for q in trial if 1004<q[1] and q[0]<364]
    m.poly([shift(q,q[2],0,4) for q in trial[::3]]+[shift(q,q[2],0,-4) for q in trial[::-3]],LITE,INK,1.4)
    swept(m,trial,t['dims'],'#96c7bf',stride=4)
    m.line(trial[::5],INK,.75,'axis','7 3')
    for j,d in enumerate(t['results']):
        m.poly(tc.hull(d[3],t['dims']),NONE,RED if j==0 else TEAL,1.4,'vehicle')
        m.line([d[4],d[5]],RED,3,'vehicle')
        m.marker(d[3],('入关' if not j else '出关')+f' ≥ {d[0]:.3f} m',RED if not j else TEAL)
    m.arrow(q0,center.pose(center.length/2),RED)
    m.label(q0,'R12',10,RED)
    p.rule(628)
    p.caption(20,665,'B — B   /   南在左，北在右',p.w-45)
    gate_long(p,p.w/2,951)
    p.note(1020,[f'扣扇净宽 8.000 m。北沿实净高 {t["soffit"]:.3f} m。',
                 f'坡折估计 {t["bend"]:.3f} m，俯仰预留 0.450 m。',
                 '车顶外廓 4.800 m，洞内扣俯仰余 2.750 m。',
                 '两车仅在足长直段核横向容纳。入弯整段轮放。'],dy=24,size=10.8)
    p.scale(p.w-174,p.h-36,80,10)


def well_panel(page,box):
    p=page.panel(*box,'井泉分水   /   岩桥','分图标比','青色为净水，南支只到石潭。')
    p.caption(21,120,'01   分水堰与路渠交越     1 ∶ 500',p.w-42)
    m=Map(p,55,182,500,-926,815)
    blue(m,['WELL','FORK8','STONE'],tag=False)
    blue(m,['FORK8','PLANT'],(-920,775,-752,889),tag=False)
    m.line(road('RIDGE_S')[1:4],GOLD,7.5,'travel')
    m.line(road('RIDGE_S')[1:4],INK,.7,'travel','5 3')
    for k,t in [('WELL','井泉 +49'),('FORK8','分泉 +46'),('STONE','石潭 +12')]:
        m.marker(k,t,RIVER)
    m.label((-775,837),'东入苗圃',9,TEAL)
    x,y,zz,water,gap=W.out['hydraulic']['RIDGE_S/FORK8']
    m.marker((x,y),'岩桥',RED)
    p.scale(p.w-144,589,500,50)
    p.rule(663)
    p.caption(21,690,'02   沿桥心横越渠道     1 ∶ 80',p.w-42)
    # 斜交截面，图面为桥轴向投影。桥面坡、渠底坡同时计入。
    a,b=road('RIDGE_S')[2:4]
    v=orient(a,b)-orient(pt('FORK8'),pt('PLANT'))
    half=2/abs(sin(v))
    sc=12.5
    h=821
    def convert(q,level):
        return (p.w/2+q*sc,h-(level-44)*sc)
    def fl(q):
        return zz+q*zipz(a,b)
    def flood(q):
        return water+q*cos(v)*(nodes['PLANT']['flood_m']-nodes['FORK8']['flood_m'])/distance(pt('FORK8'),pt('PLANT'))
    bed=mix([44],[26],distance((x,y),pt('FORK8'))/distance(pt('FORK8'),pt('PLANT')))[0]
    p.poly([convert(-half,bed),convert(-half,flood(-half)),convert(half,flood(half)),convert(half,bed)],WET,RIVER,1.15,'water')
    for j in [-1,1]:
        p.poly([convert(half*j,bed),convert(half*j,fl(half*j)-1),convert(6*j,fl(6*j)-1),convert(6*j,bed)],ROCK,INK,1,'cut')
    p.poly([convert(-5,fl(-5)),convert(5,fl(5)),convert(5,fl(5)-1),convert(-5,fl(-5)-1)],LITE,INK,1.5,'cut')
    p.dimx([convert(j,44)[0] for j in (-5,5)],862,842,['10 000'])
    p.note(902,[f'板面 {zz:+.3f}，桥板厚 1.000 m。',
                f'汛水 {water:+.3f}，中心净空 {gap:.3f} m。',
                f'四角最小 {A.cross[0]:.3f} m，限值 1.000 m。',
                '引渠在祠阶北，南支另落石潭。'],dy=23,size=10.4)


def sheet_one():
    page=Page(1,'平邪山    /    南天门与朱雀七宿','洞道分段、关楼启闭、候关接送、井泉分水及下游南岸建木接口')
    a,b=page.band(1104,1840,1668)
    overview(page,a,(-1020,42,1100,1140),1250,
             [([108,440],'津路去天津'),([563,445],'朝天道去朝天桥'),([125,714],'市道西去天市'),
              ([715,131],'南岸支路'),([-150,841],'岭内山道'),([1036,738],'自角栈来')],
             ['WELL FORK8 PLANT','FORK8 STONE'],
             ['I30 入洞，I31 过关，I32 出洞。I33 先交岭路，I34 后分三路。','上岭 I27 接参宿，I28 接角栈。建木只在下游南岸接 I35。'])
    tube_map(page,b)
    a,b=page.band(1415,2760,748)
    long_tunnel(page,a)
    site_panel(page,b,'GATE',80,gate_details)
    a,b,c,d=page.band(1210,511,602,948,1407)
    a1,a2=split_box(a,'y',625,565)
    site_panel(page,a1,'SE',80)
    site_panel(page,a2,'N',80)
    bend_panel(page,b)
    site_panel(page,c,'ROOT')
    site_panel(page,d,'ZHEN')
    a,b,c,d=page.band(1080,513,925,738,1292)
    well_panel(page,a)
    site_panel(page,b,'JING')
    site_panel(page,c,'GUI')
    site_panel(page,d,'LIU')
    a,b,c=page.band(970,1320,1020,1148)
    site_panel(page,a,'XING')
    site_panel(page,b,'ZHANG')
    site_panel(page,c,'YI')
    extra_south(page)
    return page.finish()


# ------------------------ 北山 · 单轴车、西坳工场及水工 ------------------------
def cart_panel(page,box):
    p=page.panel(*box,'西段料车   /   共线起坡、让车、卸料与原路空返','1 ∶ 100',
                 '局部原点叠放总控 legacy.north。黄为有效净地，青为进返及回转，浅绿为北侧避车。红框示分时姿态。')
    n=NORTH
    m=Map(p,148,147,100)
    origin=n['origin_m']
    def loc(k):
        return (pt(k)[0]-origin[0],pt(k)[1]-origin[1])
    # 老图闭边包含避车坪及南坪，干沟避开车道。驿溪另在高台以下。
    m.poly([(3,55),(8,45),(29,36),(33,21),(53,4),(104,4),(100,13),(55,22),
            (39,32),(36,52),(28,61),(9,60)],ROCK,'#798c88',1)
    for i in range(14):
        m.line([(10+i*1.7,49-i*.9),(14+i*1.7,51-i*.9)],MUTE,.85,'detail')
    m.poly([(102,56),(111,34),(115,48),(112,55)],ROCK,INK,1)
    m.line([(111,38),(110,44),(106,54)],DARK,1.3,'detail')
    for path in [('POST_SRC','DIV','H08'),('DIV','H11')]:
        m.line([loc(q) for q in path],WET,40 if len(path)==3 else 20,'water')
        m.line([loc(q) for q in path],RIVER,1.2,'water')
    for k,label in [('POST_SRC','驿溪独泉  +27.6'),('H08','H08  入驿溪'),('H11','H11  清渠东去')]:
        m.marker(loc(k),label,RIVER,3.5,11)
    m.poly(W.out['north_ring'],TRACK,GOLD,1.65,'travel')
    for j,b in enumerate(n['walls_m']):
        m.rect(b,LITE if j<2 else ROCK,INK,1.45)
    for j,b in enumerate((n['bay_m'],n['yard_m'])):
        m.rect(b,NONE,RED,1.2,'site','9 4')
        a,y1,c,d=b
        p.dimx([m((v,0))[0] for v in (a,c)],m((a,d))[1]+34,m((a,d))[1]+4,[str((c-a)*1000)])
        p.dimy([m((0,v))[1] for v in (y1,d)],m((c,0))[0]+23,m((c,0))[0]+3,[str((d-y1)*1000)])
    for key in ('poses','loop','bay'):
        path=W.out['north_'+key]
        dims=n['empty_m'] if key=='loop' else n['loaded_m']
        swept(m,path,dims,'#68a99d' if key!='bay' else '#adcc86',stride=5)
        m.line(path[::6]+path[-1:],DARK,.9,'travel','5 3')
    for key,i in [('poses',600),('poses',W.out['north']['进场'][2]),('poses',1500),
                  ('loop',len(W.out['north_loop'])//2)]:
        pose=W.out['north_'+key][i]
        dims=n['empty_m'] if key=='loop' else n['loaded_m']
        m.poly(tc.hull(pose,dims),NONE,RED,1.45,'vehicle')
        m.poly(tc.hull(pose,(.64,.64,1.1)),DARK,RED,.8,'vehicle')
    for mark in ('dock_m','park_m'):
        m.poly(tc.hull((*n[mark],0),n['loaded_m']),NONE,RED,1.45,'vehicle')
    for k in ('I20','I57','I36'):
        m.marker(loc(k),k+'   '+fmt(z(k)),RED,3,11)
    m.rect((78.5,21,81.5,23),TIMBER,LAC,.6,'travel')
    m.rect((131.5,22,134.5,24),TIMBER,LAC,.6,'travel')
    m.line([(182,30),(187,24),(187,12)],TRACK,24,'travel')
    m.arrow((182,30),(187,24),LAC,6)
    for test in A.pack['results']:
        m.poly([(x-origin[0],y-origin[1]) for x,y in tc.hull(test[3],A.pack['dims'])],NONE,RED,1,'vehicle')
    m.label((186,24),f'驮畜转角余 {A.pack["results"][0][0]:.3f} m',9,RED)
    m.rect((182.9,34.2,185.1,37.8),TIMBER,LAC,1.2)
    for q,t in [((182,36),'驮架在坪外'),((187,14),'单列 2.4 m'),((80,15),'壁宿书库  30 × 11'),
                ((134,17),'室宿工场  18 × 10'),((133,25.5),'卸料台'),((80,39),'F_BAY  北停南过'),
                ((112,47),'隔火干沟'),((117,24),'西口 6 m'),((161,30),'空车 R10'),
                ((161,49),'F_YARD  净地'),((18,42),'西侧石壁'),((31,56),'甲弯  R12'),
                ((54,44),'乙弯  R12'),((76,28),'停稳后放行'),((133,34),'装卸位')]:
        m.label(q,t,10.6,INK)
    for center,pt0 in [((30,58),(42,58)),((54,42),(42,42))]:
        m.arrow(center,pt0,RED)
        p.dot(*m(center),2.1,RED)
    p.dimx([m((v,0))[0] for v in [0,30]],m((0,79))[1],m((0,73))[1]+3,['30 000'])
    p.dimy([m((0,v))[1] for v in [42,58]],m((48,0))[0],m((45,0))[0]+3,['16 000'])
    result=W.out['north']['进场']
    m.line([result[4],result[5]],RED,3,'vehicle')
    m.label(result[4],f'外角控制 ≥ {result[0]:.3f} m',11,RED)
    p.scale(p.w-324,896,100,20)
    p.rule(980)
    p.caption(29,1013,'01   沿车轴展开    /    平 1 ∶ 100    ·    竖 1 ∶ 50',1000,13)
    run=W.out['haul']
    elev=[(0,0,z('I20')),(30,0,z('I57')),(run-96,0,z('I36')),(run,0,z('I36'))]
    profile(p,(55,1057,p.w-110,121),elev,['I20 起坡','I57 分流','乙弯末','回转起点'],100,2)
    p.table(25,1210,p.w-50,['动作','采样数','离散最近 m','扣后下界 m','最窄姿态轴心 XY m','控制条件'],
            [[k,len(W.out['north_'+key]),f'{res[1]:.4f}',f'{res[0]:.4f}',xyz(res[3][:2]),txt]
             for k,key,txt in [('进场','poses','料尾、驾畜 5 + 5 m，宽 2.2 m'),
                               ('空返','down','卸料后尾 2 m，前 5 m'),
                               ('回转','loop','右 60°、左 300°、右 60°'),
                               ('避车','bay','上车停北，空车从南侧下山')] for res in [W.out['north'][k]]],
            [1,1.2,1.5,1.5,2.1,3],30,12)
    p.note(1391,[f'起坡 {run-96:.3f} m，按 4% 升至 +28.148。避车净隔 {W.out["pass_gap"]:.3f} m，台南卸料净隔 {W.out["dock_gap"]:.3f} m。弯道不交会，I36 起只许单列驮行。'],size=12)


def north_ridge(page,box):
    p=page.panel(*box,'驮道实坡   /   北墙止步','分图标比','I36 至 I26，驮运 2.4 × 3.5 m。山南各岔仅按各自权限接出。')
    p.caption(22,128,'沿驮道展开    /    横 1 ∶ 1500    ·    竖 1 ∶ 300',p.w-40,12)
    net=A.net['PACK']
    profile(p,(24,161,p.w-48,228),net,['I36','','石级末','','','望楼岔','I25','南脊','织院','牛栏','I26'],1500,5)
    p.rule(429)
    p.caption(22,460,'南脊   /   祭场至 I56    横竖 1 ∶ 200',610)
    pts=[(0,-1001,86)]+A.net['A_STOP']
    proj=profile(p,(35,494,594,163),pts,['南阶','驮道','I56'],200)
    xx,yy=proj[-1]
    p.rect(xx,yy-65,20,65,INK,INK,.8,'cut')
    p.near(xx+30,yy-92,'北垣无门',10,RED)
    p.table(676,463,p.w-701,['段','净宽 m','实坡 %','限坡 %'],
            [[k,fmt(R[k]['width_m']),fmt(tc.grade(A.net[k])),fmt(R[k]['grade_max_pct'])]
             for k in ('PACK','TOWER','A_STOP','CLIFF','WEAVE','OX')],[1.8,1,1,1],29,11)


def water_east_court(page,box):
    p=page.panel(*box,'水院   /   净污分收','1 ∶ 100','下图取局部水位。池沿封闭，污水满则停洗。')
    m=Map(p,65,168,100,259,-1047)
    blue(m,['GIRL','WEAVE'],tag=False)
    for obj in A.sites['F_NV'].parts:
        if obj.row['name'] in ('沉沙池','濯纱池','独立污水池','洗水落沟','隔污实堤'):
            object_plan(m,obj,True)
    m.line([(276,-1049),(276,-1029)],MUTE,4.8,'building')
    m.label((276,-1048),'东墙',8)
    m.marker((270,-1018),'清汲 +72',RIVER)
    m.arrow((270,-1015),(270,-1009),RED,5)
    p.scale(p.w-154,704,100,10)
    p.rule(749)
    p.caption(18,775,'洗水封池剖面    /    断接',p.w-36)
    x=p.w/2
    p.poly([(x-60,850),(x-60,896),(x+60,896),(x+60,850),(x+45,850),
            (x+45,886),(x-45,886),(x-45,850)],ROCK,INK,1.3,'cut')
    p.rect(x-45,874,90,12,'#ba8c77',LAC,1,'water')
    p.line([(x-152,858),(x-25,869)],RIVER,2,'water')
    p.arrow((x-25,869),(x-25,874),RIVER,2.2)
    p.txt(x,817,'池沿 +72.4   /   高液 +70.0',10,col=RED,bold=True)
    p.dimx([x-45,x+45],923,900,['9 000'])
    p.note(959,['封池底 +68.8，液面高限 +70.0。','出水口悬空，满池停洗后清运。','口底 +70.5，落差 0.5 m。净水另汲，驮运上虚宿。'],size=10)
    return p


def dam_details(page,box):
    p=page.panel(*box,'西闸、溢口与坝体','1 ∶ 80','从水工净带外皮量。西闸取水、东肩泄洪、南坡巡坝三线分开。')
    p.caption(26,129,'01   西闸顺坝正视   /   刻尺标常水',600,13)
    p.caption(598,129,'02   东肩堰顶横剖   /   无人石沟',p.w-625,13)
    def unit0(x,y,south):
        k=12.5
        def u(t,h):
            return (x+t*k,y-(h-80)*k)
        half=5 if south else 2
        bed=85.4 if south else 81
        ww=85.8 if south else 83
        high=86.6 if south else 83.8
        for side in (-1,1):
            x1,x2=sorted([side*half,side*(half+1.1)])
            p.rect(*u(x1,89),(x2-x1)*k,9*k,ROCK,INK,1.75,'cut')
        p.rect(*u(-half,bed),2*half*k,(bed-80)*k,LITE,INK,1.4,'cut')
        p.rect(*u(-half,ww),2*half*k,(ww-bed)*k,WET,RIVER,.9,'water')
        p.line([u(-half,high),u(half,high)],RIVER,1,'water','3 2')
        if not south:
            p.rect(*u(-2,88.8),4*k,4.2*k,TIMBER,LAC,1.25)
            for j in range(1,6):
                p.line([u(-2,88.8-j*.7),u(2,88.8-j*.7)],LAC,.56)
            p.line([u(0,89),u(0,92)],INK,2.1)
            p.line([u(-3.7,89.2),u(3.7,89.2)],INK,3.4)
            p.dot(*u(0,92),5,GOLD,INK,1)
        p.dimx([x-half*k,x+half*k],y+26,y+3,[str(half*2000)])
        p.dimy([u(0,89)[1],u(0,bed)[1]],x-half*k-42,x-half*k-18,[str(round((89-bed)*1000))])
        p.near(*u(half+4,ww),f'水面 {ww:+.2f}',10,RIVER)
        p.near(*u(half+4,high+1.9),f'汛 {high:+.2f}',10,RED)
        p.near(*u(0,bed-1.8),f'底 {bed:+.2f}',9,GOLD)
    unit0(265,366,False)
    unit0(833,366,True)
    p.rule(449)
    p.caption(23,485,'03   B — B 坝心纵剖   /   左北右南，坝身后另上西肩',p.w-50,13)
    x0=181
    def u(s,level):
        return x0+12.5*s,821-(level-69)*12.5
    p.poly([u(0,71),u(0,86),u(15,86),u(15,71)],WET,RIVER,1.3,'water')
    p.line([u(0,87),u(15,87)],RIVER,1,'water','7 3')
    p.poly([u(15,69),u(15,89),u(24,89),u(24,84),u(27,84),u(27,69)],ROCK,INK,1.5,'cut')
    for i in range(10):
        p.line([u(15,69+2*i),u(27 if i<8 else 24,69+2*i)],MUTE,.56,'hatch')
    p.poly([u(27,69),u(27,84),u(67,69),u(72,69)],BONE,INK,1.45,'cut')
    steps=[u(27,84)]
    for j in range(100):
        steps.extend([u(27+.4*j,84-.15*(j+1)),u(27+.4*(j+1),84-.15*(j+1))])
    p.line(steps,LAC,1.2,'travel')
    p.dimy([u(0,89)[1],u(0,69)[1]],133,175,['20 000'])
    p.dimx([u(q,0)[0] for q in (15,24,27,67,72)],849,826,['9 000','3 000','40 000','5 000'])
    for a,b,t in [(0,86,'库面 +86'),(20,89,'坝顶 +89'),(27,84,'巡坪 +84'),(72,69,'I26 +69')]:
        p.near(*u(a,b),t,10.5,TEAL if a<2 else RED)
    p.txt(852,648,'100 级  ·  150 × 400',11,col=LAC,bold=True)
    p.rule(913)
    p.caption(23,949,'04   西肩登顶与泄流分界',p.w-50,12)
    p.table(23,984,p.w-46,['处所','底 / 槛 Z','常态','汛期','运行'],
            [[nodes[k]['name'],fmt(nodes[k]['bed_m']),fmt(z(k)),fmt(nodes[k]['flood_m']),txt]
             for k,txt in [('DOU','蓄水供西闸'),('SLUICE','可关，闸板上提时通水'),('SPILL7','堰上余水往东南'),('GORGE','转东，峡上无桥'),('WHITE','低库水不挂瀑')]],
            [1.6,1.2,1,1,3],37,13)
    p.note(1242,['低库水试至 +85.30，西闸仍有落差。库面回至堰顶 +85.40 时，东沟停泄。',
                 '坝体进深 12 m，迎水侧 9 m 通高，背侧 3 m 留落坪与西肩补阶，32 级共升 5 m。',
                 '西坝肩巡阶止于上平台，岩峡与箕宿没有桥、栈桥或渡船。'],size=11,dy=25)
    p.scale(p.w-195,p.h-43,80,10)


def ridge_facade(p,y,h):
    p.rule(y)
    p.caption(23,y+30,'A — A   /   西梯与上层双窗叠投影',p.w-40,12)
    sc=12.5
    base=y+386
    x=p.w/2
    pt0=lambda u,v:(x+sc*u,base-sc*v)
    p.line([pt0(-20,0),pt0(20,0)],INK,1.8,'cut')
    for xx in (-14,14):
        p.rect(*pt0(xx-.36,10.5),.72*sc,10.5*sc,LAC,INK,1.05,'cut')
    for xx,end in [(-15,-12),(-5.4,15)]:
        p.rect(*pt0(xx,5.6),(end-xx)*sc,.52*sc,TIMBER,INK,1.05,'cut')
    p.poly([pt0(-18,11.1),pt0(-7,17.7),pt0(7,17.7),pt0(18,11.1),pt0(14,10.5),pt0(-14,10.5)],INK,INK,1,'cut')
    p.line([pt0(0,17.7),pt0(0,24)],GOLD,3,'cut')
    p.poly([pt0(0,24),pt0(4,23),pt0(0,22)],RED)
    for xx,width in ((0,9),(10,7)):
        p.rect(*pt0(xx-width/2,9.95),width*sc,3.3*sc,WET,INK,1,'cut')
    p.line([pt0(-12,0),pt0(-6,5.6)],GOLD,2.5,'cut')
    p.dimy([pt0(0,24)[1],base],x-20*sc-8,x-20*sc+3,['24 000'])
    p.txt(x+52,base-30,'下室 4 900',9,col=TEAL,bold=True)
    p.near(*pt0(0,21),'候风竿 +102',9,RED)
    p.near(*pt0(0,8.1),'北海',8.7,TEAL)
    p.near(*pt0(10,8.1),'东南',8.7,TEAL)


def channel_panel(page,box):
    p=page.panel(*box,'东坳高渠与下行驮道','分图标比','水从右向左缓降，汲水分支只下到路边，不接女宿洗水。')
    p.caption(22,126,'01   斗库至织院   /   平面 1 ∶ 400',p.w-44,14)
    m=Map(p,90,160,400,178,-1188)
    for k in ('F_DOU','F_NV','F_NIU'):
        m.rect(W.rect(k),LITE,INK,1.25)
        m.label(k,lm[k]['name'],13)
    blue(m,'NORTH_SRC DOU SLUICE OX GIRL WEAVE'.split())
    blue(m,['OX','OX_USE'])
    blue(m,['DOU','SPILL7'])
    for k in ('PACK','WEAVE','OX','CLIFF'):
        path=A.net[k][8:] if k=='PACK' else A.net[k]
        m.line(path,GOLD,2.4*m.s,'travel')
    for i in A.sites['F_NV'].parts:
        if i.row['name'] in ('路边汲水槽','汲水短管'):
            object_plan(m,i,True)
    m.marker('I26','I26 坝脚止步',RED,4,12)
    m.label((578,-958),'驮道',11,LAC)
    m.label((536,-1053),'高渠西行',11,TEAL)
    p.scale(p.w-212,790,400,50)
    p.rule(836)
    p.caption(22,875,'02   沿西闸分水纵剖    /    横 1 ∶ 400    ·    竖 1 ∶ 100',p.w-44,13)
    seq='DOU SLUICE OX GIRL WEAVE'.split()
    pts=profile(p,(56,945,p.w-112,234),[pt(k) for k in seq],
                [nodes[k]['name'] for k in seq],400,4,RIVER,False)
    for flag,col in [('bed_m',INK),('flood_m',RIVER)]:
        p.line([(x,y-(nodes[k][flag]-z(k))*10) for k,(x,y) in zip(seq,pts)],col,1.1,'water','6 4')
    p.table(23,1232,p.w-46,['支段','常水起止 Z','汛水起止 Z','平距 m','流向'],
            [[f'{u} → {v}',f'{fmt(z(u))} → {fmt(z(v))}',
              f'{fmt(nodes[u]["flood_m"])} → {fmt(nodes[v]["flood_m"])}',fmt(distance(pt(u),pt(v))),label]
             for u,v,label in [('DOU','SLUICE','向西开闸'),('SLUICE','OX','沿牧坡北沿'),('OX','OX_USE','侧管向南'),
                               ('OX','GIRL','余水继续西去'),('GIRL','WEAVE','沉沙后进水院')]],
            [2.2,1.6,1.6,1.4,2],39,13)
    p.note(1524,['实蓝为常水，虚蓝为汛水，灰线为渠底。常水与汛水分别验降，不用压力头推算流量。',
                 '驿溪南麓独泉只在 H08、H11 向驿监交接，北山司水职责不产生穿城输水管。'],size=12,dy=27)


def sheet_two():
    page=Page(2,'蛟龙山    /    石坳车路与玄武七宿','壁室转运、危楼人阶、祭场南脊、高渠分水及斗库东溢')
    a,b=page.band(717,2188,1320)
    overview(page,a,(-970,-1200,986,-774),1000,
             [([-593,-932],'单列驮道'),([100,-1048],'低鞍'),([25,-902],'墙下止步'),([916,-972],'东南无人石沟')],
             ['NORTH_SRC DOU SLUICE OX GIRL WEAVE','OX OX_USE','DOU SPILL7 GORGE','POST_SRC DIV H08','DIV H11'],
             ['I20 至 I57 起坡段由 F 放样，D 续向驿桥。I36 转驮，I26 收头。',
              '西闸出高渠，库东泄洪沟在箕宿以北折东。I56 不开门。'])
    north_ridge(page,b)
    a,b=page.band(1435,2220,1288)
    cart_panel(page,a)
    b1,b2=split_box(b,'y',703,712)
    site_panel(page,b1,'BI',80)
    site_panel(page,b2,'SHI',80)
    a,b,c,d=page.band(1140,708,1196,1018,546)
    site_panel(page,a,'WEI',80,ridge_facade)
    site_panel(page,b,'XU')
    site_panel(page,c,'NV')
    water_east_court(page,d)
    a,b=page.band(1440,2276,1232)
    site_panel(page,a,'NIU')
    dam_details(page,b)
    a,b=page.band(1645,1628,1880)
    site_panel(page,a,'DOU')
    channel_panel(page,b)
    extra_north(page)
    return page.finish()


# ------------------------ 西山 · 高坡与仓道 ------------------------
def source_view(page,box):
    p=page.panel(*box,'石罅出水与背坡腰道','分图标比','石罅在腰道东侧。平面量到渠边，剖面沿 Y = −193 m 直切。')
    p.caption(26,129,'01   崖背绕行    /    1 ∶ 200',p.w-54,14)
    m=Map(p,85,187,200,-1280,-308)
    frame=(-1280,-308,-1040,-116)
    map_border(m,frame,40)
    low=road('RIDGE_W')[3:7]
    m.poly([(-1190,-289),(-1168,-274),(-1125,-240),(-1142,-219),(-1175,-210),
            (-1172,-181),(-1127,-160),(-1157,-145),(-1213,-165),(-1198,-199),
            (-1183,-246)],ROCK,MUTE,1.45)
    for j in range(10):
        m.line([(-1175+j*2.2,-261+j*1.55),(-1162+j*2.2,-247+j*1.55)],MUTE,.75,'hatch')
    for a,b in pairs(road('RIDGE_W')):
        e=cut_segment(a,b,tc.pad(frame,-2))
        if e:
            m.line(e,TRACK,20,'travel')
            m.line(e,GOLD,1,'axis','8 3')
    a,b=pt('SOURCE'),pt('H01')
    m.poly([(a[0],a[1]-9),(b[0],b[1]-10),(b[0],b[1]+10),(a[0],a[1]+9)],WET,RIVER,1.5,'water')
    for dy in (-5,0,5):
        m.arrow((-1128,a[1]+dy),(-1096,a[1]+dy),RIVER,8)
    m.line([(-1150,-202),(-1156,-198),(-1151,-193),(-1157,-188),(-1150,-184)],INK,2.2,'cut')
    for q in low:
        m.marker(q,'Z '+fmt(q[2]),GOLD,3,10.3)
    for k in ('SOURCE','H01'):
        m.marker(k,k+'  '+fmt(z(k)),RIVER,4,11.5)
    q=tc.nearest(a,*low[:2])
    angle=orient(q,a)
    e=shift(q,angle,2)
    g=shift(a,angle,-10)
    m.line([e,g],RED,1.4,'dimension')
    for u in (e,g):
        m.line([shift(u,angle,0,1.4),shift(u,angle,0,-1.4)],RED,1.2,'dimension')
    m.label(mix(e,g,.5),f'有效水边净隔 ≥ {A.gaps[1]:.3f} m',11.6,RED)
    m.label((-1251,-244),'自娄宿来',12,TEAL)
    m.label((-1150,-132),'往胃宿',12,TEAL)
    m.label((-1090,-233),'弇山以南',12,MUTE)
    for v in (-1225,-1120):
        u=m((v,-193))
        p.line([(u[0],u[1]-8),(u[0],u[1]+8)],RED,1.8,'cut')
        p.near(u[0],u[1]-16,'A',9.5,RED)
    p.scale(p.w-252,1183,200,40)
    p.rule(1243)
    p.caption(24,1282,'02   A — A  腰道与涌水口    /    1 ∶ 100',p.w-50,14)
    x0=143
    y0=1900
    def sec(xx,h):
        return x0+10*(xx+1225),y0-10*h
    # 横向分两段接读，以免把河源和腰道的近五十米高差压缩成图例。
    p.poly([sec(-1225,51.5),sec(-1215,49),sec(-1205,49),sec(-1192,45),sec(-1181,31),
            sec(-1164,29),sec(-1157,20),sec(-1150,10),sec(-1150,-3.2),sec(-1120,-3.267),
            sec(-1120,-7),sec(-1225,-7)],ROCK,INK,1.7,'cut')
    for i in range(9):
        p.line([sec(-1220+i*6.8,36-i*1.4),sec(-1213+i*6.8,30-i*1.4)],MUTE,.9,'hatch')
    p.line([sec(-1212,49),sec(-1208,49)],GOLD,4,'travel')
    p.poly([sec(-1150,z('SOURCE')),sec(-1120,z('SOURCE')+(z('H01')-z('SOURCE'))/3),
            sec(-1120,-3.267),sec(-1150,-3.2)],WET,RIVER,1.2,'water')
    p.line([sec(-1150,.34),sec(-1120,.34-.11/3)],RIVER,.85,'water','4 4')
    p.dimy([sec(0,49)[1],sec(0,-.14)[1]],x0-42,x0-3,['49 140'])
    p.dimx([sec(x,0)[0] for x in (-1210,-1150)],1995,1973,['60 000'])
    p.line([sec(-1210,49),sec(-1210,-7)],AXIS,.72,'projection','7 5')
    for v,txt in [((-1210,49),'腰道 +49'),((-1150,-.14),'石罅 −0.14'),((-1121,-.18),'东去 H01')]:
        p.near(*sec(*v),txt,12,TEAL)
    p.scale(p.w-282,1462,100,20)
    p.note(2045,['路口轴与石罅轴东西相隔 60 m，高差 49.14 m。有效边最短连线另见上图。',
                 '水边净隔按全段取较大水宽 20 m，腰道宽 4 m，仅在背后高坡绕行。'],
           size=12.1,dy=28)
    p.rule(2107)
    p.caption(24,2145,'03   SOURCE 至 H01 纵剖及东界实口    /    1 ∶ 100',p.w-52,13.5)
    y0=2259
    x0=208
    q=lambda xx,h:(x0+10*(xx+1150),y0-10*h)
    p.poly([q(-1150,-3.2),q(-1060,-3.4),q(-1060,-7),q(-1150,-7)],ROCK,INK,1.5,'cut')
    p.poly([q(a[0],a[2]),q(b[0],b[2]),q(b[0],nodes['H01']['bed_m']),q(a[0],nodes['SOURCE']['bed_m'])],
           WET,RIVER,1.25,'water')
    p.line([q(-1150,.34),q(-1060,.23)],RIVER,.82,'water','6 4')
    for i in (-1130,-1100,-1078):
        p.arrow(q(i,-1.6),q(i+9,-1.6),RIVER,1.15,6)
    p.dimx([q(-1150,0)[0],q(-1060,0)[0]],2364,2334,['90 000'])
    p.txt(207,2213,'石罅出水  −0.140',11,col=TEAL,bold=True)
    p.txt(1107,2213,'H01  −0.280',11,col=TEAL,bold=True)
    p.txt(670,2213,'水面坡降 0.156 %',11,col=TEAL,bold=True)
    # H01 过界口的四角下缘取渠底，顶缘仅为交接范围。
    x=268
    p.rect(x-140,2545,280,31,ROCK,INK,1.35,'cut')
    for off in (-140,100):
        p.rect(x+off,2481,40,64,ROCK,INK,1.2,'cut')
    p.rect(x-100,2513.8,200,31.2,WET,RIVER,.9,'water')
    p.rect(x-100,2500.7,200,44.3,NONE,RED,1.05,'projection','7 4')
    p.line([(x-100,2508.7),(x+100,2508.7)],RIVER,.92,'water','5 3')
    p.dimy([2500.7,2545],95,124,['4 430'])
    p.dimx([x-100,x+100],2607,2580,['20 000'])
    p.txt(x,2448,'H01    /    横断，北在左',12,col=TEAL,bold=True)
    p.table(483,2435,812,['控制点','X / Y m','床底 Z','常水 Z','汛水 Z','水带 m'],
            [[k,xyz(pt(k)[:2]),fmt(nodes[k]['bed_m']),fmt(z(k)),fmt(nodes[k]['flood_m']),fmt(nodes[k]['width_m'])]
             for k in ('SOURCE','H01','FERRY')],[1.3,2,1,1,1,1],38,12.2)
    p.note(2663,['H01 只把水交给瑶池区。口顶 +1.03，汛期剩余 800 mm。往天市先下 I21，西渡船不作车桥。'],
           size=11.7,width=1060)
    p.scale(1102,2668,100,15)


def shoulder_panel(page,box):
    p=page.panel(*box,'奎壁上下口   /   双阙归属','1 ∶ 500','I18 接露天金阶。I19 从西磴上段西折。')
    m=Map(p,61,128,500,-1180,-977)
    for name in ('F_KUI','D_SW','D_NE'):
        m.rect(W.rect(name),LITE if name=='F_KUI' else SOFT,INK,1.12)
        m.label(name,lm[name]['name'],10.5)
    for name in ['WEST_F','GOLD','SHOULDER']:
        m.line(road(name),GOLD,6 if name=='SHOULDER' else 10,'travel')
    m.line(road('WEST')[:2],TIMBER,6,'travel')
    m.line(road('RIDGE_W')[:2],TEAL,6,'travel')
    m.line([pt('I24'),[-1113,-798]],TEAL,4,'travel')
    m.line([(-1060,-962),(-1060,-728)],RED,.92,'site','7 4')
    for k in ('I18','I19','I24','I39','I40'):
        m.marker(k,k+' '+fmt(z(k)),RED,3.4,10)
    m.label((-1130,-903),'TG-F',12.6,MUTE)
    m.label((-962,-911),'TG-D',12.6,MUTE)
    p.scale(p.w-155,597,500,50)
    p.rule(660)
    p.note(683,['两阙仅为定位参照。守将分属奎、壁两肩，山口保持露天。','向南绕刻崖，经娄宿到石罅背面。'],size=10.4,dy=24)
    p.rule(750)
    p.caption(23,785,'接西磴   /   I19 向西上腰道   ·   1 ∶ 100',675,11.6)
    p.poly([(167,958),(407,918),(407,927),(167,967)],ROCK,INK,1.5,'cut')
    p.dimx([167,407],1006,975,['24 000'])
    p.dimy([918,958],458,419,['4 000'])
    p.txt(167,914,'I19  +30',10.5,col=TEAL,bold=True)
    p.txt(407,880,'折点 +34',10.5,col=TEAL,bold=True)
    p.txt(590,914,'实坡 +16.667 %',11.4,col=GOLD,bold=True)
    p.txt(23,1059,'肩段只至折点，径向北折到 I24，另沿岔径到哨亭。',10.4,'start',INK,True)
    p.scale(574,1056,100,10)


def grain_detail(page,box):
    p=page.panel(*box,'西仓架空层与东门','1 ∶ 80','上部以成面为准。石墩托板，门内侧留出转身与分仓过道。')
    s=A.sites['F_WEI3']
    h=s.halls[0]
    k=12.5
    p.caption(26,124,'01   板下基础平面    /    西仓揭板',p.w-58,13)
    m=Map(p,p.w/2,601,80,h.x,h.y)
    m.rect((h.x-28,-33,h.x+28,33),BONE,INK,1.35)
    xs=[-51+i*9.6 for i in range(6)]
    ys=[-27.5+i*11 for i in range(6)]
    frame_axes(m,s,xs,ys,(h.x-28,-33,h.x+28,33),True)
    for o in s.parts:
        if o.scope=='under':
            object_plan(m,o)
    for j in range(5):
        m.arrow((-48,-22+j*11),(-14,-22+j*11),TEAL)
    m.label((-27,0),'通风层净 880',11.6,TEAL)
    p.caption(24,1111,'02   东向正立面  /  虚线标架空层地坪',p.w-52,13)
    facade(p,p.w/2,1346,h,k,False,True)
    p.line([(p.w/2-33*k,1361),(p.w/2+33*k,1361)],MUTE,.95,'projection','6 3')
    for yy in ys:
        p.rect(p.w/2+yy*k-6.875,1350,13.75,11,ROCK,INK,.9,'cut')
    p.note(1406,['六行六列，墩顶 +28.880，木板厚 320，仓面 +29.200。东门开足净 5 000，檐下 4 900。'],size=11)
    p.scale(p.w-190,1240,80,10)


def grain_slope(page,box):
    p=page.panel(*box,'出粮两路与防潮节点','分图标比','从仓东口走平段，遇山腰道后分南送与东下。')
    p.caption(22,123,'01   东下至 I21     /     1 ∶ 100',p.w-45,12)
    seq=A.net['GRAIN']
    pp=profile(p,(39,188,p.w-78,118),seq,['东门','腰道岔','I21'],100)
    p.dimx([q[0] for q in pp],346,314,[str(round(distance(a,b)*1000)) for a,b in pairs(seq)])
    p.note(385,[f'本区段坡度 {tc.grade(seq):.3f}%。I21 后由天市区承接。','行粮以人挑、驮运为限，御驾 8% 不适用此坡。'],size=10.3)
    p.rule(454)
    p.caption(22,490,'02   南送参宿    /    横 1 ∶ 1500，竖 1 ∶ 300',p.w-48,12)
    seq=road('RIDGE_W')[7:12]
    profile(p,(45,562,p.w-90,161),seq,['胃','昴','毕','觜','参'],1500,5)
    p.rule(798)
    p.caption(22,838,'03   墩脚、门槛及东阶     /     1 ∶ 50',p.w-45,12)
    x=104
    u=lambda a,b:(x+20*a,1132-20*b)
    for i in range(2):
        p.rect(*u(i*9.6,.88),22,17.6,ROCK,INK,1.35,'cut')
    p.rect(*u(0,1.2),320,6.4,TIMBER,INK,1.35,'cut')
    p.rect(*u(13,6.1),9,98,LAC,INK,1.3,'cut')
    p.rect(*u(11,6.54),94,8.8,TIMBER,INK,1.3,'cut')
    steps=[u(16,1.2)]
    for i in range(8):
        steps.extend([u(16+i*.48,1.2-(i+1)*.15),u(16+(i+1)*.48,1.2-(i+1)*.15)])
    p.poly(steps+[u(16,0)],LITE,INK,1.1,'cut')
    p.line([u(-1,0),u(22,0)],INK,1.5,'cut')
    p.dimx([u(q,0)[0] for q in (0,9.6,16,19.84)],1174,1140,['9 600','6 400','3 840'])
    p.dimy([u(0,6.1)[1],u(0,1.2)[1]],x-18,x-3,['4 900'])
    p.near(*u(3,1.2),'仓面 +29.2',10,TEAL)
    p.near(*u(19,0),'晒场 +28',10,TEAL)
    p.scale(p.w-210,1225,50,8)
    p.note(1290,['八级踏步 150 × 480。仓内东门北立镇仓土符，南置总账。','坡口关闭时可沿腰道南北往来，不能翻越石罅取直。'],dy=25,size=10.6)


def camp_extra(p,y,h):
    p.rule(y)
    p.caption(24,y+34,'营东交粮    /    门外接南坡与参井西南鞍     1 ∶ 250',p.w-55,12)
    m=Map(p,130,y+117,250,-1090,699)
    m.line(road('RIDGE_W')[11:],TRACK,16,'travel')
    m.line(road('RIDGE_W')[11:],GOLD,1.05,'travel','8 3')
    m.line([(-1069,712),(-1069,718)],INK,6,'cut')
    m.line([(-1069,726),(-1069,735)],INK,6,'cut')
    m.arrow((-1064,722),(-1076,722),TEAL)
    for o in A.sites['F_SHEN'].parts:
        if o.scope=='approach':
            object_plan(m,o,True)
    m.marker('I27','I27   +50',RED)
    m.label((-1069,727),'东门 8 m')
    m.label((-1064,768),'转坡 +52')
    m.label((-998,833),'向井宿泉谷',10,TEAL)


def sheet_three():
    page=Page(3,'劲草山    /    河源高坡与白虎七宿','奎壁双肩、郊祀牧地、石罅绕行、胃仓收贮及参井鞍部交粮')
    a,b,c=page.band(2732,688,1468,1332)
    overview(page,a,(-1300,-992,-724,866),1000,[([-1160,-200],'河源'),([-975,-115],'仓道往南岸'),
                ([-1200,34],'向南运粮'),([-1058,390],'东绕石梁')],['SOURCE H01 FERRY'],
             ['I19 接西磴，I21 下仓道。','南出 I27，从泉眼北侧进井宿。'])
    b1,b2=split_box(b,'y',1610,1102)
    site_panel(page,b1,'LOU')
    d,e=split_box(b2,'x',690,758)
    site_panel(page,d,'KUI',100)
    shoulder_panel(page,e)
    source_view(page,c)
    a,b,c=page.band(1465,1450,1258,780)
    site_panel(page,a,'WEI3')
    grain_detail(page,b)
    grain_slope(page,c)
    a,b,c=page.band(1800,1098,872,1518)
    site_panel(page,a,'BI2')
    b1,b2=split_box(b,'y',825,955)
    site_panel(page,b1,'MAO')
    site_panel(page,b2,'ZI')
    site_panel(page,c,'SHEN',100,camp_extra)
    extra_west(page)
    return page.finish()


# ------------------------ 东山 · 交马、崖栈、两条水路 ------------------------
def exchange(page,box):
    p=page.panel(*box,'房宿出马与草谷卸棚','分图标比','靠北先卸谷。南侧登记，西行经 I17 接太微北墙外巡道。')
    p.caption(22,125,'01   交接面实线   /   1 ∶ 200',p.w-48,12)
    m=Map(p,66,200,200,902,-619)
    m.rect(W.rect('F_HAND'),LITE,MUTE,1.1)
    m.rect((1032,-583,1076,-488),LEAF,MUTE,1.1)
    m.line(road('HORSE')[-3:],TRACK,40,'travel')
    m.line(road('HORSE')[-3:],INK,1.15,'axis','6 3')
    m.line(road('RIDGE_E')[6:10],TIMBER,20,'travel')
    m.line(road('RIDGE_E')[6:10],LAC,1,'axis','6 3')
    for test in A.herd['results'][:1]:
        m.poly(tc.hull(test[3],A.herd['dims']),NONE,RED,1.5,'vehicle')
        m.line([test[4],test[5]],RED,1.4,'vehicle')
        m.label(test[4],f'马身外缘余 {test[0]:.3f} m',9,RED)
    m.arrow((1004,-542),(985,-548),TEAL)
    m.arrow((956,-562),(936,-572),TEAL)
    m.arrow((1009,-616),(997,-589),LAC)
    s=A.sites['F_HAND']
    for item in s.parts:
        if item.kind!='yard':
            object_plan(m,item,True,labels=True)
    for k in ('I17','I44'):
        m.marker(k,k+'   +'+fmt(z(k)),RED,4,11)
    m.label((1047,-529),'西口 +16',11,TEAL)
    m.label((1020,-604),'草谷南下',10,LAC)
    p.scale(p.w-189,810,200,30)
    p.rule(899)
    p.caption(21,939,'02   批次出马纵坡    /    横 1 ∶ 200，竖 1 ∶ 100',p.w-45)
    seq=road('HORSE')[-3:][::-1]
    profile(p,(37,995,p.w-74,153),seq,['西口','I44','I17'],200,2)
    p.note(1192,[f'轮牧路宽 8 m、净高 7 m。F 段最大实坡 {tc.grade(seq):.3f}%。',
                 '成批引出，点验时另留马队在场内。草谷卸棚北置，不占路口。',
                 '交由 TG-B 后绕太微北墙，经三台、文昌和驿道到监北门。'],dy=25,size=11.2)


def beacon_details(p,y,h):
    p.rule(y)
    p.caption(25,y+29,'A — A   /   烽台东西剖面     1 ∶ 80',p.w-50,12)
    x0=p.w/2
    base=y+309
    q=lambda u,b:(x0+12.5*u,base-12.5*b)
    p.rect(*q(-12,6),400,75,ROCK,INK,1.6,'cut')
    for j in range(1,8):
        p.line([q(-12,.75*j),q(20,.75*j)],MUTE,.65,'hatch')
    stairs=[q(-24,0)]
    for j in range(40):
        stairs.extend([q(-24+j*.3,(j+1)*.15),q(-24+(j+1)*.3,(j+1)*.15)])
    p.poly(stairs+[q(-12,0)],BONE,INK,1.35,'cut')
    p.poly([q(4.5,6),q(4.5,8.4),q(5.5,8.4),q(5.8,7),q(10.2,7),
            q(10.5,8.4),q(11.5,8.4),q(11.5,6)],LAC,INK,1.35,'cut')
    p.line([q(14,6),q(14,18.4)],INK,4.5,'building')
    p.poly([q(14,18.4),q(19,17),q(14,16)],RED)
    p.dimx([q(v,0)[0] for v in (-24,-12,20)],base+27,base+4,['12 000','32 000'])
    p.dimy([base-75,base],x0+295,x0+255,['6 000'])
    p.txt(*q(-17,9),'40 × 150',9.6,col=TEAL,bold=True)
    p.txt(*q(8,10.4),'灶 +54.4',10,col=RED,bold=True)
    p.near(*q(14,18.4),'竿顶 +64.4',10,LAC)


def board_parts(page,box):
    p=page.panel(*box,'角宿栈道   /   梁、撑、锚与护栏','1 ∶ 50','法向向东为临海。横梁逐排入岩，栈面在两道护栏内按四米净带放行。')
    p.caption(23,129,'01   沿崖侧立面   /   南端末十跨，沿真实坡向展开',p.w-49,14)
    k=20
    def coord(t,dy=0):
        return (p.w/2+k*(t-100),314-k*((t-80)*TILT+dy))
    for i in range(20,31):
        t=i*4
        p.rect(*coord(t-.17,-.28),.34*k,.58*k,TIMBER,INK,1.1,'cut')
        p.rect(*coord(t-.08,1.3),.16*k,1.3*k,LAC,INK,.74,'building')
        p.line([coord(t,-.86),coord(t,-3.86)],LAC,4,'building')
        p.line([coord(t,-.86),coord(t,-3.86)],GOLD,1.6,'building')
        p.dot(*coord(t,-3.86),2.8,INK)
        p.axis(coord(t)[0],223,str(i))
    for h,sw,col in [(1.24,3.6,LAC),(.62,1.6,TIMBER),(-.08,3.2,GOLD),(-.22,2.4,LAC)]:
        p.line([coord(80,h),coord(120,h)],col,sw,'building')
    p.dimx([coord(t)[0] for t in range(80,121,4)],425,400,['4 000']*10)
    p.dimx([coord(80)[0],coord(120)[0]],463,433,['40 000'])
    p.txt(p.w/2,171,f'K80  Z {board_point(80)[2]:+.3f}     →     I29  Z {z("I29"):+.3f}     /     i = {TILT*100:.3f}%',
          12,col=TEAL,bold=True)
    p.scale(p.w-185,431,50,6)
    p.rule(505)
    p.caption(23,543,'02   A — A 横断     1 ∶ 50',440,13)
    p.caption(520,543,'03   岩锚节点     1 ∶ 10',500,13)
    p.caption(1055,543,'04   栏柱与压条     1 ∶ 10',p.w-1080,13)
    # 横断面
    def q(x,z0):
        return (262+20*x,750-20*z0)
    p.poly([q(-6,5.6),q(-2.2,5.6),q(-2.2,-4.6),q(-6,-4.6)],ROCK,INK,1.5,'cut')
    for j in range(10):
        p.line([q(-5.8,5.2-j),q(-4.4,4.3-j)],MUTE,.55,'hatch')
    p.rect(*q(-2.2,0),88,3.2,TRACK,INK,.85,'cut')
    p.rect(*q(-3.6,-.28),116,11.6,TIMBER,INK,1,'cut')
    p.rect(*q(-2.52,-.86),6.4,62.4,LAC,INK,.94,'cut')
    p.line([q(-2.2,-3.86),q(1.8,-.86)],LAC,6.6,'cut')
    for side in (-1,1):
        u=side*2.1
        p.rect(*q(u-.08,1.3),3.2,26,TIMBER,INK,.72,'cut')
        p.rect(*q(side*1.47-.16,-.16),6.4,2.4,GOLD,INK,.62,'cut')
    for dz in (-.52,-3.52):
        p.line([q(-4,dz),q(-2,dz)],INK,1.24,'cut')
    p.dimx([q(v,0)[0] for v in (-2,2)],656,719,['4 000'])
    p.dimx([q(v,0)[0] for v in (-2.2,2.2)],881,842,['4 400'])
    p.dimy([q(0,1.3)[1],750],359,315,['1 300'])
    p.dimy([q(0,-.52)[1],q(0,-3.52)[1]],359,315,['3 000'])
    p.txt(254,608,'岩侧   ←   栈面   →   海侧',11,col=TEAL,bold=True)
    # 端头局部 1:10，穿梁与岩面
    x0=829
    y0=735
    p.rect(x0-240,y0-98,240,206,ROCK,INK,1.6,'cut')
    for j in range(10):
        p.line([(x0-236+21*j,y0-57),(x0-201+21*j,y0-94)],MUTE,.72,'hatch')
    p.rect(x0-140,y0-24,272,58,TIMBER,INK,1.45,'cut')
    p.rect(x0-180,y0-2.6,200,5.2,INK,DARK,.64,'cut')
    p.rect(x0,y0-16,4.2,32,INK,DARK,.86,'cut')
    p.rect(x0+4.2,y0-6,9,12,GOLD,DARK,.82,'cut')
    p.dimx([x0-180,x0],y0+145,y0+112,['1 800'])
    p.near(x0-74,y0-9,'Ø52',10,INK)
    p.near(x0+22,y0,'42 厚垫板',10,RED)
    p.near(x0-92,y0+72,'岩内锚固',10,INK)
    p.dimy([y0-24,y0+34],x0+157,x0+136,['580'])
    # 栏顶和栈板端
    x0=1244
    p.rect(x0-102,806,144,16,LITE,INK,1.25,'cut')
    p.rect(x0-58,822,32,12,TIMBER,LAC,.85,'cut')
    p.rect(x0-72,834,114,58,TIMBER,INK,1.25,'cut')
    p.rect(x0+24,676,16,130,LAC,INK,.88,'cut')
    p.rect(x0+24,676,16,18,GOLD,INK,.85,'cut')
    p.rect(x0+27,740,10,8,TIMBER,INK,.8,'cut')
    p.dimy([676,806],x0+76,x0+44,['1 300'])
    p.dimx([x0+24,x0+40],647,670,['160'])
    for yy,text,dy in [(781,'铺板 160',812),(839,'纵枋 320 × 120',828),(893,'横梁 340 × 580',860)]:
        p.txt(1106,yy,text,9.2,'end',LAC,True)
        p.line([(1113,yy),(1123,yy),(x0-46,dy)],LAC,.66,'leader')
        p.dot(x0-46,dy,1.7,INK)
    p.rule(946)
    p.caption(24,985,'05   一跨试载    /    关卡构件假设',p.w-48,13)
    v=A.board
    p.table(24,1023,p.w-48,['验算','输入','实算','采用条件'],
            [['通行带','护栏内边逐跨反算',f'{v["clear"]:.3f} m','净带 4.000，安装余量不计入接面'],
             ['竖向反力','面载 5 kN/m²，另加端载 12 kN',f'{v["F"]:.2f} kN','4.4 × 4.0 m 一跨，支撑不分担'],
             ['固端弯矩','均载臂 2.2 m，集中臂 4.2 m',f'{v["M"]:.2f} kN·m','梁抗弯按无撑悬臂上界'],
             ['梁缘应力','截面模量 bh² / 6',f'{v["S"]:.3f} MPa','项目假设上限 16 MPa'],
             ['上排拉力','上下排距 3 m，上排双锚',f'{v["T"]:.3f} kN / 支','假设抗拔 65，抗剪 45 kN / 支'],
             ['拉剪组合','(T / 65)² + (V / 45)²',f'{v["ratio"]:.3f}','小于 1，少上排一支不通过']],
            [1.3,2.6,1.6,3.1],47,14)
    p.note(1407,['桩零至 I29 共 120 m，30 跨、31 排。横梁端入岩 1.4 m，锚杆有效嵌固 1.8 m，双排各两支。',
                 '栈板连续顺坡。+39 为角木蛟守台基面，下层通行面从 +32.831 升到 +34，二者分别切层。',
                 '作用值、抗力与拉剪式是本作试算输入。仅据此筛选白盒尺寸，未校核真实岩体、连接疲劳或木材缺陷。'],
           dy=32,size=12)
    p.scale(p.w-282,1584,50,10)
    return p


def gorge(page,box):
    p=page.panel(*box,'北段  W7   /   斗箕岩峡纵剖与白瀑落海','1 ∶ 100',
                 '由斗宿库心至箕北断崖，两行在 GORGE 接读。水平与竖向同尺。沟底无人，坝脚驮道不跨峡。')
    chain='DOU SPILL7 GORGE LIP WHITE'.split()
    sea=W.waters['W1']['sea']
    def strip(keys,x0,datum,floor0):
        horizontal=station([pt(k) for k in keys])
        xs=[x0+u*10 for u in horizontal]
        levels=[(x,datum-z(k)*10) for x,k in zip(xs,keys)]
        high=[(x,datum-10*nodes[k]['flood_m']) for x,k in zip(xs,keys)]
        low=[(x,datum-10*nodes[k]['bed_m']) for x,k in zip(xs,keys)]
        falls=keys[-1]=='WHITE'
        contour=low
        if falls:
            edge,y=levels[-2]
            xx,yy=levels[-1]
            contour=low[:-1]+[(edge+53,datum-420),(edge+116,datum+180),
                              (edge+165,datum+630),low[-1]]
        p.poly(contour+[(xs[-1],floor0),(xs[0],floor0)],ROCK,INK,1.65,'cut')
        open_count=len(keys)-int(falls)
        p.poly(levels[:open_count]+low[:open_count][::-1],WET,RIVER,1.25,'water')
        p.line(high[:open_count],RIVER,1.35,'water','9 5')
        for a,b in pairs(levels[:open_count]):
            p.arrow(mix(a,b,.53),mix(a,b,.61),RIVER,1.52,8)
        if falls:
            sea_y=datum-10*sea['surface_m']
            sea_hi=datum-10*sea['high_m']
            p.poly([(edge+228,sea_y),(p.w-72,sea_y),(p.w-72,floor0),(xx,floor0),low[-1],
                    (edge+228,sea_y+15)],WET,RIVER,1.2,'water')
            p.line([(edge+228,sea_hi),(p.w-72,sea_hi)],TEAL,1.12,'water','8 4')
            fall=[(edge+(xx-edge)*j/72,y+(yy-y)*(j/72)**2) for j in range(73)]
            p.line(fall,WET,21,'water')
            p.line(fall,RIVER,1.85,'water')
            p.near(edge+398,datum+144,'自由跌水',15,RIVER)
            p.near(edge+451,sea_hi-82,'高潮 −67    /    常海面 −68',13,RIVER)
            p.dimy([y,yy],p.w-94,p.w-136,['122 000'])
        for j,((xx,yy),k) in enumerate(zip(levels,keys)):
            p.line([(xx,yy+12),(xx,floor0+16)],MUTE,.85,'projection','9 5')
            p.dot(xx,yy,4.5,RED)
            p.near(xx,yy-38,f'{k}    {nodes[k]["name"]}   {z(k):+.2f}',14,INK)
            if k!='WHITE':
                p.near(xx+52,low[j][1]+33,f'底 {nodes[k]["bed_m"]:+.2f}',11,INK)
        p.dimx(xs,floor0+36,floor0+18,[str(round(1000*(b-a))) for a,b in pairs(horizontal)])
    p.caption(30,127,'甲段    /    库心、东肩溢堰、峡中转折点',1640,15)
    strip(chain[:3],196,1093,555)
    p.table(2990,193,493,['工况','库水 Z','结果'],
            [['低库水','+85.30','停泄'],['回至槛顶','+85.40','停泄'],['常态','+86.00','出水'],['汛期','+87.00','出水']],
            [1.1,1.1,1],43,13.4)
    p.note(454,['实堰底 +85.40，越堰水走东南石沟。',
               '西闸另供牛宿、女宿，不从此处取水。'],width=485,x=2992,size=12.4,dy=28)
    p.scale(3115,559,100,30)
    p.rule(646)
    p.caption(30,690,'乙段    /    岩峡向东，至箕北断崖离壁落海',1680,15)
    strip(chain[2:],164,1507,2342)
    for i in range(36):
        u=238+i*67
        p.line([(u,1126+20*(i%4)),(u+35,1152+20*(i%4)),(u+52,1188+20*(i%4))],'#809995',.86,'hatch')
    # 沿峡轴的石梁切口，按扬场中轴 X = F_JI.x 作南北剖。
    p.caption(354,1325,'丙段    /    南北横断，左北右南   ·   X = 1 108 m   ·   同尺',1510,15)
    station0,high,rock=A.bank
    y0=2163
    def q(y,level):
        return (535+10*(y+930),y0-10*level)
    yc=station0[1]
    half=nodes['GORGE']['width_m']/2/abs(cos(orient(pt('GORGE'),pt('LIP'))))
    profile0=[q(yc-20,66),q(yc-half,63),q(yc-half,rock),q(yc+half,rock),q(yc+half,63),
              q(-872,66),q(-858,66),q(-847,56),q(-820,56)]
    p.poly(profile0+[q(-820,42),q(yc-20,42)],BONE,INK,1.6,'cut')
    p.poly([q(yc-half,station0[2]),q(yc+half,station0[2]),q(yc+half,rock),q(yc-half,rock)],WET,RIVER,1.3,'water')
    p.line([q(yc-half,high),q(yc+half,high)],TEAL,1.3,'water','6 3')
    p.rect(*q(-846.5,57.3),50,53,ROCK,INK,1.4,'cut')
    p.rect(*q(-841.5,56),215,6,TRACK,INK,.8,'cut')
    for y,e,t in [(yc,high,f'峡中汛水 {high:+.3f}'),(-865,66,'石梁 +66'),(-844,57.3,'北坎 +57.30'),(-826,56,'箕场 +56')]:
        xx,yy=q(y,e)
        p.line([(xx,yy-3),(xx,yy-66)],MUTE,.82,'leader')
        p.near(xx,yy-86,t,13,INK)
    p.dimx([q(y,42)[0] for y in (yc-half,yc+half,-872,-858,-847,-820)],1791,1748,
           [str(round(2000*half)),str(round(1000*(-872-yc-half))),'14 000','11 000','27 000'])
    p.txt(489,1851,'峡上无桥，北坎无下峡阶。南沿接卸谷棚，草谷从西南角下送。',13,'start',INK,True)
    p.table(1881,1370,650,['节点','床底 Z','常水 Z','汛水 Z'],
            [[k,fmt(nodes[k]['bed_m']),fmt(z(k)),fmt(nodes[k]['flood_m'])] for k in chain],
            [1.5,1,1,1],49,14)
    p.note(1738,['北端仅接 W7。白瀑水口独立落海。',
                '海泉出自氐亢岩下，另见分图 13。',
                '虚线为汛水面，白瀑曲线只画离崖方向。'],width=659,x=1881,size=13,dy=33)
    p.scale(2042,1983,100,30)
    p.note(2443,['甲、乙段以水力控制点折展，丙段宽度沿南北切线读取。埋深与中轴标高由上下游控制点线性插入。坡体外形供白盒造型。'],size=12.5)
    p.scale(p.w-403,2451,100,30)


def sink(page,box):
    p=page.panel(*box,'南段  W1   /   氐亢伏口、地下跌潭与海下分泉','1 ∶ 100',
                 '与北端泄洪沟分开剖切。沿 SINK 至 HEAD 后分隙折展。压头用虚线，实体岩盖用粗线，均不生成导航。')
    k=10
    x0=142
    y0=484
    seq=['SINK','CAVE','HEAD','JET_N']
    lengths=station([pt(i) for i in seq])
    line=[(x0+k*d,y0-k*z(q)) for q,d in zip(seq,lengths)]
    bottom=[(x,y0-k*nodes[q]['bed_m']) for q,(x,_) in zip(seq,line)]
    sea=W.waters['W1']['sea']
    x,y,rz,flood,gap=W.out['hydraulic']['RIDGE_E/SINK']
    cover_x=x0+distance((x,y),pt('SINK'))*k
    # 山包轮廓只在西巡道交点及海崖处受约束。
    sea_x=line[2][0]+(line[-1][0]-line[2][0])*(sea['cliff_x_m']-pt('HEAD')[0])/(pt('JET_N')[0]-pt('HEAD')[0])
    crown=y0-k*sea['rock_crown_m']
    shore=y0-k*sea['surface_m']
    ridge=[(x0,465),(x0+120,430),(x0+240,272),(cover_x-49,y0-10*rz),
           (cover_x+49,y0-10*rz),(x0+842,197),(x0+1269,167),(x0+1656,287),
           (x0+1872,275),(sea_x-90,422),(sea_x,472),(sea_x+52,crown),(p.w-102,crown)]
    p.poly(ridge+[(p.w-102,1325),(x0,1325)],ROCK,INK,1.55,'cut')
    p.line([(cover_x-20,y0-10*rz),(cover_x+20,y0-10*rz)],GOLD,5.8,'travel')
    p.line([(cover_x,y0-10*rz),(cover_x,y0-10*flood)],RED,1.1,'axis','6 3')
    p.near(cover_x,y0-10*rz,'巡道 +35.207',12,RED)
    p.near(cover_x+22,492,f'扣岩 4 m，余 {gap:.3f} m',13,RED)
    for i in range(12):
        u=x0+877+i*78
        p.line([(u,336+(i%3)*27),(u+43,380+(i%3)*27),(u+62,388+(i%3)*27)],'#849790',.93,'hatch')
    p.poly([(sea_x+51,shore),(p.w-102,shore),(p.w-102,crown),(sea_x+52,crown)],WET,RIVER,1.15,'water')
    p.line([(sea_x+51,shore-10),(p.w-102,shore-10)],RIVER,.9,'water','7 4')
    p.poly(line[:2]+[bottom[1],bottom[0]],WET,RIVER,1.35,'water')
    # 坎下岩隙按床底放样，压头脱离槽底，海底两泉分别标出。
    half=32
    x1,y1=line[1]
    p.poly([(x1-half,y1-8),(x1+half,y1-8),(x1+half+9,bottom[1][1]),
            (x1-half-6,bottom[1][1])],WET,RIVER,1.25,'water')
    p.line([line[0],line[1],line[2],line[3]],RIVER,2,'water','8 4')
    p.line([(x,y0-k*nodes[key]['flood_m']) for key,(x,_) in zip(seq,line)],TEAL,1.2,'water','4 4')
    for i,name in enumerate(('JET_N','JET_S')):
        x2=line[2][0]+k*distance(pt('HEAD'),pt(name))
        y2=y0-k*nodes[name]['bed_m']
        chain=[bottom[1],bottom[2],(x2,y2)] if i==0 else [bottom[2],(x2,y2)]
        p.line(chain,RIVER,13 if not i else 6,'water')
        p.line(chain,WET,8 if not i else 3,'water')
        p.line([(x2,y2),(x2,crown)],RIVER,6,'water')
        p.line([(x2,crown),(x2,shore+2)],WET,5,'water')
        p.near(x2,y2+16,name+'   底 '+fmt(nodes[name]['bed_m']),11,INK)
    p.line([line[2],(x2,y0-k*z('JET_S'))],TEAL,1.3,'water','7 4')
    for j,(xx,yy) in enumerate(line[:3]):
        p.dot(xx,yy,4,PAPER,RIVER,1.25,'water')
        p.near(xx,yy,seq[j]+'  '+nodes[seq[j]]['name']+'  '+fmt(z(seq[j])),13,RIVER)
    p.caption(2540,178,'独立出海     /     端口水边净隔',815,15)
    p.table(2540,220,813,['海泉','对白瀑净隔','高潮余头','岩盖'],
            [[kk,f'{A.coast[j]:.3f} m',f'{A.heads[j]:.3f} m','−70 m'] for j,kk in enumerate(('JET_N','JET_S'))],
            [1.3,1.65,1.4,1.1],45,13)
    p.note(414,['W7 白瀑只在北侧落海。','W1 过跌潭后分北隙与南隙。','高潮 −67，常海面 −68。','两处岩棚开口均淹没于海下。',
                '虚线表示测压水头。岩隙不可行走。','南北泉同轴折展，分隙按各自实长量。'],
           x=2541,width=810,size=13,dy=32)
    p.scale(p.w-450,770,100,30)
    p.txt(3194,1112,'岩棚   /   北海',14,col=RIVER,bold=True)
    p.dimx([q[0] for q in line],1370,1334,[str(round(v*1000)) for v in (b-a for a,b in pairs(lengths))])
    p.note(1420,['H03 西接干流 Z −4.350。尺寸链沿北隙。南隙自 HEAD 另展 '+fmt(distance(pt('HEAD'),pt('JET_S')))+' m。入岩后不接建木、角宿木栈或 W7。'],size=13)


def sheet_four():
    page=Page(4,'束木山    /    苍龙七宿与两处海口','斗箕断峡、草谷下送、轮牧交接、东向风口及角栈岩锚')
    a,b,c=page.band(2260,705,1790,993)
    overview(page,a,(715,-1158,1312,868),1000,
             [([852,-908],'止于坝脚'),([947,-453],'主径南下'),([1032,314],'崖背巡道')],
             ['DOU SPILL7 GORGE LIP WHITE','H03 SINK','SINK CAVE HEAD JET_N','HEAD JET_S'],
             ['I17 交给太微区。I29 南出经 I28 去轸宿。','虚线为伏流，无洞道。白瀑只在北端。'])
    site_panel(page,b,'FANG')
    a1,a2=split_box(c,'y',902,1338)
    site_panel(page,a1,'HAND')
    exchange(page,a2)
    a,b,c=page.band(1230,1160,1124,1204)
    site_panel(page,a,'JI')
    site_panel(page,b,'WEI2')
    site_panel(page,c,'XIN',80,beacon_details)
    a,b,c=page.band(1740,1068,762,1658)
    a1,a2=split_box(a,'y',978,742)
    site_panel(page,a1,'DI')
    site_panel(page,a2,'KANG')
    site_panel(page,b,'JIAO')
    board_parts(page,c)
    gorge(page,page.band(2500,BW)[0])
    sink(page,page.band(1480,BW)[0])
    extra_east(page)
    return page.finish()


# ------------------------ 原生 Edge DOM 与整页实栅格 ------------------------
# 使用总控相同的线段/字框相交测试。所有有描边的图元都纳入，另查几何越框。
DOM_EXTRA = r"""
  let shapes=0, undrawn=0;
  for(const el of svg.querySelectorAll('polygon,rect,polyline')){
    const style=getComputedStyle(el);
    if(style.stroke!=="none" && !el.dataset.check)undrawn++;
    const g=el.closest('g[data-panel]');
    if(!g)continue;
    const raw=el.getBBox();
    const r=[raw.x,raw.y,raw.x+raw.width,raw.y+raw.height];
    const b=g.dataset.panel.split(' ').map(Number);
    if(!inside(r,[b[0]-.02,b[1]-.02,b[2]+.02,b[3]+.02]))errors.clips.push([g.id,el.dataset.check,r,b]);
    shapes++;
  }
  report.shapes=shapes;report.undrawn=undrawn;
"""
DOM_TEST=tc.DOM_QA.replace('  for(const [k,v] of Object.entries(errors))',
                            DOM_EXTRA+'\n  for(const [k,v] of Object.entries(errors))')


def raster_guard(raw_png,xml,w,h):
    """首栏逐行还原 PNG 的无损滤波，核首尾图签及每一行左端分图的实色标题。"""
    need(raw_png[:8]==b'\x89PNG\r\n\x1a\n' and struct.unpack('>II',raw_png[16:24])==(w,h)
         and len(raw_png)>100000,'截图',len(raw_png))
    bits,color,interlace=raw_png[24],raw_png[25],raw_png[28]
    need(bits==8 and color in (2,6) and not interlace,'PNG 像素格式',(bits,color,interlace))
    comp=3 if color==2 else 4
    x=M+12
    keep=(x+1)*comp
    stride=w*comp+1
    rows={10:DARK,147:'#e0e6e2',h-8:DARK}
    for panel in xml.findall('.//{*}g'):
        x0,y0,*_=map(float,panel.get('data-panel').split())
        if x0==M:
            rows[round(y0)+9]=panel.findall('{*}rect')[2].get('fill')
    pos=8
    data=zlib.decompressobj()
    cursor=0
    prev=bytearray(keep)
    partial=bytearray()
    observed=0
    while pos<len(raw_png):
        n,tag=struct.unpack('>I4s',raw_png[pos:pos+8])
        if tag==b'IDAT':
            payload=memoryview(raw_png)[pos+8:pos+8+n]
            for off in range(0,n,8192):
                block=memoryview(data.decompress(payload[off:off+8192]))
                start=0
                while start<len(block):
                    c=cursor%stride
                    take=min(len(block)-start,stride-c)
                    if c<=keep:
                        partial.extend(block[start:start+min(take,keep+1-c)])
                    start+=take
                    cursor+=take
                    if c+take<stride:
                        continue
                    y=cursor//stride-1
                    mode=partial[0]
                    cur=partial[1:]
                    partial.clear()
                    need(mode<=4,'PNG 滤波',mode)
                    if mode:
                        for j in range(keep):
                            left=cur[j-comp] if j>=comp else 0
                            above=prev[j]
                            if mode==1:
                                inc=left
                            elif mode==2:
                                inc=above
                            elif mode==3:
                                inc=(left+above)//2
                            else:
                                diag=prev[j-comp] if j>=comp else 0
                                a,b,c0=abs(above-diag),abs(left-diag),abs(left+above-2*diag)
                                inc=left if a<=b and a<=c0 else above if b<=c0 else diag
                            cur[j]=(cur[j]+inc)&255
                    if y in rows:
                        expect=bytes.fromhex(rows[y][1:])
                        color=cur[comp*x:comp*x+3]
                        need(max(abs(a-b) for a,b in zip(expect,color))<=2,
                             '整页实绘缺行',(y,rows[y],color.hex()))
                        observed+=1
                    prev=cur
        pos+=12+n
    need(data.eof and cursor==stride*h and observed==len(rows) and observed>=7,
         '整页高度',(cursor,h,observed))
    return observed


def edge_test(key,svg,*,proof=True,strict=True):
    xml=ET.fromstring(svg)
    width,height=map(int,xml.attrib['viewBox'].split()[2:])
    with tempfile.TemporaryDirectory(prefix='K8-TGF-'+key+'-') as tmp:
        t=Path(tmp)
        page=t/'measure.html'
        page.write_text('<!doctype html><meta charset="UTF-8"><style>body{margin:0}</style><body>'+
                        svg+'<script>'+DOM_TEST+'</script>',encoding='utf-8')
        raw_dom=tc.run_edge(t,page,'--window-size=1600,1100','--virtual-time-budget=7000','--dump-dom')
        m=re.search(r'<pre id="qa">(.*?)</pre>',raw_dom,re.S)
        need(m,'Edge DOM',raw_dom[-280:])
        r=json.loads(html.unescape(m.group(1)))
        need(r['texts']==len(xml.findall('.//{*}text')) and r['roles']['building']>0 and r['fonts']=='loaded'
             and r['undrawn']==0 and 'Edg/' in r['ua'],'Edge 字形或漏检',r)
        if strict:
            need(not r['diagnostics'],'Edge 出图', (key,r))
        if proof:
            original=t/(key+'.svg')
            original.write_bytes(svg.encode('utf-8'))
            page=t/'sheet.html'
            # DOM 测量上面按原始 mm 纸幅。整页 PNG 单独按 1 px/mm 栅格化，规避超长画布截断。
            page.write_text(f'<!doctype html><meta charset="utf-8"><style>body{{margin:0}}</style>'
                            f'<img src="{original.name}" width="{width}" height="{height}">',encoding='utf-8')
            png=t/(key+'.png')
            tc.run_edge(t,page,f'--window-size={width},{height}','--screenshot='+str(png))
            r['raster_samples']=raster_guard(png.read_bytes(),xml,width,height)
    need(not t.exists(),'临时目录未清理',t)
    return r


# ------------------------ 各图构造节点与操作净带 ------------------------
def stair_profile(p,start,finish,n,depth=5.,color=LITE):
    """给定下口和上口直接等分，平台与极端踏口齐边。"""
    x,y=start
    a,b=finish
    top=[start]
    for i in range(n):
        j=y+(b-y)*(i+1)/n
        top.extend([(x+(a-x)*i/n,j),(x+(a-x)*(i+1)/n,j)])
    p.poly(top+[(a,b+depth+abs(y-b)/n),(x,y+depth)],color,INK,1.1,'cut')


def extra_south(page):
    a,b,c,d=page.band(744,867,867,867,867)
    p=page.panel(*a,'I31   /   扣扇净宽与双车并列','1 ∶ 50',
                 '正关直段断面。北向朝上，平面水平投影含俯仰余量。')
    m=Map(p,308,333,50)
    for side in (-1,1):
        u,v=sorted((4.3*side,10*side))
        m.rect((u,-.5,v,.5),ROCK,INK,1.6,'cut')
        u,v=sorted((4.3*side,5.2*side))
        m.rect((u,-2.5,v,-.5),ROCK,INK,1.4,'cut')
        m.rect((u,7.35,v,8),ROCK,INK,1.4,'cut')
        m.line([(4*side,-8),(4*side,8)],RIVER,1.05,'travel','6 3')
        m.poly(leaf(side,0),NONE,RED,1,'door','4 2')
        for j in range(1,6):
            m.poly(leaf(side,j*pi/12),NONE,'#b49675',.64,'door','4 3')
        m.poly(leaf(side,pi/2),LAC,RED,1.5,'door')
        m.line([leaf(side,i*pi/180)[1] for i in range(91)],RED,1.1,'door','4 2')
        m.rect((u if side>0 else -4.46,4.30,4.46 if side>0 else -4.30,4.42),INK,INK,.7)
        p.dot(*m((side*4.3,0)),3,GOLD,INK,.9)
    t=A.tunnel
    for i,box in enumerate(t['vehicles']):
        m.poly(box,NONE,TEAL,1.65,'vehicle')
        u=(2*i-1)*t['lane']
        m.arrow((u,2.7*(2*i-1)),(u,-2.7*(2*i-1)),TEAL,7)
    p.dimx([222,394],143,169,['轴距 8 600'])
    p.dimx([228,388],519,497,['净 8 000'])
    p.dimy([173,493],80,103,['16 000'])
    m.label((7,4.4),'止扣',9,LAC)
    m.label((-6.5,1.6),'开足 90°',10,RED)
    p.caption(538,144,'东门轴    ·    1 ∶ 10',297,11)
    x0,y0=658,293
    p.rect(x0,y0-92,124,142,ROCK,INK,1.25,'cut')
    p.rect(x0-121,y0-30,121,30,NONE,RED,1.1,'door','6 3')
    p.rect(x0-30,y0,30,118,TIMBER,LAC,1.4)
    p.line([(x0-30,y0-75),(x0-30,y0+129)],TEAL,.75,'travel','5 3')
    p.dot(x0,y0,7,DARK,GOLD,1)
    p.dimx([x0-30,x0],y0+149,y0+129,['300'])
    p.txt(x0+60,y0-31,'东垛',11,col=DARK,bold=True)
    p.txt(x0+16,487,'门轴距中心 4 300，先落扣后放行',9.5,col=RED,bold=True)
    p.rule(557)
    p.note(587,[f'车身 3 200。轴心偏置 ±{t["lane"]:.4f} m，车间与车墙最小净距各 {t["meeting"]:.3f} m。',
                '只验正关直段两车并列。弯道内按单车分时进出，放车前查明下段空闲。',
                '门心闭合边贴齐，门背端部退 12 mm。端角转动半径不大于 4 300 mm。',
                '下口离门槛 40，门顶相对 +8.20，止扣距扇端 0，启闭时清空扇南。'],size=10.8,dy=25)
    p.scale(684,708,50,6)
    p=page.panel(*b,'F_GATE   /   望廊与登楼井','1 ∶ 80',
                 '上层铺面 +4.600。井开在门北，南面过关前无侧梯。')
    m=Map(p,436,257,80)
    site=A.sites['F_GATE']
    for j in site.parts:
        if j.kind in ('slab','stair') or (j.kind=='post' and '望廊' in j.row['name']):
            object_plan(m,j)
    m.rect((-17,-8,17,8),NONE,GOLD,.85,'projection','6 3')
    m.line([(-16,0),(16,0)],AXIS,1.05,'axis','6 3')
    m.label((-7,-3),'楼上望廊  ·  净高 4 900',10,TEAL)
    m.label((-5,4),'楼板厚 350',9,INK)
    m.label((12,4),'上口',9,RED)
    p.dimx([m((i,0))[0] for i in (-16,10.3,13.3,16)],132,151,['26 300','3 000','2 700'])
    p.dimy([m((0,i))[1] for i in (-7.5,-.6,7.5)],677,650,['6 900','8 100'])
    p.rule(391)
    p.caption(23,419,'楼梯折返投影   /   每两跑净升 4 800',420)
    x=161
    for j in range(4):
        y=614-30*j
        l,r=(x,x+52.5) if j%2==0 else (x+52.5,x)
        stair_profile(p,(l,y),(r,y-30),15,2.5)
        uu=min(r,r+(-1 if j%2 else 1)*16.875)
        p.rect(uu,y-30,16.875,2.5,TIMBER,INK,.85,'cut')
    p.dimy([494,614],111,139,['9 600'])
    p.dimx([x-16.875,x+69.375],644,621,['6 900'])
    p.table(332,457,501,['到达','级数','踏高 × 宽','世界 Z'],
            [[f'第 {i} 跑',15,'160 × 280',f'{-5+2.4*i:+.3f}'] for i in range(1,5)],
            [1,1,1.7,1.3],32,11)
    p.note(677,['双列各 1 500，端坪各 1 350，梯板厚 200。相隔两跑扣板净高 4 600。'],size=10.2,width=640)
    p.scale(690,706,80,10)

    p=page.panel(*c,'F_ROOT   /   南岸引板至枝背','1 ∶ 80',
                 '展开方向先向东偏南，踏上承口后转正南。分界在 I35。')
    start,head=road('TREE')[-2:]
    L=distance(start,head)
    def q(t,h):
        return 92+12.5*t,363-(h-5)*12.5
    p.poly([q(0,5),q(L,8),q(L,7.64),q(0,4.64)],TIMBER,INK,1.25,'cut')
    p.poly([q(L,8),q(L+6,8),q(L+6,7.55),q(L,7.55)],LITE,INK,1.3,'cut')
    p.poly([q(L+6,7.5),q(L+14,11.4),q(L+24,11.4),q(L+29,10.15),
            q(L+29,5.5),q(L+7,6.2)],'#b5be8a',INK,1.6,'cut')
    for i in range(5):
        p.line([q(L+8+i,6.6+i*.35),q(L+14,6.8+i*.75),q(L+27,6.6+i*.68)],'#7b8958',.75,'detail')
    stair_profile(p,q(L+6,8),q(L+14,12),25,3.1)
    p.poly([q(L+14,12),q(L+24,12),q(L+24,11.4),q(L+14,11.4)],TIMBER,LAC,1.1,'cut')
    for dx,zz,txt in [(0,5,'I35  +5.000'),(L,8,'承口 +8.000'),(L+14,12,'枝背 +12.000')]:
        xx,yy=q(dx,zz)
        p.line([(xx,yy),(xx,yy-66)],RED,1,'axis','5 3')
        p.near(xx,yy-79,txt,11,RED)
    p.dimx([q(i,5)[0] for i in [0,L,L+6,L+14,L+24]],423,378,[str(round(L*1000)),'6 000','8 000','10 000'])
    p.dimy([q(0,i)[1] for i in (12,8,5)],815,795,['4 000','3 000'])
    p.txt(247,300,f'引板坡 {300/L:.3f} %',11,col=GOLD,bold=True)
    p.rule(459)
    p.table(25,488,816,['节点','世界 XYZ m','净宽 mm','对接'],
            [['南岸接缝',xyz(start),'4 000','沿朝天道南岸支路到达'],
             ['折向南',xyz(head),'4 000','承口宽 7 000，板厚 450'],
             ['起阶','838, 158, 8','4 000','25 级，每级 160 × 320'],
             ['枝背','838, 166, 12','8 000','向南留站台，止于 Y176']],
             [1,1.7,1.1,2.3],32,11.5)
    p.txt(24,691,'枝下实碰撞，南缘截步。无树根入口、无涉海路线。',11,'start',TEAL,True)
    p.scale(686,698,80,10)

    p=page.panel(*d,'W8   /   井谷分水堰','1 ∶ 100',
                 '上游向东偏北，过堰头分为东渠与南落槽。沿坡开凿，渠与祠阶分居路北、路南。')
    m=Map(p,313,300,100,*pt('FORK8')[:2])
    for a0,b0 in (('WELL','FORK8'),('FORK8','STONE'),('FORK8','PLANT')):
        a1,b1=cut_segment(pt(a0),pt(b0),(-870,835,-803,868))
        m.line([a1,b1],WET,40,'water')
        m.line([a1,b1],RIVER,1.2,'water')
        m.arrow(mix(a1,b1,.52),mix(a1,b1,.77),RIVER)
    object_plan(m,A.sites['F_JING'].single('分泉双口堰鼻'),True)
    bridge=A.sites['F_JING'].single('泉谷过渠岩桥')
    roadpiece=cut_segment(*road('RIDGE_S')[2:4],(-869,831,-804,867))
    m.line(roadpiece,TRACK,40,'travel')
    object_plan(m,bridge,True)
    m.line(roadpiece,GOLD,1.25,'travel','7 3')
    m.marker('FORK8','FORK8  +46.000',RIVER)
    for point,msg in [((-862,853.4),'自井宿泉'),((-848,868),'往石潭'),((-804,846.4),'往柳宿'),
                      ((-821.48,847.87),'过渠岩桥'),((-807,862),'岭道至祠阶')]:
        m.label(point,msg,10,INK)
    p.rule(506)
    p.table(25,533,816,['口名','床底','常水','汛水','下游'],
        [[nodes[v]['name'],fmt(nodes[v]['bed_m']),fmt(z(v)),fmt(nodes[v]['flood_m']),t]
         for v,t in [('WELL','分泉堰'),('FORK8','东、南双口'),('PLANT','畦灌'),('STONE','石潭收水')]],
        [1.8,1,1,1,1.5],28,10.5)
    p.txt(25,706,'堰鼻 +45.70。低于常水 0.30 m，双口不封底。',10.3,'start',TEAL,True)
    p.scale(695,707,100,10)



def extra_north(page):
    a,b,c,d=page.band(774,867,867,867,867)
    p=page.panel(*a,'F_BI   /   秘府藏书与防潮隔火','分图标比',
                 '门向南，东壁不开窗。卷柜置北，过渡板接到避车坪外沿。')
    p.caption(23,120,'西东向内立面    ·    1 ∶ 80',500)
    g=297
    x=p.w/2
    facade(p,x,g,A.sites['F_BI'].halls[0],12.5,True)
    # 标准横剖净高标字在上方，另投影排柜，避免遮细部。
    p.dimx([x+12.5*i for i in (-15,15)],329,303,['30 000'])
    p.rule(359)
    p.caption(23,383,'石柜    ·    南向正视与东侧剖面    1 ∶ 20',660)
    y=595
    for xx,w in [(183,175),(381,59)]:
        for sign in (-1,1):
            p.rect(xx+sign*(w/2-10)-6,y-12,12,12,ROCK,INK,.86,'cut')
        p.rect(xx-w/2,y-142.5,w,130.5,ROCK,INK,1.25,'cut')
        p.rect(xx-w/2+5,y-137.5,w-10,120.5,LITE,INK,1.05,'cut')
        for j in range(1,4):
            p.rect(xx-w/2+5,y-17-j*30,w-10,2.6,TIMBER,LAC,.68,'cut')
        p.line([(xx-w/2-11,y),(xx+w/2+11,y)],INK,1.4,'cut')
    for j in range(4):
        for side in (-1,1):
            for i in range(6):
                p.dot(183+side*(11+11*i),y-28-j*30,4.6,TRACK,LAC,.65)
        p.line([(183,y-17-j*30),(183,y-47-j*30)],LAC,1.1,'detail')
    p.dimx([95.5,270.5],629,599,['3 500'])
    p.dimx([351.5,410.5],629,599,['1 180'])
    p.dimy([y-142.5,y],62,91,['2 850'])
    p.table(474,424,365,['部位','工作尺 mm'],[
        ['石脚架高','240'],['柜顶至梁','2 050'],['柜后离内墙','1 090'],['门净宽 × 高','3 200 × 3 800'],
        ['门前过渡板','3 000 × 2 000']], [1,1.1],33,10.4)
    p.note(676,['柜后通风，北檐下禁火。卷册由西案点交，门外停步等车过去。',
                '东崖下切五米，火作与书楼分开。车从沟头经过，不在沟底通行。'],dy=23,size=10.3,width=620)
    p.scale(673,714,20,3)

    p=page.panel(*b,'F_SHI   /   卸台与开料横移','1 ∶ 80',
                 '长木横置，车停在轴心 133, 30 后才北移。图上局部坐标以工场为原点。')
    m=Map(p,234,236,80)
    s=A.sites['F_SHI']
    for j in s.parts:
        object_plan(m,j,labels=False)
    for v in (0.,.25,.5,.75,1.):
        y=13-v*14
        m.rect((-4,y-.6,2,y+.6),NONE,RED,1.1,'vehicle','4 2' if v not in (0,1) else '')
    m.rect(A.transfer[3],NONE,RED,.8,'vehicle','6 4')
    m.arrow((-1,11),(-1,.1),TEAL)
    m.rect((-6,11.9,4,14.1),NONE,TEAL,1.35,'vehicle')
    m.label((-5.2,9),'卸台',9,LAC)
    m.label((4.3,2),'锯凿架',9,LAC)
    m.label((-5.9,-.3),'石垛',8,INK)
    p.dimx([m((k,0))[0] for k in (-9,9)],149,170,['18 000'])
    p.dimy([m((0,k))[1] for k in (-1,13)],396,361,['14 000'])
    p.dimx([m((k,0))[0] for k in (-6,4)],453,421,['满载 10 000'])
    p.table(480,158,360,['试件','输入与实测'],[
        ['长 × 整宽','6 000 × 1 200'],['木料高','520'],['横移高度','1 220'],['开料案面','920'],
        ['最近障碍',A.transfer[1]],['东端净隔',f'{A.transfer[0]:.3f} m'],['梁下余量',f'{A.transfer[2]:.3f} m']],
        [1,1.35],32,11)
    p.rule(487)
    p.caption(20,514,'西东横剖    /    两端落柱，中间托梁',405)
    facade(p,234,695,s.halls[0],12.5,True)
    p.note(563,['料车轴线距台南 3 m。','车体北侧距卸台 1.90 m。','居中抬料经 3 m 移料板过棚口。',
                '空车再入东坪回转，换驮在坪外。'],x=468,width=355,dy=25,size=10.4)
    p.scale(664,719,80,10)

    p=page.panel(*c,'F_WEI   /   望楼上层与独立登楼阶','1 ∶ 80',
                 '上层 +83.600，北窗对北海，东南窗向低鞍看墙影。西井随楼板切层。')
    m=Map(p,414,286,80)
    s=A.sites['F_WEI']
    m.rect((-18,-13.5,18,13.5),NONE,GOLD,.8,'projection','7 4')
    for o in s.parts:
        if o.kind in ('slab','stair','window','wall','fence','post') and (
                '_02_' in o.row['fade_group'] or o.row['name']=='楼内双跑梯'):
            object_plan(m,o)
    m.arrow((0,-7),(0,-13),TEAL)
    m.arrow((7,7),(12,12),TEAL)
    m.label((2,1),'环望廊',10,TEAL)
    m.label((-9,8),'上口',8,RED)
    p.dimx([m((u,0))[0] for u in (-15,-12,-5.4,15)],109,132,['3 000','6 600','20 400'])
    p.dimy([m((0,v))[1] for v in (-11.6,-6,6,11.6)],662,642,['5 600','12 000','5 600'])
    p.rule(478)
    p.caption(22,505,'驮道至楼前    /    人行 2 400，北在右',640)
    x,y=79,673
    p.poly([(x,y),(x+693.75,y-100),(x+693.75,y-85),(x,y+15)],ROCK,INK,1.35,'cut')
    for i in range(5):
        stair_profile(p,(x+i*138.75,y-i*20),(x+i*138.75+110,y-i*20-20),10,5)
        p.rect(x+i*138.75+110,y-i*20-20,28.75,4,TRACK,INK,.75,'cut')
    p.dimx([x,x+693.75],718,698,['55 500'])
    p.near(x,y-18,'分径 +70',10.8,RED)
    p.near(x+684,y-122,'楼前 +78',10.8,RED)
    p.txt(34,746,'人阶五跑各十级 160 × 880，每跑后留 2 300 平台。室内两跑各十六级，梁止于井边。',10.4,'start',TEAL,True)
    p=page.panel(*d,'F_NIU   /   高渠侧管与栏内饮槽','1 ∶ 80',
                 '沿 OX 至 OX_USE 折剖，左北右南。上游闸芯在栏北，先过管再入下栏。')
    x0=184
    def q(x,h):
        return x0+12.5*x,376-12.5*(h-73)
    p.poly([q(-7,78),q(-1.5,78),q(-1.5,75.5),q(1.5,75.5),q(1.5,78),q(5,78),q(12,75.5),
            q(28,75),q(30,75),q(39,74),q(39,72),q(-7,72)],ROCK,INK,1.4,'cut')
    p.rect(*q(-1.5,77),37.5,18.75,WET,RIVER,.95,'water')
    p.rect(*q(28,76),25,12.5,WET,RIVER,1.05,'water')
    p.poly([q(0,77),q(29,76.6),q(29,76.96),q(0,77.36)],TIMBER,LAC,.9,'water')
    p.rect(*q(11.98,76.6),2,21.25,LAC,INK,.65,'building')
    p.line([q(28,76.5),q(30,76.5)],RIVER,.9,'water','3 2')
    p.line([q(-1.5,77.8),q(1.5,77.8)],RIVER,.9,'water','3 2')
    for dx,h,name in [(0,77,'高渠 +77'),(12,76.6,'北栏'),(29,76.6,'口底 +76.60')]:
        x,y=q(dx,h)
        p.line([(x,y-5),(x,y-66)],MUTE,.8,'leader')
        p.near(x,y-82,name,11,TEAL)
    p.dimx([q(v,73)[0] for v in (0,12,29)],427,401,['12 000','17 000'])
    p.rule(472)
    p.table(23,494,821,['位置','常水','汛水','有效宽','分界'],
            [['分槽 OX','+77.00','+77.80','3.0','主渠向西续行'],
             ['侧管','由北向南','口底 +76.60','0.36','离槽汛水 100 mm'],
             ['饮槽 OX_USE','+76.00','+76.50','2.0','断头，不接女宿'],
             ['女宿沉沙池','+73.00','+73.60','8.0','先沉沙，后入濯池']],
            [1.5,1.3,1.45,1,2.0],30,10.6)
    p.note(681,[f'北围栏至主渠保守水边最小净隔 {A.spaces["牛栏留渠"][0]:.3f} m。',
                '侧管底由 +77.00 降至 +76.60。穿栏设固定套，留出饮槽南侧。'],size=10.4,dy=23,width=630)
    p.scale(680,716,80,10)



def extra_west(page):
    a,b,c,d=page.band(734,867,867,867,867)
    p=page.panel(*a,'F_KUI   /   錾文崖东立面与哨亭','1 ∶ 80',
                 '面对刻崖，左南右北。刻面在实壁外逐方定位，先验后背限镜，再开浅阴刻。')
    g=340
    x=425
    p.rect(x-262.5,g-187.5,525,187.5,ROCK,INK,1.7,'cut')
    for i in range(24):
        v=x-253+i*21
        p.line([(v,g-186),(v+5,g-165),(v+2,g-154-i%4*6)],MUTE,.77,'hatch')
    for o in A.sites['F_KUI'].parts:
        if not o.row['name'].startswith('錾文'):
            continue
        u=x-(o.local[1]+1)*12.5
        p.rect(u-46.875,g-120,93.75,107.5,LITE,INK,1.05,'building')
        p.rect(u-40,g-113,80,93,NONE,LAC,.82,'detail')
        for j in range(6):
            for i in range(8):
                p.rect(u+28-j*11.25,g-105+i*10.3,6.7,6.7,NONE,'#a78150',.56,'detail')
        p.near(u,g-138,'刻面 '+o.row['name'][-1],9.5,INK)
    p.dimx([x-262.5,x+262.5],372,342,['42 000'])
    p.dimy([g-187.5,g],115,153,['15 000'])
    p.dimy([g-120,g-12.5],721,690,['8 600'])
    p.rule(409)
    p.caption(24,438,'哨亭东向    /    北口回西磴',590)
    facade(p,225,637,A.sites['F_KUI'].halls[0],12.5,False,True)
    p.table(418,477,420,['部位','数值','作用'],
            [['錾文石面','7 500 × 8 600','共四方'],['浅刻深','80','图中格为排字位'],
             ['刻面间隔','2 500','石面留边'],['哨亭门净宽','3 200','面东察阙'],['望阙脚台','+42.30','南行接台']],
            [1.1,1.2,1.4],29,10)
    p.txt(27,691,'从 I24 进奎哨，门前与岭道分开。刻面不作攀援暗道。',10.4,'start',TEAL,True)
    p.scale(682,695,80,10)
    p=page.panel(*b,'F_LOU   /   祭牲东口与折栏','1 ∶ 100',
                 '北在上。右侧为腰道，截取东门南侧临弯段。牧地由折栏收边，场坪包络保留原值。')
    m=Map(p,403,175,100,50,0)
    outer=[(55,-6),(55,-3),(55,3),(35,53.8)]
    m.poly([(20,-6),*outer,(20,53.8)],LEAF,INK,.85)
    # 截取东侧支角，南缘只显示到剖断符，保持原比例。
    edge=offset('F_LOU',road('RIDGE_W')[3])
    lo=mix((62,0,0),edge,38/edge[1])
    m.line([(61.86,-5),(62,0),lo],TRACK,40,'travel')
    m.line([(61.86,-5),(62,0),lo],GOLD,1.2,'axis','7 3')
    m.line([(55,-6),(55,-3)],LAC,1.6,'building')
    m.line([(55,3),(35,53.8),(20,53.8)],LAC,1.6,'building')
    m.line([(55,0),(62,0)],TRACK,40,'travel')
    m.arrow((62,0),(50,0),TEAL)
    m.label((58,0),'东口 +47.5',9,TEAL)
    m.rect((35.5,23.25,42.5,24.75),TIMBER,INK,1)
    m.label((39,24),'束缰架',9.5,INK)
    m.label((58,16),'运粮腰道',10.5,GOLD)
    # 折点放样和退让计算置于场外东侧。
    p.table(576,322,266,['项目','实量 m'],
            [['门垛间','6.000'],['入口支段','4.000'],
             ['腰道净宽','4.000'],['栏外余量',f'{A.spaces["祭栏避路"][0]:.3f}']],
             [1,1.1],29,10.6)
    p.note(516,['折栏起点   55, 3','折栏终点   35, 53.8','局部 X、Y 取地标中心。','择牲棚和验牲案位于北侧。'],
           width=248,x=577,dy=24,size=10)
    p.scale(693,680,100,10)

    p=page.panel(*c,'F_ZI   /   石隙封端与回身','1 ∶ 80',
                 '自东向西进隙。西端抵实岩后折返，东侧粮道一直保留。')
    p.caption(23,128,'东西纵断    /    西封东开',610)
    x=108
    y=311
    p.rect(x,y-112.5,62.5,112.5,ROCK,INK,1.55,'cut')
    p.rect(x+62.5,y,625,2.25,TIMBER,INK,1.35,'cut')
    p.poly([(x,y-112.5),(x,y-130),(x+648,y-130),(x+648,y-112.5),(x+62.5,y-112.5)],ROCK,INK,1.3,'cut')
    for v in range(7):
        p.line([(x+3,y-9-14*v),(x+39,y-19-14*v)],MUTE,.7,'hatch')
    p.arrow((721,y-39),(243,y-39),TEAL,1.6,7)
    p.arrow((243,y-66),(721,y-66),GOLD,1.6,7)
    p.dimx([x,x+62.5,x+687.5],346,y+6,['5 000','50 000'])
    p.dimy([y-112.5,y],69,x-5,['9 000'])
    p.rule(380)
    p.caption(24,411,'过绳架横断    /    北在左',635)
    x,y=211,622
    p.rect(x-144,y-130,288,130,ROCK,INK,1.6,'cut')
    p.rect(x-37.5,y-112.5,75,112.5,BONE,INK,1.4,'cut')
    p.rect(x+26.375,y-22.5,9.25,22.5,TIMBER,LAC,1.1,'detail')
    p.dimx([x-37.5,x+37.5],655,y+7,['6 000'])
    p.table(403,466,429,['控项','量值','朝向'],
            [['贴壁绳架','740 × 1 800','南侧'],['警灯底','+47.30','北侧'],
             ['通行面','4 000','不穿西端'],['支段','3 000','自东到西'],['进隙落差','2 000','+47 至 +45']],
             [1,1.2,1.3],30,10.2)
    p.txt(23,697,'净地中线至架脚 2 110，至北灯内缘 2 480。',10.3,'start',TEAL,True)
    p.scale(680,690,80,10)

    p=page.panel(*d,'F_SHEN   /   交粮与营垣东门','1 ∶ 80',
                 '先在门外北侧点验。岗哨、接粮案与门柱都退到四米腰道之外。')
    s=A.sites['F_SHEN']
    m=Map(p,345,275,80,50,0)
    def local(v):
        return offset(s.key,v)
    center=local(road('RIDGE_W')[11])
    upper=local(road('RIDGE_W')[10])
    aa=mix(center,upper,12/abs(upper[1]))
    m.line([aa,center,(55,12)],TRACK,50,'travel')
    m.line([aa,center,(55,12)],GOLD,.93,'axis','6 3')
    for v,w in ((-12,-4),(4,12)):
        m.rect((49.84,v,50,w),LAC,INK,1.35,'cut')
    m.line([(50,0),(55,0)],TRACK,50,'travel')
    m.arrow((55,0),(39,0),TEAL)
    object_plan(m,s.single('营外接粮案'))
    m.rect((49,-5.5,50,5.5),NONE,LAC,1.15,'projection','7 3')
    m.label((42,-4.5),'东门内',10,INK)
    m.label((55,10),'去 I27',9.7,TEAL)
    p.dimy([225,325],183,202,['8 000'])
    p.table(530,144,303,['验收','实量 m'],[
        ['门洞','8.00 × 5.20'],['梁长','11.000'],['路至门','5.000'],
        ['接粮案外余量',f'{A.spaces["营前接粮"][0]:.3f}'],['腰道','4.000']],
        [1.4,1.3],36,10.7)
    p.rule(463)
    p.caption(24,490,'东立面    /    接粮坪 +54.000',601)
    x,y=347,638
    for i in (-1,1):
        xx=x+i*50
        p.rect(min(xx,xx+i*196),y-57.5,196,57.5,ROCK,INK,1.1,'building')
        p.rect(min(xx,xx+i*14),y-65,14,65,LAC,INK,1.1,'building')
    p.rect(x-68.75,y-75,137.5,10,TIMBER,INK,1.35,'cut')
    p.line([(x-249,y),(x+249,y)],INK,1.75,'cut')
    p.dimy([y-65,y],628,601,['5 200'])
    p.dimx([x-50,x+50],677,y+3,['8 000'])
    p.scale(677,696,80,10)



def extra_east(page):
    a,b,c,d=page.band(766,867,867,867,867)
    p=page.panel(*a,'F_HAND   /   北卸棚与牧坡入口','1 ∶ 80',
                 '棚在交马坪北沿外，正对草谷来路。西口入坡处先接平，再分送北、南轮牧栏。')
    x=390
    y=304
    p.caption(22,130,'草谷卸棚南立面    /    台面 +12.900',663)
    p.rect(x-125,y-11.25,250,11.25,ROCK,INK,1.2,'cut')
    for i in (-1,1):
        p.rect(x+100*i-2.875,y-72.5,5.75,61.25,LAC,INK,1.1,'building')
    p.poly([(x-137.5,y-72.5),(x-82,y-102.5),(x+82,y-102.5),(x+137.5,y-72.5)],DARK,INK,1.4,'cut')
    for i in range(-10,11):
        p.line([(x+i*7.9,y-101),(x+i*13,y-73.5)],'#859d9e',.7,'detail')
    p.line([(x-156,y),(x+156,y)],INK,1.4,'cut')
    p.dimx([x-100,x+100],336,y+4,['16 000'])
    p.dimy([y-72.5,y-11.25],x+156,x+142,['4 900'])
    p.dimy([y-102.5,y],x-185,x-162,['8 200'])
    p.near(x,y-41,'台宽 20 000',10,TEAL)
    p.rule(381)
    p.caption(22,411,'北栏引坡纵剖    /    先到 +16 踏坪，后上 +18 轮牧坡',755)
    x=127
    L=math.hypot(20,4)
    p.poly([(x,608),(x+75,608),(x+75+L*12.5,583),(x+567,583),
            (x+567,623),(x,623)],LEAF,INK,1.42,'cut')
    p.line([(x,608),(x+75,608),(x+75+L*12.5,583)],GOLD,2,'travel')
    p.dimx([x,x+75,x+75+L*12.5],652,630,['6 000',str(round(L*1000))])
    p.dimy([583,608],724,701,['2 000'])
    for t,txt,h in [(0,'接 HORSE 末端',554),(75,'踏坪 +16',522),(75+L*12.5,'北坡 +18',526)]:
        p.line([(x+t,h+11),(x+t,577 if t>75 else 602)],AXIS,.8,'axis','6 3')
        p.near(x+t,h,txt,10,TEAL)
    p.note(701,[f'北栏门净 10 m，栏口引坡 6 m，坡度 {200/L:.3f}%。',
                '轮牧分批，交马坪西行。南送草谷与西行马群错时通过交点。'],width=600,size=10.7,dy=22)
    p.scale(689,720,80,10)

    p=page.panel(*b,'F_DI 与 F_KANG   /   台基与风道','1 ∶ 100',
                 '台基与风口各自从内坡进入。剖切止于山侧，岩盖下伏流不设通行口。')
    p.caption(20,126,'氐宿上台西立面    /    西阶 8 级，台面 +27.20',760)
    x=433
    p.rect(x-330,251,660,24,ROCK,INK,1.7,'cut')
    p.rect(x-135,239,350,12,LITE,INK,1.35,'cut')
    for i in (-6,14):
        p.rect(x+i*10-10,223,20,16,ROCK,INK,1.1,'cut')
    p.rect(x+5,239,70,12,TIMBER,INK,1.0,'cut')
    for j in range(1,8):
        p.line([(x+5,239+1.5*j),(x+75,239+1.5*j)],LAC,.5,'detail')
    p.dimx([x-330,x+330],308,280,['66 000'])
    p.dimx([x-135,x+215],198,219,['35 000'])
    p.dimy([239,275],800,775,['3 600'])
    p.rule(358)
    p.caption(22,396,'亢宿朝东横断    /    北在左，哨位后视临海止栏',790)
    x=422
    y=609
    for sign in (-1,1):
        a0,b0=sorted((x+95*sign,x+205*sign))
        p.rect(a0,y-136,b0-a0,136,ROCK,INK,1.35,'cut')
        for j in range(6):
            z0=a0+13+16*j
            p.line([(z0,y-133),(z0-8,y-109),(z0-3,y-93-j)],MUTE,.76,'hatch')
    p.rect(x-95,y-14.6,190,14.6,NONE,TIMBER,1.05,'projection','5 2')
    p.rect(x-10,y-4.2,40,4.2,TRACK,INK,.94,'cut')
    p.rect(x-52.3,y-66,4.6,66,LAC,INK,.85,'building')
    p.line([(x-227,y),(x+227,y)],INK,1.7,'cut')
    p.dimx([x-95,x+95],646,y+4,['19 000'])
    p.dimy([y-136,y],679,640,['13 600'])
    p.near(x-49,y-81,'风旌',10,INK)
    p.near(x+12,y-51,'值哨',10,INK)
    p.txt(25,703,'夹道中央铺石宽 11 m。止栏高 1.46 m，哨台高 420。',10.5,'start',TEAL,True)
    p.scale(697,709,100,10)

    p=page.panel(*c,'F_JIAO   /   K58 提栏上肩','1 ∶ 50',
                 '按栈轴转正，纸上向下为 K 增大。西侧开一跨，沿岩面北上折回到角木蛟守台。')
    m=Map(p,569,146,50,0,46)
    def frame(q):
        dx,dy=q[0]-pt('I29')[0],q[1]-pt('I29')[1]
        return dx*sin(AZ)-dy*cos(AZ),DECK+dx*cos(AZ)+dy*sin(AZ)
    s=A.sites['F_JIAO']
    m.rect((-2.2,45,2.2,63),TRACK,INK,1.2)
    for k in range(46,64):
        m.line([(-2.2,k),(2.2,k)],GOLD,.56,'detail')
    for j in (-1,1):
        x=2.1*j
        for ka,kb in ([(45,56),(60,63)] if j<0 else [(45,63)]):
            m.line([(x,ka),(x,kb)],LAC,3.2,'building')
        for k in (48,52,56,60):
            m.rect((x-.08,k-.08,x+.08,k+.08),INK,INK,.9)
    order=['岩肩值守台','第十五跨落脚石','折返石坪','上肩平台','上肩北跑','上肩南跑']
    for name in order:
        o=s.single(name)
        poly=[frame(q) for q in o.polygon(False)]
        m.poly(poly,ROCK if name=='岩肩值守台' else LITE,INK,1.12,'building')
        if o.kind=='stair':
            x1,y1,x2,y2=bounds(poly)
            for j in range(1,18):
                m.line([(x1,y1+.32*j),(x2,y1+.32*j)],LAC,.65,'detail')
    m.line([(0,58),(-4,58),(-4,49.24),(-7.2,49.24),(-7.2,58),(-11,58)],TEAL,1.32,'travel','6 3')
    m.arrow((-4,56),(-4,51),TEAL)
    m.arrow((-7.2,51),(-7.2,56),TEAL)
    m.arrow((-8,58),(-11,58),TEAL)
    for a0,txt in [((-5.6,49.24),'折返 +36.28'),((-13,58),'守台 +39.00'),((0,58),'K58  +33.396'),
                   ((-2.10,57),'上提'),((-4,54),'18 级'),((-7.2,54),'17 级')]:
        m.label(a0,txt,9.5,INK)
    p.dimy([m((0,u))[1] for u in (56,60)],705,620,['4 000'])
    p.dimx([m((u,0))[0] for u in (-8.6,-5.8)],127,153,['2 800'])
    p.rule(559)
    p.note(596,['上升前先提靠山栏，驻足落脚石后转北。南北跑各宽 2.8 m，折返石坪 6 × 3 m。',
                '北跑升 2 884，分 14 级 160、4 级 161。南跑 17 级均高 160，踏面 320，余 320 接平。',
                '守台入口按岩肩边界裁接，栈面与上层独立切视。未提栏仍可沿栈南下。'],size=10.8,dy=25)
    p.scale(689,715,50,6)

    p=page.panel(*d,'I29   /   角栈南口与崖嘴折向','1 ∶ 50',
                 '正北向上。以接缝中心截取两端，先验栏柱外角，再按 I29 法向裁石。')
    m=Map(p,465,356,50,*pt('I29')[:2])
    center=pt('I29')
    q=shift(center,orient(center,pt('I28')),13)
    m.line([center,q],TRACK,80,'travel')
    for side in (-1,1):
        m.line([shift(v,orient(center,q),0,side*2) for v in (center,q)],TEAL,1,'travel','5 2')
    for j in s.parts:
        if ('栈板铺段' in j.row['name'] or '栏柱' in j.row['name'] or j.kind=='rail') and int(j.row['name'][-2:])>=27:
            object_plan(m,j,True)
    m.line([board_point(108),center,q],GOLD,1.1,'axis','6 3')
    m.arrow(mix(center,q,.46),mix(center,q,.84),GOLD)
    ends=[(x/1000,y/1000) for x,y,_ in A.faces['I29'][1:3]]
    m.line(ends,RED,1.7,'cut')
    for title,pp in zip(('左缘','右缘'),ends):
        m.marker(pp,title,RED)
    m.marker('I29','I29  +34',RED)
    m.label(q,'向 I28  +28',10.5,TEAL)
    m.label(board_point(120-CORNER_RETURN,-2.1),'末柱退 999',9,LAC)
    p.table(27,144,296,['放样','实量'],
        [['折角',f'{degrees(TURN):.3f}°'],['口宽','4 000'],['净高','4 000'],
         ['内侧末跨',str(round((4-CORNER_RETURN)*1000))],['最小附加余量',f'{A.elbow[0][0]*1000:.2f} mm']],
        [1.3,1.15],29,10.4)
    p.rule(612)
    p.note(645,['I29 接面按 I28 指向 I29 取左、右。末柱回收后，向南一段的净带不切入栏柱。',
                '崖嘴到东肩降 6 m，再沿山道向西接轸宿北口。建木在下游南岸另接。'],
           size=10.4,dy=25,width=790)
    p.scale(686,724,50,6)



# ------------------------ 可机读的接缝和放样信息，随 SVG 一起交接 ------------------------
WET_KEYS=('WELL FORK8 PLANT STONE',
          'POST_SRC DIV H08 H11 NORTH_SRC DOU SLUICE OX OX_USE GIRL WEAVE SPILL7 GORGE LIP WHITE',
          'SOURCE H01','DOU SPILL7 GORGE LIP WHITE H03 SINK CAVE HEAD JET_N JET_S')
CORE={
    'JING':'11 / 10 / 20','GUI':'12','LIU':'13 / 20','XING':'14 / 01','ZHANG':'15','YI':'16',
    'ZHEN':'09 / 01','SE':'05 / 02','GATE':'04 / 03 / 07 / 17 / 18','N':'06 / 03','ROOT':'08 / 19',
    'BI':'04 / 14','BAY':'03 / 04','SHI':'05 / 15','YARD':'03 / 15','WEI':'06 / 16','XU':'07 / 02',
    'NV':'08 / 09 / 13','NIU':'10 / 17','DOU':'12 / 11 / 13','KUI':'03 / 04 / 13',
    'LOU':'02 / 14','WEI3':'06 / 07 / 08','MAO':'10','BI2':'09','ZI':'11 / 15','SHEN':'12 / 16',
    'JI':'05 / 12','WEI2':'06','XIN':'07','FANG':'02 / 04 / 14','HAND':'03 / 04 / 14',
    'DI':'08 / 15','KANG':'09 / 15','JIAO':'10 / 11 / 16 / 17',
}


def pack_plate(i,panels):
    def section_obj(k):
        a,b,c,d,e=A.faces[k]
        return dict(center_mm=a,left_low_mm=b,right_low_mm=c,right_high_mm=d,left_high_mm=e,
                    direction=ports[k]['direction_refs'],width_mm=mm(ports[k]['width_m']),
                    clear_mm=mm(ports[k]['clear_m']),grade_pct=[(n,round(v,8)) for n,v in W.out['adjacent'][k]])
    keys=SITES[i]
    routes=ROUTES[i].split()
    data=dict(contract=D['contract_version'],sha256=digest,zone=ZONE,sheet=f'TG-F-{i+1:03d}',
              level=LEVEL,origin_mm=scaled_vec(W.levels[LEVEL]['origin_m']),basis='world_mm_Xeast_Ysouth_Zup',
              index={p.key:p.title for p in panels if p.title},
              stations={k:dict(pivot_mm=scaled_vec(pt(k)),size_mm=scaled_vec(lm[k]['size_m']),
                               details=CORE[k[2:]].split(' / '),count=len(A.sites[k].parts)) for k in keys},
              ports={k:section_obj(k) for k in PORTS[i].split()},
              grade_breaks={n:dict(points_mm=[scaled_vec(p) for p in A.net[n]],width_mm=mm(R[n]['width_m']),
                                   clear_mm=mm(R[n]['clear_m'])) for n in routes},
              approaches={k:[dict(label=t,begin_local_mm=scaled_vec(a),end_local_mm=scaled_vec(b),
                                  width_mm=mm(w)) for t,a,b,w,_ in A.sites[k].access] for k in keys},
              water={k:dict(center_mm=scaled_vec(pt(k)),bed_mm=mm(nodes[k]['bed_m']),
                            flood_mm=mm(nodes[k]['flood_m']),width_mm=mm(nodes[k]['width_m']))
                     for k in WET_KEYS[i].split()})
    if i==0:
        data['fillets']=[dict(start_m=round(l.start,6),length_m=round(l.length,6),radius_m=l.r,
                              heading_deg=round(degrees(l.a),8),tangent_mm=[round(1000*v) for v in l.p],
                              end_z_mm=round(1000*l.end_z)) for l in TUNNEL]
        data['dark_limits_mm']=[round(1000*k) for k in BLACK]
    if i==1:
        data['haul_origin_mm']=scaled_vec(NORTH['origin_m'])
        data['haul_breaks_mm']=[(0,mm(z('I20'))),(30000,mm(z('I57'))),
                                (round(1000*(W.out['haul']-96)),mm(z('I36')))]
    if i==3:
        data['deck_axes_mm']=[[round(v*1000) for v in board_point(PITCH*k)] for k in range(BAYS+1)]
        data['shoulder_mm']=[scaled_vec(pt(k)) for k in ('I29','I28')]
    return html.escape(json.dumps(data,ensure_ascii=False,separators=(',',':')),quote=False)


def sheet_audit(svgs):
    ends={}
    wet=set()
    stats={}
    for i,(key,svg) in enumerate(svgs.items()):
        root=ET.fromstring(svg)
        meta=json.loads(root.find('{*}metadata').text,object_pairs_hook=tc.unique)
        need(key==meta['sheet'] and meta['sha256']==digest and set(meta['stations'])==set(SITES[i]),
             '图签与地标',key)
        for k,p in meta['ports'].items():
            ps=tuple(tuple(p[q+'_mm']) for q in ['center','left_low','right_low','right_high','left_high'])
            need(ps==A.faces[k] and ends.get(k,ps)==ps,'图中接面',k)
            ends[k]=ps
        wet.update(meta['water'])
        for n,r in meta['grade_breaks'].items():
            need(list(map(tuple,r['points_mm']))==list(map(scaled_vec,part_route(n))),
                 '折点漂移',(key,n))
        parts={row['id'] for row in A.rows if row['sheet']==key}
        need(all(j.attrib.get('data-object') in parts for j in root.iter() if 'data-object' in j.attrib),
             '图纸清册互引',key)
        ids=[r.get('id') for r in root.iter() if r.get('id')]
        need(len(set(ids))==len(ids) and len(meta['index'])>=12,'图层标识',key)
        for b,g in meta['stations'].items():
            need(all(f'{key}-{n}' in meta['index'] for n in g['details']) and
                 list(scaled_vec(pt(b)))==g['pivot_mm'] and len(A.sites[b].parts)==g['count'],
                 '详图索引',b)
        w,h=map(int,root.get('viewBox').split()[2:])
        need([root.get(axis) for axis in ('width','height')]==[f'{w}mm',f'{h}mm'],'原幅',key)
        segments=0
        for node in root.iter():
            tag=node.tag.split('}')[-1]
            need(tag in ('svg','metadata','desc','title','style','g','rect','text','polygon','polyline'),
                 '矢量图元',tag)
            if node.get('stroke','none')=='none':
                continue
            need(node.get('data-check'),'缺漏描边',key)
            segments+=4 if tag=='rect' else len(node.get('points').split())-(1 if tag=='polyline' else 0)
        stats[key]=dict(width=w,height=h,texts=len(root.findall('.//{*}text')),segments=segments,index=meta['index'])
    need(len(svgs)==4 and wet=={k for k in nodes if inside_f(pt(k))},'分图水点',wet)
    check_faces(ends)
    return stats



def serialize(rows):
    return '[\n  '+',\n  '.join(json.dumps(r,ensure_ascii=False,separators=(',',':'),allow_nan=False)
                                 for r in rows)+'\n]\n'


def full_sheets():
    return {f'TG-F-{i:03}':render() for i,render in enumerate((sheet_one,sheet_two,sheet_three,sheet_four),1)}


def write_changed(path,value):
    need(path in (BOM,BOOK) or
         (path.parent==OUT and re.fullmatch('TG-F-00[1-4][.]svg',path.name)),'写入范围',path)
    need(not path.is_symlink() and path.resolve()==path,'输出路径重定向',path)
    data=value.encode('utf-8')
    if not path.is_file() or data!=path.read_bytes():
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
        print('生成',path.relative_to(ROOT))



# ------------------------ 施工说明与逐件清册 ------------------------
class Manual:
    def __init__(self):
        self.lines=[]

    def say(self,*paras):
        for v in paras:
            self.lines.extend((v,''))

    def head(self,n,title,anchor=''):
        if anchor:
            self.say(f'<a id="{anchor}"></a>')
        self.say('#'*n+' '+title)

    def table(self,heading,rows):
        for row in [heading,['---']*len(heading),*list(rows)]:
            need(len(row)==len(heading) and all('|' not in str(c) and '\n' not in str(c) for c in row),
                 '表列',row)
            self.lines.append('| '+' | '.join(map(str,row))+' |')
        self.lines.append('')


def sizes(v):
    return ' × '.join(fmt(a) for a in v)


def link_plate(i):
    return f'TG-F/TG-F-{i:03}.svg'


def mm3(v):
    return ', '.join(str(i) for i in v)


def site_jump(k):
    return k.lower().replace('_','-')


def plate_intro(doc,i,stat):
    key=f'TG-F-{i:03}'
    titles=('山腹南天门与朱雀七宿','西坳转运与玄武七宿','天河源头与白虎七宿','斗箕断峡与苍龙七宿')
    doc.head(2,f'{key}　{MOUNTAINS[i-1]} · {titles[i-1]}',f'plate-{i}')
    intros=[
        '东南麓只露一孔，入山后折西北再向北。北口出地，先横越岭道，西折进候关坪。直行至三岔，依次向西取市道、向西北取津路、向东北取朝天道。建木支路从朝天桥南岸分出。',
        '西段上料车，书库前让车，工场卸料、掉头。坪东同高台地收尽车路，第一段岩阶开始只放单列驮畜。祭场南脊到北墙下断止。斗库西出高渠，东泄多余来水。',
        '西北从金阶交双阙，接西磴上奎壁山口。南行绕过石罅的岩背，上层不跨天河。胃仓粮在腰道分流，向东下西渡南岸，向南到参宿东营门。再越参井鞍部到泉谷。',
        '草谷从箕宿南沿下西腰，尾、心两处各从腰道另上。房宿西出交马，太微北墙外接三台道。氐、亢之间仅跨天河伏流上方的实岩，角栈绕崖后落到轸宿东肩。']
    scales=[
        '总平 1∶1250，洞道平面 1∶250，全长纵剖、关楼、两洞口与最窄弯 1∶80。七宿、枝梢 1∶100，双车 1∶50，门轴 1∶10。',
        '总平 1∶1000，车路 1∶100，书库、工场、望楼和水工节点 1∶80。大坪、织院、牧坡与水库 1∶100，石柜 1∶20。',
        '总平 1∶1000，七宿院界、石罅与 H01 剖面 1∶100。奎崖、参营、石隙与仓下构造按分图尺量取。',
        '总平 1∶1000，院坪 1∶100，心宿台与北卸棚 1∶80，栈梁、提栏登肩与崖嘴 1∶50，锚头及护栏 1∶10。岩峡两段纵剖、箕北横剖和海泉折剖均为 1∶100。']
    doc.say(intros[i-1],
            f'[打开 {key} 原幅]({link_plate(i)})　·　[现行地理构造]({MOUNTAINS[i-1]}地理构造.md)　·　'
            f'{stat["width"]} × {stat["height"]} mm，共 {len(stat["index"])} 幅分图。'+scales[i-1],
            f'![{key} {MOUNTAINS[i-1]}{titles[i-1]}施工图]({link_plate(i)})')
    doc.table(['地标与清册入口','占用人或职守','基面世界 XYZ m','包络 L × W × H m','详图号','件数'],
              [(f'[{s.key} {s.name}](#{site_jump(k)})',s.who,xyz(s.xyz),sizes(s.meta['size_m']),
                CORE[s.id],len(s.parts)) for k in SITES[i-1] for s in [A.sites[k]]])


def south_notes(doc):
    t=A.tunnel
    doc.head(3,'过关的先后与车界')
    doc.say('高明、高觉分别用 I30 进山右侧望台和左侧听台。王灵官在 I31 正关验诏，案在西值室，九节金鞭架在东龛。I32 留北巡侧坪。端口人员列沿用总控的地标登记，望听操作位按本轮要求落在东南麓，不在北口另造一套值台。',
            f'沿 SOUTH 原控制折线测设，三处内切圆半径 12 m。斜面量程按水平里程换算。洞内 K0 至 K{TOTAL:.3f}，'
            f'门心在 K{GATE_S:.3f}。全程升 16 m，最大坡 {100*t["pitch"]:.3f}%。'
            f'洞壁外带与 RIDGE_S 路带按控制线量得水平净隔 {A.gaps[0]:.3f} m。'
            ' I32 至 I33 向北 53 m，升到 +3。再向北 126 m 下到 I34，三岔在 ±0。'
            '闭关试验删去 I31 关联边，I30 无法穿关。I27、I28、候关坪一侧及 I34 仍由岭路连通。')
    doc.table(['暗段','K 起 → 止 m','铺面 Z 起 → 止 m','行灯桩号 m'],
              [(f'B{i:02}',f'{a:.3f} → {b:.3f}',f'{tunnel_pose(a)[3]:+.3f} → {tunnel_pose(b)[3]:+.3f}',
                '、'.join(str(v) for v in range(12,floor(TOTAL),16) if a<=v<b and abs(GATE_S-v)>=10))
               for i,(a,b) in enumerate(pairs(BLACK),1)])
    doc.say('每段以桩号裁成连续弯带。岩壁厚 800，铺面实厚 360，切灯龛退进净界 130。洞道原始净宽、净高各 8 m，关楼另开楼腔。暗段只屏蔽未显露的远段，正关闭合时保留阻视和碰撞。')
    doc.table(['方向','车姿数','最窄处车轴 XY m','车轴朝向 °','离散净隔 m','扣误差后 m'],
              [(d,len(t['poses']),xyz(v[3][:2]),f'{degrees(v[3][2])%360:.3f}',f'{v[1]:.5f}',f'{v[0]:.5f}')
               for d,v in zip(['进山','下山'],t['results'])])
    doc.say(f'龙车长 9.0、宽 3.2、高 4.8 m，轴后 3.5，轴前 5.5。两端按最大坡扩大到 {t["dims"][0]:.3f} 和 {t["dims"][1]:.3f} m。'
            f'轴心步长不大于 50 mm，双向分别扫过整段，按车角随动速度和弓高扣减连续误差。'
            f'坡折估算 {t["bend"]:.3f} m，小于俯仰预留 0.450 m。扣后洞内车顶余 {t["ceiling"]:.3f} m。',
            f'门楼 34 × 16 × 19 m。两扇各宽 4 300、厚 300，轴距 8 600。闭缝背角削 12，'
            f'端角半径 {hypot(PIVOT-.012,THICK)*1000:.2f} mm。按 0.5° 步长从闭合至 90° 止扣。'
            f'双扇全开后净宽 {t["door"]:.3f} m，门北边梁底扣去 8 × 5 / 72 后净高 {t["soffit"]:.3f} m。'
            '门南止车，验诏与收鞭在车道外。北室折梯四跑共六十级，+4.60 望廊只从门北上。',
            f'正关直段双车各偏中线 {t["lane"]:.4f} m。车间与车墙净隔均为 {t["meeting"]:.4f} m，满足 0.50 m 余量。'
            '迎面车在弯道外轮放。并列验算限于门心直段，不推广到 R12 弯。')
    doc.head(3,'七宿日用与枝梢')
    doc.say('井木犴自泉西取水。井口 +49 到堰鼻水面 +46，东渠至苗圃 +28，南支至石潭 +12。'
            '引水在祠阶北，鬼金羊由南侧短阶上祠，祭案与旧祀库分处。'
            f'过渠岩桥中心净高 {W.out["hydraulic"]["RIDGE_S/FORK8"][4]:.3f} m，四角最小 {A.cross[0]:.3f} m，'
            f'在 XY {xyz(A.cross[1])}，限值 1 m。该桥只跨 W8。',
            '星日马把等候、迎人分列在坪北。客厨从北口向西送膳，过十字进候关坪。翼宿长匣向东送车场。轸宿五泊位居西，换乘棚居东，北口 6 m。I28 接 I29 只传递步行，车不登栈。',
            f'建木由下游南岸经 I35 +5 接枝，沿 {distance(*road("TREE")[1:]):.3f} m 引板上至 +8，'
            '向南转上二十五级后抵 +12 的枝背。站台止于 Y176，外域树身保留限镜，不连角栈、海泉或北岸。')



def north_notes(doc):
    n=NORTH
    doc.head(3,'进场、避车、卸台、空返')
    doc.say('车路按[蛟龙山车驾原脚本](../技术参考/蛟龙山车驾.py)的语法树复读。保留旧图局部轴，原点平移至世界 (−923, −880, 24.8) m。'
            '原点供西坳量尺，不能再叠加关卡原点。I20 至 I57 共线 30 m，由 TG-F 负责该段。'
            f'甲乙弯半径各 12 m，弯间直段 16 m。按 4% 走 {W.out["haul"]-96:.3f} m 到乙弯末，取整到 +28.148，余下直段 96 m。'
            '两弯、南坪、避车线逐姿与原式对照。轮轴采样不大于 50 mm。')
    doc.table(['工况','采样数','轴心局部 XY m','实量 m','扣后 m','对新增障碍 m','新增控制件'],
              [(k,len(W.out['north_'+r]),xyz(v[3][:2]),f'{v[1]:.4f}',f'{v[0]:.4f}',
                f'{a[0]:.4f}',a[3]) for k,r,a in zip(('进场','回转','空返','避车'),
                  ('poses','loop','down','bay'),A.fixture) for v in [W.out['north'][k]]])
    doc.say(f'满载前后各 5 m，卸空后轴后余 2 m，宽 2.2 m。书库以南留 52 × 11 m 硬坪，上车停在 {xyz(n["park_m"])}，空车从南侧通过，'
            f'两车相隔 {W.out["pass_gap"]:.3f} m。库东隔火干沟下切，车过沟头。'
            '南门外 3 × 2 m 的过渡板只供装卸行人。石脚架高 240，卷柜南开，库内不置火。',
            f'西口净 6 m，轴心停在 {xyz(n["dock_m"])}。车北侧至卸料台 {W.out["dock_gap"]:.3f} m。'
            f'试验木料 6 × 1.2 × 0.52 m，横置北移 14 m，经 3 m 宽移料板送案。东端离{A.transfer[1]} {A.transfer[0]:.3f} m，梁下余 {A.transfer[2]:.3f} m。'
            '坪东 38 × 30 m 只回空车，按 R10 先右 60°、左 300°、右 60°，出西口原路下山。回转期间不再进车。',
            'I36 起净宽 2.4 m，低于料车连双侧余量所需 3.2 m。第一段八级驮阶承接 +28.148 至 +29.500。'
            '危月燕从支阶登楼，驮道从楼下不断。虚宿宽阶在路北，I25 低鞍南脊到 I56 墙前止步。墙内测坡尾点只用作总控比读，未生成穿墙路段。')
    doc.head(3,'斗库两肩与牛女用水')
    doc.say('来水谷 +104 入斗库，库底 +71，常水 +86，汛水 +87，坝顶 +89。西闸升 3.60 m 时，板底 +84.60，'
            '闸下 +83 向西供牧坡和织院。东肩溢槛 +85.40，常水和汛水过堰。库面等于槛顶或试降到 +85.30，石沟断流，白瀑停挂。',
            'I26 坝脚 +69，北行 5 m 后一百级到 +84 巡坪。迎水面留九米整砌，背水三米单独放样。巡坪南沿与末级踏口对齐，西折补升 5 m 至坝顶。东肩以下是无人石沟，禁设桥、栈道、暗渡。'
            '去箕宿须走束木山西腰。',
            f'高渠过牛栏以北，OX +77 向南以侧管给 OX_USE +76，管底高出槽内汛水 {1000*A.returns[0]:.0f} mm。'
            f'余水至沉沙池 +73，再到濯池 +72。洗水落沟口 +70.50，高出污池满水 {1000*A.returns[1]:.0f} mm。'
            '池满停洗清运，绝无回接。织院北织南晒，运往虚宿的水从另设的路边汲水槽装驮。',
            '驿溪另从南麓泉 +27.60 出露，分引口 +26.80 分往 H08 和 H11。按 W3 交给西北区，和斗库西渠隔开。')


def west_notes(doc):
    doc.head(3,'西磴、祭牲和石罅')
    doc.say('金阶在 I18 交给双阙，双阙与山口驿由 TG-D 自行建模。I19 转向西磴，I24 分向刻崖与山腰道。'
            '奎木狼从哨亭东门察阙，刻面四方只排位置，不拟铭文。娄宿祭牲与驿马分栏，东南角随山道向西收进。',
            f'天河从 SOURCE ({xyz(pt("SOURCE"))}) 出露，自西向东交 H01。腰道从 X −1210 一侧绕上石罅背坡，'
            f'按主路半宽与保守水边扣除后净隔 {A.gaps[1]:.3f} m。I21 下仓道偏向南岸，沿途无需渡河。')
    doc.head(3,'仓门到营门')
    doc.say('胃土雉在仓东门核粮。西仓三十六座通风石墩顶离地 880，面板厚 320，仓内地坪 +29.20。土符在门北。'
            '仓内六格留中轴出粮，八级 150 × 480 接东晒场。入市粮东下 I21，军粮沿腰道南送。',
            '昴日星官在转坡亭分巡，毕宿围猎止于东篱，觜宿石隙东入西止。参宿东门净 8 m、梁下 5.2 m，'
            f'交粮案退在营外北侧，离运粮道有效边 {A.spaces["营前接粮"][0]:.3f} m。'
            '另走腰道由营外南下，经 I27 越鞍。接井宿北坡，不切泉眼。')
    doc.table(['交接','路线','世界起讫点 m','净宽 m','最大实坡 %'],[
        (title,k,xyz(A.net[k][0])+' → '+xyz(A.net[k][-1]),fmt(R[k]['width_m']),f'{tc.grade(A.net[k]):.3f}')
        for k,title in [('WEST_F','金阶'),('SHOULDER','西磴'),('RIDGE_W','背坡'),('GRAIN','仓道')]])


def east_notes(doc):
    doc.head(3,'草谷与交马')
    doc.say(f'北坎止步，斗箕之间无桥。沿扬场中轴 X1108 横切，峡中汛水 {A.bank[1]:+.3f} m，场坪 +56。南侧石梁按白盒假设保留到 +66，校核西端较高水头后仍留一米以上。'
            '扬场南棚卸谷，草谷由西南角经 LOWLAND 到西腰，绕开尾宿长岭、心宿烽台的登高阶。'
            '交马坪北卸料，南侧交缰。房日兔在东侧育驹，轮牧分批引往西口。'
            'I44 交马坪经 I17 接东路，沿太微北墙绕行，经三台、文昌、驿道至御马监北门。本卷只放样本区一侧。')
    doc.table(['载具','长 × 宽 × 高 m','转弯半径 m','每向车姿数','正向最小 m','逆向最小 m','正向控制点 XY m'],
              [(label,sizes((v['dims'][0]+v['dims'][1],2*v['dims'][2],v['height'])),fmt(v['r']),len(v['poses']),
                *[f'{q[0]:.4f}' for q in v['results']],xyz(v['results'][0][3][:2]))
               for label,v in [('轮牧单马 HORSE',A.herd),('拆载驮畜 PACK',A.pack)]])
    doc.say('白盒假设以马身和驮包平面外廓做双向扫掠，净高另扣 300 mm。入口前后取直，弯道切圆平顺，半步行程与边界弓高保守扣除。'
            '该项验证单匹通行，不推导千匹同时交接。北卸与西行在交点分时放行。')
    doc.head(3,'岩盖上方与角栈')
    v=A.board
    doc.say(f'氐宿西缘接内坡，亢宿风口另行东上。RIDGE_E 在世界 X 1048 跨过地下水线，'
            f'扣除覆岩要求后对汛水剩余 {W.out["hydraulic"]["RIDGE_E/SINK"][4]:.3f} m。岩盖连续封闭，不由风口下潜。',
            f'角宿木栈 K0 至 K120 共三十跨，跨距 4 m，轴向坡度 {100*TILT:.4f}%。铺面从 +{board_point(0)[2]:.3f} 升至 +34。'
            'K58 靠山提栏开启后，沿 2.8 m 净宽石阶上肩。北跑十八级到 +36.28，南跑十七级接 +39 守栈台。'
            '沿栈南下则经 I29 绕崖嘴到 I28。',
            f'板宽 4.4 m。逐跨从旋转后的栏边、柱角反算，最小对称净宽 {v["clear"]:.5f} m。'
            f'崖嘴折角 {degrees(TURN):.3f}°，末根西柱退 {1000*CORNER_RETURN:.0f} mm。'
            f'南段 4 m 净带外另余 {1000*A.elbow[0][0]:.2f} mm，控制件为{A.elbow[0][1]}。')
    doc.table(['角栈构件试算','输入或算法','结果'],[
        ['横梁反力','5 kN/m² × 4.4 × 4.0 m² 加 12 kN 端载',f'{v["F"]:.3f} kN'],
        ['根部弯矩','均布合力臂 2.2 m，端载臂 4.2 m，暂不计三角撑分担',f'{v["M"]:.3f} kN·m'],
        ['梁缘应力','340 × 580 mm，截面模量 bh² / 6，试算上限 16 MPa',f'{v["S"]:.3f} MPa'],
        ['锚孔','31 排横梁，每排双层各两支，径 52，埋深 1 800，垫板厚 42','124 支'],
        ['上排单锚拉力','上下排距 3 m，两支均分',f'{v["T"]:.3f} kN'],
        ['拉剪组合','单支抗拔 65、抗剪 45 kN，(T / 65)² + (F / 4 / 45)²',f'{v["ratio"]:.4f} ＜ 1']])
    doc.say('这些作用值和抗力只用于游戏白盒选型。少一支上排有效锚时超限。实岩、木材缺陷、接头疲劳、动力与耐久均未作现实工程鉴定。')
    doc.head(3,'岩峡白瀑与海下分泉')
    doc.say(f'W7 东泄经 GORGE、LIP 到 WHITE。W1 自 H03 伏入 SINK，经跌坎深潭 CAVE、岩棚 HEAD 分入两泉。'
            f'按水口中心距扣除双方半宽，白瀑到北、南泉净隔分别为 {A.coast[0]:.3f} m、{A.coast[1]:.3f} m，均大于 928 m。'
            f'沿全水系另核 W1 与 W7 水边最近 {W.out["banks"]["W1/W7"]:.3f} m，口距与全线水边距各自量取。',
            f'北海高潮时北、南泉尚有 {A.heads[0]:.2f} 和 {A.heads[1]:.2f} m 水头。'
            '虚线只供读取水力方向，地下不设可行走洞道。潮、汛复核限于给定水位，不涉及来水量、糙率、库容和泄洪历时。')



def survey_book(doc):
    doc.head(2,'断面与坡折交接','survey')
    doc.say('下表是从两端局部关卡坐标独立复原的世界毫米值。左、右均朝 direction_refs 的前点至后点辨认。'
            '水口中心标常水，四角下限在渠底，上限为渠底加净高。I56 表内保留南侧测坡读数，现场止于北墙前。',
            '四张 SVG 的 survey 元数据保留五点坐标、相邻实坡、地标、院口和坡折点。道路和水口各自按原宽接缝。'
            '同图内可从分图号定位到分组，例如 TG-F-001-04 是关楼。')
    doc.table(['端口','名称','中心 XYZ mm','左下 XYZ mm','右下 XYZ mm','右上 XYZ mm','左上 XYZ mm'],
              [(k,ports[k]['name'],*[mm3(q) for q in A.faces[k]]) for k in sorted(A.faces)])
    doc.table(['端口','交接层','宽 × 高 m','坡向参照','相邻实坡 %','限坡 %'],
              [(k,' ↔ '.join(W.levels[e['sublevel']]['zone'] for e in v['ends']),
                sizes([v['width_m'],v['clear_m']]),
                ' → '.join(t if isinstance(t,str) else '('+xyz(t)+')' for t in v['direction_refs']),
                ' / '.join(f'{r} {grade:+.3f}' for r,grade in W.out['adjacent'][k]),
                fmt(v['grade_max_pct'])) for k in sorted(A.faces) for v in [ports[k]]])
    doc.head(3,'区内道路折线')
    doc.say('下表只列本区路径和衔接面，三维折点为世界米。SOUTH 的平面圆弯和西段料车的轴迹由前述圆弧放样。D 区续接的驿道、B 区续接的东路均从界面接读。')
    for i,k in enumerate(MOUNTAINS):
        doc.head(4,k+' · 主路与支段')
        doc.table(['线路','路名','宽 × 高 m','控制折点 XYZ m','最大折线坡 %'],
                  [(n,R[n]['name'],sizes([R[n]['width_m'],R[n]['clear_m']]),
                    ' → '.join('('+xyz(pp)+')' for pp in A.net[n]),f'{tc.grade(A.net[n]):.3f}')
                   for n in ROUTES[i].split()])
    doc.head(3,'本区水头与水底')
    doc.say('有向边从上游读到下游。以 27 处区内水点追踪全网，检查常态与汛态方向。W3 在本区外交瑶池，外域同水位堰槛按总控停泄条件读取。')
    doc.table(['水系','节点','名称','世界 XY m','有效宽 m','底 Z','常水 Z','汛水 Z','去向'],
              [(sys,k,node['name'],xyz(pt(k)[:2]),fmt(node['width_m']),fmt(node['bed_m']),fmt(z(k)),
                fmt(node['flood_m']),'、'.join(b for a,b in edges if k==a) or '收水')
               for sys,edges in A.water.items()
               for k in dict.fromkeys(q for pair in edges for q in pair if inside_f(pt(q))) for node in [nodes[k]]])
    doc.say('[返回图册目录](#start)')


def qc_book(doc,stats):
    doc.head(2,'校验记录与继承条件','review')
    doc.say('单人自审，修后通过。验收条件为图、表、地标同版，端口世界毫米零差，正向工况留足项目净界，'
            '反例按预期拦截，Edge 全图检查无误，手册每图与每条清册均能定位。无需制作人决断。',
            '基线 cd11f38。并行阶段 2 使用工作区只读的阶段 1 总控，校验以输入版本与指纹为准。'
            '改动仅限 TG-F 生成器、四张 SVG、清册与本册。原区图、总图、主文及人物留给阶段 3 汇编。')
    doc.head(3,'净带复核')
    doc.table(['检查位置','控制构件','扣后最小间距 m'],
              [(k,v[1],f'{v[0]:.5f}') for k,v in A.spaces.items()])
    doc.say('外栏和实物取四角旋转后到道路或较宽渠边的最小间隔。小门按内转 90° 逐度复量，扣全扇厚与端部半步弧长。'
            '古祠门侧石础最紧，改础径或扇厚后须重验。门洞净高 3.8 m，侧房与棚下梁底 4.9 m。'
            '关楼东北值室与危楼西侧梯井均已分截承梁，复验井口无梁板穿入。')
    doc.head(3,'切顶、拾取与通行')
    doc.say(f'按[建筑相机技术方案](../技术参考/俯视角CRPG室内与建筑相机技术方案.md)使用 35°、45°、60° 斜视。'
            f'一般屋面以起檐 5.34 m、出檐 0.60 m、入门缓冲 0.40 m 估算切顶预触发距离。'
            f'沿门中线测至地面为 {A.camera[1][0]:.3f} 至 {A.camera[0][0]:.3f} m。屋面、厅内和门口分触发，出门延时 0.15 s。'
            '关楼、危楼另用楼梯进度判层，上行 65%、下行 35%。',
            '屋面消隐保影，前墙柱与灯具局部切视。通行板、实阶和岩背保留碰撞。FloorMask 管显示和拾取，不能撤承重。'
            'ActorFloor 与 ViewFloor 分开，闭门仍阻视，隐藏层不接收点击。B01 至 B05 以洞道里程控暗，不把岩后暴露给相机。',
            '待实玩复核三处。队伍在门南停下，开扇再穿关，核王灵官和验诏台未被遮黑。沿危楼折梯上下切层，核楼板保影、层下不可误选。'
            '角栈 K58 提栏转向再回到下栈，核踏口、止栏、上层拾取与海侧镜头。这里尚未进行 UE5 实机相机或导航测试。')
    doc.head(3,'可复现的反例')
    doc.say('每轮只改内存副本的一处输入。代码要求命中指定错误，其他异常、错码和未触发均判失败。总控自身的反例单独计数。')
    doc.table(['序','前提与改动','命中的判据','结果'],
              [(i,title,tag,'拒绝') for i,(title,tag) in enumerate(A.checks,1)])
    doc.head(3,'四山联查与自决记录')
    doc.table(['对照范围','已核查内容','本轮处理'],[
        ['[总控图](天宫UE5总控与坐标分区图.svg)与[天庭总图](钟山天庭总图.svg)','地标、方向、岭路、南关、河源与海口','按总控输出四张新图'],
        ['[平邪山](平邪山区域地形图.svg)、[天市](天市垣坊市图.svg)、[太微](太微垣朝堂图.svg)','候关、三岔、市道、津路、朝天道和建木南岸接点','旧图保留'],
        ['[蛟龙山](蛟龙山区域地形图.svg)、[七宿](蛟龙山七宿图.svg)、[西段详图](蛟龙山西段布局详图.svg)、[紫微](紫微垣内宫图.svg)','进返车位、危楼人阶、虚宿止步、斗库分流','车路按原轴复算，旧图保留'],
        ['[劲草山](劲草山区域地形图.svg)、[西北天门](西北天门与瑶池图.svg)、[驿监](天厩驿与御马监布局图.svg)','上下口、河源绕行、仓道、交马方向','只接本侧端面'],
        ['[束木山](束木山区域地形图.svg)、[御马监](御马监内部布局图.svg)','北峡无桥、马群交接方向、氐亢伏流、木栈东肩','只接本侧端面']])
    doc.say('B 级抽查取角栈末柱。保留接缝与栈宽，西侧最后一跨缩为 3.001 m，放弃整齐等跨到折点的做法。'
            '若改栏柱截面或 I28、I29 方向，须重算两侧净带、局部荷载和接头。',
            '井泉岩桥仅因 W8 与岭道实交而设。鬼宿祠、引渠按现行两侧关系保留。北墙、斗箕峡、水下岩隙与建木根部均不增设通路。'
            '人员依据[钟山天庭分册](../人物设定/03_钟山天庭.md)与总控登记，空间以[星官布局](天宫布局与星官.md)和四山正文为准。')
    doc.head(3,'复验命令与版面')
    doc.say('在仓库根目录运行。第一条从源表生成四图、单件 JSON 和本册。后三条只读，最后一条联查阶段 1 图文。',
            '~~~powershell\npython 技术参考/天宫施工图_TG-F.py\n'
            'python 技术参考/天宫总控校验.py --check --objects 技术参考/天宫施工物件清册_TG-F.json\n'
            'python 技术参考/天宫施工图_TG-F.py --check --edge\n'
            'python 技术参考/天宫总控校验.py --check --edge\n~~~')
    doc.table(['图号','分图','正文可见文字','描边线段','裁切','互压','压线','空字'],
              [(k,len(v['index']),v['texts'],v['segments'],0,0,0,0) for k,v in stats.items()])
    doc.say('本版验收采用 Microsoft Edge 无头渲染。等待字体加载后取真实字框，逐项与图框、同图文字和全部描边线段比对。'
            '原幅 DOM 与整页栅格分别检查，逐行还原 PNG 首栏颜色，抽核页首、页尾与每一排左侧图签。截图和浏览器配置全部置于自动清理的临时目录。'
            '改动文案、字体、路径、净空、构件姿态、坡折或水位后，须重新执行对应测量与全幅检查。')



def objects_book(doc):
    doc.head(2,'全部单件放样清册','objects')
    doc.say('清册逐件对应 JSON。全册共用 TG-F、L_TG_SiShan、ROC。图号与父基点在各表上方。'
            '切组列给出后缀，与表头所列父前缀直接拼接。首两位为层号，B01、B02 为同院分栋。'
            '三围沿单件局部轴量，所有高度从底面向上。方位角以度计。')
    for i,sites in enumerate(SITES,1):
        doc.head(3,f'{MOUNTAINS[i-1]}　TG-F-{i:03}')
        for k in sites:
            s=A.sites[k]
            doc.head(4,f'{k}　{s.name} · {len(s.parts)} 件',site_jump(k))
            doc.say(f'[回图 {i}](#plate-{i})　·　[图册目录](#start)　·　详图 {CORE[s.id]}　·　{s.who}　·　'
                    f'父坐标 {xyz(s.meta["world_cm"])} cm　·　切组前缀 {s.meta["fade_group"]}。',s.memo)
            if s.halls:
                doc.table(['栋号','主体','开间轴距 mm','进深轴距 mm','梁下 mm','门向及全开净宽'],
                          [(f'B{j:02}',h.name,' / '.join(dim_labels(h.posts)),' / '.join(dim_labels(h.depth)),
                            round(h.clear*1000),'开敞' if h.opened else f'{h.side} {round(h.door*1000)} mm')
                           for j,h in enumerate(s.halls,1)])
            doc.table(['单件 ID','构件','局部 XYZ m','世界 XYZ cm','L × W × H mm','角度 °','切组尾','相机','材质','放样与用途'],
                      [(r['id'],r['name'],xyz(r['local_m']),xyz(r['world_cm']),sizes(r['size_mm']),
                        f'{r["yaw_deg"]:.6f}'.rstrip('0').rstrip('.'),r['fade_group'][len(s.meta['fade_group']):],
                        r['camera_rule'],r['material_group'],r['note']) for r in (o.row for o in s.parts)])
    doc.say('[返回图册目录](#start)')


def manual(stats):
    doc=Manual()
    doc.head(1,'TG-F　四山二十八宿、南天门与建木 · 建筑施工说明与物件清册','start')
    doc.say(f'钟山天庭 · 阶段 2　｜　{D["contract_version"]}　｜　35 处地标，28 个交接面，'
            f'{sum(len(r["index"]) for r in stats.values())} 幅分图，{len(A.rows):,} 件独立物件。',
            '[放样规范](天宫世界UE5施工规范与放样表.md)　·　[唯一坐标源](../技术参考/天宫UE5放样坐标.json)　·　'
            '[生成与校验](../技术参考/天宫施工图_TG-F.py)　·　[单件 JSON](../技术参考/天宫施工物件清册_TG-F.json)',
            '[接面与纵坡](#survey)　·　[实测、反例与继承](#review)　·　[逐件放样](#objects)')
    doc.table(['施工卷','内容','地标','分图','物件','原幅入口'],
              [(f'[{k} {MOUNTAINS[i-1]}](#plate-{i})',intro,len(SITES[i-1]),len(stats[k]['index']),
                A.counts[k],f'[打开 SVG]({link_plate(i)})')
               for i,(k,intro) in enumerate(zip(stats,['穿山关楼、七宿、南岸枝梢','车驮换装、祭场、高渠与水库',
                         '河源、祭牲、仓粮与军营','断峡、交马、崖栈与海下分泉']),1)])
    doc.head(2,'放样方式')
    doc.say('本册用于 K8 游戏场景搭建。以天津第五段中心线与御道中轴在常水工况桥面的交点为世界原点。'
            '世界 +X 东、+Y 南、+Z 上，1 m = 100 cm = 100 UU。俯视由东向南为正角。'
            '关卡 L_TG_SiShan 原点 (340, 840, 0) m，关卡原点只在层坐标换算时用一次。',
            '单件底面中心以父地标基面中心为原点。逐轴核对 10 × world_cm = 10 × building.world_cm + 1000 × local_m。'
            '两端均取十进制整数毫米。单件按自身长度、宽度、高度放样后旋转一次。'
            '院内主体受地标包络约束。院外支段、落差、水工和栈下构件从同一父点量取，逐角核查实际地块。',
            'ROC 取石崖凿道、木栈与汉唐关隘水工。普通梁下 4.9 m，工作范围 4.6 至 5.2 m。'
            '按 100% 原幅打印，1∶80 每米占纸上 12.5 mm，1∶100 每米占 10 mm。缩印或浏览时先校图尺。'
            '地标平面正北朝上，折展剖面、法向大样按各自箭头与题注。',
            '斜件以水平投影和高差给出包络。铺板、步级取实厚沿坡建模，弧洞用桩号和切线逐段扫掠。'
            '错层构件按剖面裁剪，不能把折梯、岩窝、坡面或遮黑体的外包盒当作实体阻挡。',
            f'总控坐标 SHA-256　{digest}')
    for i,notes in enumerate((south_notes,north_notes,west_notes,east_notes),1):
        plate_intro(doc,i,stats[f'TG-F-{i:03}'])
        notes(doc)
        doc.say('[返回图册目录](#start)')
    survey_book(doc)
    qc_book(doc,stats)
    objects_book(doc)
    return '\n'.join(doc.lines).strip()+'\n'



# ------------------------ 手册的相对链接、表格和嵌图实测 ------------------------
LINK=re.compile(r'(!?)\[([^\]\n]+)\]\(([^)\n]+)\)')
TAG=re.compile(r'<a id="([a-z0-9-]+)"></a>')
ROW_ID=re.compile(r'^\| (TG-F-[A-Z0-9_]+-\d{4,}) \|',re.M)


def audit_book(md,svgs):
    tags=TAG.findall(md)
    index=set(tags)
    links=LINK.findall(md)
    pics=[(t,h) for marker,t,h in links if marker]
    need(len(tags)==len(index) and len(pics)==4,'手册锚点',tags)
    need(ROW_ID.findall(md)==[r['id'] for r in A.rows],'手册单件对版',len(A.rows))
    for i,(label,src) in enumerate(pics,1):
        k=f'TG-F-{i:03}'
        part=md.split(f'<a id="plate-{i}"></a>')[1].split('<a id=')[0]
        need(src==link_plate(i) and k in label and MOUNTAINS[i-1] in label and
             f'![{label}]({src})' in part and k in svgs,'图题对应',(label,src))
    for img,title,href in links:
        if href.startswith('#'):
            need(href[1:] in index,'手册内链',href)
        else:
            path=(BOOK.parent/href).resolve()
            need(ROOT in path.parents and (path.is_file() or (img and path.stem in svgs)),
                 '手册文件',href)
    need(not any(c in md for c in '\u200b\u200c\u200d\ufeff\ufffd'),'手册异常字符','编码')
    return len(links)


def book_html(md):
    """仅渲染本册使用的 Markdown 子集。图片直接引用本册相对路径，不转为缩略图或内联替身。"""
    def inline(v):
        def link(m):
            img,title,path=m.groups()
            if img:
                return f'<img src="{path}" alt="{title}">'
            return f'<a href="{path}">{title}</a>'
        return LINK.sub(link,html.escape(v))
    out=['<!doctype html><html lang="zh-CN"><head><meta charset="utf-8">',
         f'<base href="{BOOK.parent.as_uri()}/">',
         '''<style>body{font:16px/1.62 "Microsoft YaHei",sans-serif;margin:34px auto;
         color:#173946;width:94%;max-width:1520px;background:#fffef9} a{color:#046464}
         img{display:block;width:100%;height:auto} h1,h2{border-bottom:2px solid #b88649;padding-bottom:12px}
         h2{margin-top:42px}h4{font-size:19px}table{width:100%;border-collapse:collapse;font-size:14px}
         td,th{padding:7px;border:1px solid #c3cecb;text-align:left;vertical-align:top;overflow-wrap:anywhere}
         th{background:#173946;color:white}tr:nth-child(2n){background:#ecf3f0}
         table.items{table-layout:fixed;font-size:13px}table.items td:first-child{width:13%}
         table.items th:last-child{width:18%}table.items th:nth-child(6){width:6.4%}
         pre{white-space:pre-wrap;background:#e6efe9;padding:20px}</style></head><body>''']
    arr=md.splitlines()
    j=0
    while j<len(arr):
        line=arr[j]
        j+=1
        if not line:
            continue
        if TAG.fullmatch(line):
            out.append(line)
        elif line.startswith('~~~'):
            out.append('<pre>')
            while arr[j]!='~~~':
                out.append(html.escape(arr[j])+'\n')
                j+=1
            j+=1
            out.append('</pre>')
        elif line.startswith('#'):
            h,title=line.split(' ',1)
            out.append(f'<h{len(h)}>{inline(title)}</h{len(h)}>')
        elif line.startswith('|'):
            need(arr[j].startswith('| ---'),'表头',line)
            j+=1
            out.append('<table class="items">' if line.startswith('| 单件 ID') else '<table>')
            head=True
            while True:
                tag='th' if head else 'td'
                out.append('<tr>'+''.join(f'<{tag}>{inline(cell.strip())}</{tag}>'
                           for cell in line.strip('|').split('|'))+'</tr>')
                head=False
                if j>=len(arr) or not arr[j].startswith('|'):
                    break
                line=arr[j]
                j+=1
            out.append('</table>')
        else:
            out.append('<p>'+inline(line)+'</p>')
    return ''.join(out)


BOOK_DOM=r'''<script>
window.addEventListener("load",async()=>{
 await document.fonts.ready;
 const all=s=>Array.from(document.querySelectorAll(s));
 const items=all("table.items tr td:first-child");
 const anchors=all("a[href]").map(t=>t.getAttribute("href"));
 const errors=anchors.filter(t=>t.startsWith("#")&&!document.getElementById(t.slice(1)));
 const figs=all("img").map(el=>[el.getAttribute("src"),el.alt,el.naturalWidth,el.naturalHeight,
    el.complete&&el.getBoundingClientRect().height>100]);
 const trunc=all("td,th").filter(el=>el.scrollWidth>el.clientWidth+1).length;
 const values={status:document.fonts.status,figs:figs,links:anchors.length,broken:errors,
  tables:all("table.items").length,rows:items.length,unique:new Set(items.map(v=>v.textContent)).size,
  empty:items.filter(c=>!c.textContent.trim()||!c.offsetHeight).length,
  trunc:trunc,overflow:document.documentElement.scrollWidth>window.innerWidth+1};
 const msg=document.createElement("pre");
 msg.id="book";msg.textContent=JSON.stringify(values);
 document.body.replaceChildren(msg);
});
</script></body></html>'''


def edge_book(md,stats,links):
    with tempfile.TemporaryDirectory(prefix='K8-TGF-Book-') as name:
        folder=Path(name)
        src=folder/'read.html'
        src.write_text(book_html(md)+BOOK_DOM,encoding='utf8')
        response=tc.run_edge(folder,src,'--window-size=1680,1150','--virtual-time-budget=7000','--dump-dom')
        result=re.search(r'<pre id="book">(.*?)</pre>',response,re.S)
        need(result,'手册 DOM',response[-350:])
        obj=json.loads(html.unescape(result[1]))
        need(obj['status']=='loaded' and len(obj['figs'])==4 and obj['tables']==35 and
             obj['rows']==obj['unique']==len(A.rows) and not obj['broken'] and not obj['overflow'] and
             not obj['empty'] and not obj['trunc'] and obj['links']+4==links,'手册显示',obj)
        for i,((src,title,x,y,ok),v) in enumerate(zip(obj['figs'],stats.values()),1):
            need(ok and src==link_plate(i) and MOUNTAINS[i-1] in title and
                 abs(x-v['width']*96/25.4)<1 and abs(y-v['height']*96/25.4)<1,
                 '嵌图显示',(src,x,y))
    need(not folder.exists(),'手册临时目录',folder)
    return obj



def main():
    global A
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='只读复算并逐字比对本区六项成果')
    parser.add_argument('--edge',action='store_true',help='Edge 实测四张原幅及手册，自动清理临时文件')
    args=parser.parse_args()
    A=analyze()
    svgs=full_sheets()
    stats=sheet_audit(svgs)
    md=manual(stats)
    links=audit_book(md,svgs)
    bills=serialize(A.rows)
    expected={BOM:bills,**{OUT/(k+'.svg'):svg for k,svg in svgs.items()},BOOK:md}
    need(SOURCE.read_text('utf-8-sig')==raw,'总控变更','请按新源重放')
    for path,value in expected.items():
        if not args.check:
            write_changed(path,value)
        need(path.is_file() and path.read_text('utf-8-sig')==value,'派生成果漂移',path)
    actual=json.loads(BOM.read_text('utf-8-sig'),object_pairs_hook=tc.unique)
    need(audit_objects(actual,A.sites)==A.counts and actual==A.rows,'清册回读',BOM)
    atlas={key:(OUT/(key+'.svg')).read_text('utf-8-sig') for key in stats}
    need(sheet_audit(atlas)==stats and audit_book(BOOK.read_text('utf-8-sig'),atlas)==links,
         '图册对版',BOOK)
    print('PASS',ZONE,D['contract_version'],digest[:12],f'{len(A.sites)} 地标，28 宿，{len(A.faces)} 接口，接面最大差 0 mm')
    print('PASS',len(actual),'单件 /',len(actual)*3,'轴 / object_schema、毫米坐标与分层逐项通过')
    print('PASS XML',len(stats),'张，',sum(len(v['index']) for v in stats.values()),'幅分图，',
          sum(v['texts'] for v in stats.values()),'文本，',sum(v['segments'] for v in stats.values()),'线段')
    for key in stats:
        print('    ',key,A.counts[key],'件',stats[key]['width'],'×',stats[key]['height'],'mm')
    t=A.tunnel
    print(f'PASS 山腹 K{TOTAL:.3f} m，双向各 {len(t["poses"])} 姿态，净余',
          ' / '.join(f'{v[0]:.5f}' for v in t['results']),
          f'm，开扇净宽 {t["door"]:.3f}，梁下 {t["soffit"]:.4f}，直段并车 {t["meeting"]:.4f} m')
    print('PASS 西坳',' / '.join(f'{k} {v[0]:.4f}' for k,v in W.out['north'].items()),
          f'm，横木 {A.transfer[0]:.3f} m')
    print(f'PASS 单马 {A.herd["results"][0][0]:.4f} m，驮畜 {A.pack["results"][0][0]:.4f} m，'
          f'角栈净宽 {A.board["clear"]:.5f} m，组合 {A.board["ratio"]:.5f}')
    print(f'PASS W1 W3 W7 W8，井渠最小净高 {A.cross[0]:.4f} m，白瀑海泉净隔',
          ' / '.join(f'{v:.3f}' for v in A.coast),'m')
    print('PASS TG-F 反例按预定判据拒绝',len(A.checks),'/',len(A.checks))
    print('PASS 手册',links,'处链接及图片，断链 0')
    if args.edge:
        for key,svg in atlas.items():
            r=edge_test(key,svg)
            need(all(r[k]==stats[key][k] for k in ('segments','texts')),'Edge 图元覆盖',key)
            print('PASS Edge',r['ua'].split('Edg/')[-1],key,
                  ' '.join(f'{k}={r[k]}' for k in ('texts','segments','clips','overlaps','lines','empty','undrawn')),
                  f'成像抽点 {r["raster_samples"]}，整页 PNG 与临时目录已清理',flush=True)
        result=edge_book(md,stats,links)
        print(f'PASS Edge 手册 {len(result["figs"])} 图，{result["tables"]} 表，{result["rows"]} 件，'
              f'空行 {result["empty"]}，溢出 {result["trunc"]}，断链 0，临时目录已清理')
    print('PASS TG-F 只读对版完成' if args.check else 'PASS TG-F 出图与清册回读完成')


if __name__=='__main__':
    main()
