#!/usr/bin/env python3
"""K8 天宫一期总控。仅用 Python 标准库，按脚本位置读表，不导入会重绘旧图的脚本。

python 技术参考/天宫总控校验.py             验数、反证、刷新总图和规范数据区
python 技术参考/天宫总控校验.py --check     检查派生产物字节一致，禁止写入
python 技术参考/天宫总控校验.py --edge      另做本机 Edge 实际字形、线框与截图复检
"""
from __future__ import annotations

import argparse
import ast
import collections
import copy
import hashlib
import heapq
import html
import itertools
import json
import math
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from decimal import Decimal
from math import ceil, cos, dist, hypot, pi, sin
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / '技术参考/天宫UE5放样坐标.json'
ATLAS = ROOT / '天宫舆图/天宫UE5总控与坐标分区图.svg'
SPEC = ROOT / '天宫舆图/天宫世界UE5施工规范与放样表.md'
EPS = 1e-8
PAIRS = itertools.combinations


class Invalid(AssertionError):
    """错误码供负向用例核实，优化模式也不会停用校验。"""

    def __init__(self, code, detail):
        self.code = code
        super().__init__(f'{code} | {detail}')


def require(ok, code, detail):
    if not ok:
        raise Invalid(code, detail)


def unique(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, 'KEY', f'重复键 {k}')
        obj[k] = v
    return obj


def scaled(x, factor=1000):
    v = Decimal(str(x)) * factor
    require(v.is_finite() and v == v.to_integral_value(), 'GRID', x)
    return int(v)


def num(x):
    return f'{x:.3f}'.rstrip('0').rstrip('.') if x else '0'


def xyz(v):
    return ', '.join(map(num, v))


def segments(v):
    return zip(v, v[1:])


def pad(box, d):
    a, b, c, e = box
    return a-d, b-d, c+d, e+d


def corners(b):
    return [(b[0], b[1]), (b[2], b[1]), (b[2], b[3]), (b[0], b[3])]


def within(p, b, tol=EPS):
    return b[0]-tol <= p[0] <= b[2]+tol and b[1]-tol <= p[1] <= b[3]+tol


def gap(a, b):
    return hypot(max(0, a[0]-b[2], b[0]-a[2]), max(0, a[1]-b[3], b[1]-a[3]))


def delta(a, b):
    return dist(a[:2], b[:2])


def interp(a, b, t):
    return tuple(x+t*(y-x) for x, y in zip(a, b))


def nearest(p, a, b):
    dx, dy = b[0]-a[0], b[1]-a[1]
    n = dx*dx + dy*dy
    t = ((p[0]-a[0])*dx + (p[1]-a[1])*dy)/n if n else 0
    return interp(a, b, min(1, max(0, t)))


def intersection(a, b, c, d):
    """返回两段相交处各自的参数。共线退化情形由端点投影处理。"""
    x, y = b[0]-a[0], b[1]-a[1]
    v, w = d[0]-c[0], d[1]-c[1]
    den = x*w-y*v
    if abs(den) < EPS:
        return None
    i = ((c[0]-a[0])*w - (c[1]-a[1])*v)/den
    j = ((c[0]-a[0])*y - (c[1]-a[1])*x)/den
    if -EPS <= i <= 1+EPS and -EPS <= j <= 1+EPS:
        return i, j


def clearance(a, b, c, d):
    if intersection(a, b, c, d):
        return 0.
    return min(delta(p, nearest(p, u, v)) for p, u, v in
               ((a, c, d), (b, c, d), (c, a, b), (d, a, b)))


def edge_box(a, b, rect):
    if within(a, rect) or within(b, rect):
        return 0.
    ring = corners(rect)
    return min(clearance(a, b, c, d) for c, d in segments(ring+ring[:1]))


def inside_poly(p, poly):
    inside = False
    for a, b in segments(poly+poly[:1]):
        if (a[1] > p[1]) != (b[1] > p[1]):
            if p[0] < a[0]+(b[0]-a[0])*(p[1]-a[1])/(b[1]-a[1]):
                inside = not inside
    return inside


def interval(route, xy):
    return [nearest(xy, a, b)[2] for a, b in segments(route)
            if delta(xy, nearest(xy, a, b)) < EPS]


def span(route):
    return sum(delta(a, b) for a, b in segments(route))


def grade(route):
    return max(abs(a[2]-b[2])*100/delta(a, b) for a, b in segments(route))


class World:
    """表中 ID 只解引用一次。同一物理节点不在路线、图纸、正文再存一份坐标。"""

    def __init__(self, data):
        self.d = data
        self.levels = data['sublevels']
        self.zones = data['zones']
        self.lm = data['landmarks']
        self.ports = data['cross_zone_interfaces']
        self.roads = data['routes']
        self.waters = data['water_systems']
        self.nodes = {}
        self.points = dict(data['control_points'])
        for k, v in self.lm.items():
            self.points[k] = [scaled(i, 10)/1000 for i in v['world_cm']]
        for k, v in self.ports.items():
            self.points[k] = v['world_m']
        for g in self.waters.values():
            for k, v in g['nodes'].items():
                require(k not in self.nodes, 'WATER_ID', k)
                self.nodes[k] = v
                if 'world_m' in v:
                    self.points[k] = v['world_m']
                else:
                    require(k in self.ports and self.ports[k]['kind'] == 'water', 'WATER_PORT', k)
        expect = len(self.lm)+len(self.ports)+len(data['control_points'])+sum('world_m' in n for n in self.nodes.values())
        require(len(self.points) == expect, 'ID', '节点标识重复')
        self.tiles = [(s, t) for s, v in self.levels.items() for t in v['rects_xy_m']]
        self.out = {}

    def pt(self, k):
        return self.points[k] if isinstance(k, str) else k

    def path(self, k):
        return [self.pt(x) for x in self.roads[k]['points']]

    def rect(self, k):
        x, y, _ = self.pt(k)
        l, w, _ = self.lm[k]['size_m']
        return x-l/2, y-w/2, x+l/2, y+w/2

    def owners(self, p):
        return {s for s, b in self.tiles if within(p, b)}

    def z(self, k):
        return self.pt(k)[2]

    def runs(self, group):
        for r in self.waters[group]['reaches'].values():
            yield from segments(r['path'])

    def cover(self, a, b, name):
        # 切分于全部矩形边界，不能只测两端，防止越过凹角又返回。
        cuts = {0., 1.}
        for _, t in self.tiles:
            for j in range(4):
                i = j % 2
                if a[i] != b[i]:
                    q = (t[j]-a[i])/(b[i]-a[i])
                    if 0 < q < 1:
                        cuts.add(q)
        candidate = self.owners(a) & self.owners(b)
        for u, v in segments(sorted(cuts)):
            candidate &= self.owners(interp(a, b, (u+v)/2))
        require(candidate, 'SEAM_MISSING', f'{name} {a} → {b}')
        return candidate


def check_objects(w, rows):
    schema = w.d['object_schema']
    require(set(schema['properties']) == set(schema['required']) ==
            set('id name zone sheet sublevel building world_cm local_m size_mm yaw_deg fade_group camera_rule material_group arch_style note'.split()),
            'SCHEMA', '单件字段漂移')
    used = set()
    for o in rows:
        require(isinstance(o,dict) and set(o) == set(schema['required']), 'OBJECT_KEYS', str(o))
        for k, spec in schema['properties'].items():
            v = o[k]
            if 'enum' in spec:
                require(v in spec['enum'], 'ENUM', k)
            if spec.get('type') == 'string':
                require(isinstance(v, str) and v.strip() and re.fullmatch(spec.get('pattern', r'.+'), v, re.S), 'STR', k)
            if spec.get('type') == 'number':
                require(type(v) in (int,float) and math.isfinite(v) and spec['minimum']<=v<spec['exclusiveMaximum'], 'NUMBER', k)
            if spec.get('type') == 'array':
                require(isinstance(v, list) and len(v) == 3 and all(type(i) in (int, float) and math.isfinite(i) for i in v), 'VEC', k)
        require(o['id'] not in used and all(type(v) is int and v > 0 for v in o['size_mm']), 'OBJECT_ID', o['id'])
        used.add(o['id'])
        require(o['building'] in w.lm, 'OBJECT_PARENT', o['id'])
        b = w.lm[o['building']]
        require(o['zone'] == b['zone'] and o['sheet'].startswith(o['zone']+'-') and o['id'].startswith(o['zone']+'-')
                and o['sublevel'] == b['sublevel'] and o['arch_style'] == b['arch_style']
                and o['fade_group'].startswith(b['fade_group']+'_') and 0 <= o['yaw_deg'] < 360, 'OBJECT_REF', o['id'])
        for x, y, z in zip(o['world_cm'], o['local_m'], b['world_cm']):
            require(scaled(x, 10) == scaled(z, 10)+scaled(y), 'OBJECT_MM', o['id'])


def probe(w):
    # 仅内存校准量，无真实资产，也不输出任何片区单件。
    k = 'B_TONG'
    b = w.lm[k]
    return dict(id='TG-B-CAL-0001', name='毫米校准量', zone=b['zone'], sheet='TG-B-001',
                sublevel=b['sublevel'], building=k, world_cm=[b['world_cm'][0]+.1, *b['world_cm'][1:]],
                local_m=[.001, 0, 0], size_mm=[1, 1, 1], yaw_deg=0, fade_group=b['fade_group']+'_00_CAL',
                camera_rule='Solid', material_group='CAL', arch_style=b['arch_style'], note='仅验证精度')


def validate_land(w):
    c = w.d['coordinate_system']
    require(c['origin_m'] == w.pt('B_TJ') == [0, 0, 0] and c['uu_per_m'] == 100 and c['axis'] == ['+X 东', '+Y 南', '+Z 上'], 'ORIGIN', c)
    require(w.d['drawing']['grid_m']==100 and w.d['drawing']['plan_scale']==3000/SCALE==2500
            and W/1600==H/1524==3, 'PLAN_SCALE', '图幅与尺标')
    require(set(w.zones) == {'TG-'+k for k in 'ABCDEF'} and len(w.levels) == 7, 'LEVEL', '分区数')
    for k,v in w.zones.items():
        require(v['sheet_prefix']==k+'-' and all(k in v[f] for f in ('script','objects','manual','svg_dir'))
                and set(v['sublevels'])=={s for s,t in w.levels.items() if t['zone']==k}, 'ZONE', k)
    for field in ('sheet_prefix','script','objects','manual','svg_dir'):
        require(len({v[field] for v in w.zones.values()})==6,'ZONE',field)
    main, isolated = [], []
    for k, v in w.levels.items():
        require(k in w.zones[v['zone']]['sublevels'], 'LEVEL', k)
        box = v['bounds_m']
        tiles = v['rects_xy_m']
        ext = [op(t[j] for t in tiles) for j, op in enumerate((min, min, max, max))]
        require(box[0][:2]+box[1][:2] == ext and box[0][2] < box[1][2], 'AABB', k)
        (isolated if v['mode']=='isolated' else main).extend(tiles)
    low, high = c['core_bounds_m']
    core = low[:2]+high[:2]
    area = lambda t: (t[2]-t[0])*(t[3]-t[1])
    for t in main:
        require(area(t)>0 and all(within(p, core) for p in corners(t)), 'TILE', t)
    for a, b in PAIRS(main+isolated, 2):
        require(max(a[0], b[0]) >= min(a[2], b[2]) or max(a[1], b[1]) >= min(a[3], b[3]), 'OVERLAP', (a, b))
    require(sum(map(area, main)) == area(core), 'AREA', '主箱庭空洞')
    require(len(w.lm)>=60 and sum(map(len, w.d['constellations'].values())) == 28, 'COUNT', '地标或宿数')
    for k, v in w.lm.items():
        s = v['sublevel']
        a, b = w.levels[s]['bounds_m']
        require(v['zone']==w.levels[s]['zone'] and all(s in w.owners(p) for p in corners(w.rect(k)))
                and min(v['size_m'])>0 and a[2] <= w.z(k) < w.z(k)+v['size_m'][2] <= b[2], 'LAND_BOUND', k)
        require(v['fade_group']=='FG_TG_'+k and v['arch_style'] in w.d['architecture'] and isinstance(v['people'], list), 'LAND_META', k)
        if v['kind'] in ('building', 'site'):
            lo, hi = w.d['architecture'][v['arch_style']]['clear_m']
            require(lo <= v['clear_m'] <= hi and v['size_m'][2] > v['clear_m'], 'HEIGHT', k)
    require({'E_PEAR','E_PAL','B_TONG','E_DOU','B_LEI','C_CAI'} <= set(w.d['no_star'])
            and not any(v['star_marker'] for v in w.lm.values()), 'NO_STAR', '总控不配星')
    require(w.z('B_TOP')>w.z('B_MID')>w.z('B_LOW')>w.z('B_OUTBR')
            and w.z('A_HOME')>w.z('A_FIVE')>w.z('A_GARDEN')>w.z('A_BR')>w.z('A_GATE'), 'STEPS', '台地高程序')
    w.out['area'] = area(core)
    check_objects(w, [probe(w)])


def check_ports(w):
    used = collections.defaultdict(set)
    adjacent = collections.defaultdict(list)
    def record(k, a, b, name):
        adjacent[k].append((name, 100*(b[2]-a[2])/delta(a,b)))
    offset = 0
    for k, p in w.ports.items():
        require(len(p['ends'])==2 and min(p['width_m'], p['clear_m'])>0 and p['grade_max_pct']>=0, 'PORT', k)
        faces = []
        corners3d=[]
        a,b=map(w.pt,p['direction_refs'])
        length=delta(a,b)
        require(length>0 and k in p['direction_refs'],'SEAM_AXIS',k)
        # +Y 向南，沿参考方向的右手一侧是 (-dy, dx)。先量化半宽，再取对称端点。
        dx=round((a[1]-b[1])*p['width_m']*500/length)
        dy=round((b[0]-a[0])*p['width_m']*500/length)
        for i, side in enumerate(p['ends']):
            s = side['sublevel']
            lv = w.levels[s]
            world = tuple(scaled(o)+j for o, j in zip(lv['origin_m'], side['local_mm']))
            target = p.get('target_m', p['world_m']) if i else p['world_m']
            require(len(world)==3 and all(type(v) is int for v in side['local_mm']) and
                    world==tuple(map(scaled, target)), 'SEAM_MM', f'{k} {s} {world} ≠ {target}')
            require(s in w.owners(target) and lv['bounds_m'][0][2] <= target[2] <= lv['bounds_m'][1][2], 'PORT_BOUND', k)
            faces.append(world)
            x,y,z=world
            if p['kind']=='water':
                z=scaled(w.nodes[k]['bed_m'])
            top=z+scaled(p['clear_m'])
            expected=[(x-dx,y-dy,z),(x+dx,y+dy,z),(x+dx,y+dy,top),(x-dx,y-dy,top)]
            corners3d.append([tuple(scaled(o)+j for o,j in zip(lv['origin_m'],vec))
                              for vec in side['section_local_mm']])
            require(corners3d[-1]==expected,'SEAM_SECTION',f'{k} {s} 净宽、净高或横断面错位')
        shift = p.get('translation_m',[0,0,0])
        require(any(shift) == (p['kind']=='portal'), 'PORTAL', k)
        err = max(abs(a+scaled(t)-b) for a, t, b in zip(faces[0],shift,faces[1]))
        err=max(err,max(abs(x+scaled(t)-y) for l,r in zip(*corners3d) for x,t,y in zip(l,shift,r)))
        require(err==0, 'SEAM_MM', k)
        offset=max(err,offset)
    for k, road in w.roads.items():
        v = w.path(k)
        require(min(road['width_m'],road['clear_m'])>0 and all(delta(a,b)>0 for a,b in segments(v)), 'ROAD', k)
        require(grade(v) <= road['grade_max_pct']+EPS, 'GRADE', (k,grade(v)))
        for (i,j), (a,b) in zip(segments(road['points']),segments(v)):
            owners=w.cover(a,b,k)
            for ref in (i,j):
                if len(w.owners(w.pt(ref)))>1:
                    require(isinstance(ref,str) and ref in w.ports, 'UNTAGGED', (k,ref))
                if isinstance(ref,str) and ref in w.ports:
                    used[ref].update(owners)
                    record(ref,a,b,k)
    for k in w.waters:
        for a, b in w.runs(k):
            owners=w.cover(w.pt(a),w.pt(b),k)
            for ref in (a,b):
                require(len(w.owners(w.pt(ref)))==1 or ref in w.ports,'UNTAGGED',(k,ref))
                if ref in w.ports:
                    used[ref].update(owners)
                    record(ref,w.pt(a),w.pt(b),k)
    for k,p in w.ports.items():
        required = {side['sublevel'] for side in p['ends']}
        if p['kind']=='portal':
            require(w.path('HIGH')[0]==p['target_m'] and w.path('CLOUD')[-1]==w.pt(k),'PORTAL',k)
            used[k].update(w.owners(p['target_m']))
            record(k,*w.path('HIGH')[:2],'HIGH')
        require(adjacent[k] and max(abs(s) for _,s in adjacent[k])<=p['grade_max_pct']+EPS,'SEAM_GRADE',(k,adjacent[k]))
        require(required <= used[k], 'DANGLING', f'{k} {required - used[k]} 未接入实际路线')
    w.out['adjacent'] = adjacent
    w.out['offset'] = offset
    w.out['cuts'] = sum(p['ends'][0]['sublevel']!=p['ends'][1]['sublevel'] for p in w.ports.values())
    # 对全部交叉而不同高的地面路线追索跨越构件，避免桥上桥下被误接成路口。
    specified = {(c['route'], c['over'], *c['xy_m']):c for c in w.d['grade_separations']}
    actual = {}
    for u, v in PAIRS(w.roads, 2):
        for a,b in segments(w.path(u)):
            for c,d in segments(w.path(v)):
                t = intersection(a,b,c,d)
                if not t:
                    # 平行投影没有唯一交点。共享路段是直线，验证重叠区两端即可锁住全段标高。
                    if abs((b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])) < EPS:
                        for q,m,n in ((a,c,d),(b,c,d),(c,a,b),(d,a,b)):
                            foot=nearest(q,m,n)
                            require(delta(q,foot)>EPS or abs(q[2]-foot[2])<EPS,
                                    'COINCIDENT_GRADE',(u,v,q,foot))
                    continue
                x,y,z = interp(a,b,t[0])
                z2 = interp(c,d,t[1])[2]
                if abs(z2-z) < EPS:
                    continue
                key = (u if z>z2 else v, v if z>z2 else u, round(x,6),round(y,6))
                require(key in specified, 'CROSS', key)
                spec = specified[key]
                space = abs(z2-z)-spec['thickness_m']
                require(space>=spec['min_clear_m'], 'CLEAR', key)
                actual[key] = space
    require(actual.keys() == specified.keys(), 'CROSS', '立交记录悬空')
    w.out['clearances'] = actual


def check_portal(w):
    a = w.d['portal']
    z = w.levels['L_TG_DouShuai']
    lo,hi = z['bounds_m']
    require(z['mode']=='isolated' and a['gen_black'] and not a['crossfade_visible'] and
            a['visible_sets']==[['A','B','C','D','E','F'],['EX']], 'ISOLATE','云门双显')
    box=a['camera_bounds_xy_m']
    require(all(within(c,pad(lo[:2]+hi[:2], -a['camera_inset_m'])) for c in corners(box))
            and a['camera_radius_m']<=a['camera_inset_m'], 'CAMERA','越界')
    require(all(within(c,box) for c in corners(w.rect('E_DOU'))+w.path('HIGH')), 'CAMERA','目标越界')
    require(w.path('HIGH')[-1]==w.d['new_sites']['E_DOU']['reception_m'], 'CLOUD_END','山门')
    # 直角等宽套廊。入、出口截面各自取最靠内角的一端，中点仍在内角实墙内。
    # 任意另两点连线的中点只会更深，故连续截面无平面直视线。
    rise, run=a['flight_m']
    steps=0
    gaps=[]
    for road, legs in [('CLOUD',w.path('CLOUD')[-3:]),('HIGH',w.path('HIGH')[:3])]:
        a0,turn,b=legs
        v1 = [x-y for x,y in zip(a0,turn)]
        v2 = [x-y for x,y in zip(b,turn)]
        require(v1[2]==v2[2]==0 and sum(x*y for x,y in zip(v1,v2))==0, 'ELBOW',road)
        lengths=[delta(a0,turn),delta(b,turn)]
        width = w.roads[road]['width_m']
        hide = (min(lengths)-width/2)/2-width/2
        require(lengths==a['elbow_m'] and hide>=a['opaque_wall_m']>0,'ELBOW',road)
        gaps.append(hide)
        for x,y in segments(w.path(road)):
            if y[2]!=x[2]:
                count = delta(x,y)/run
                require(abs(count-round(count))<EPS and abs(y[2]-x[2]-count*rise)<EPS,'STAIR',road)
                steps+=round(count)
    w.out['portal']=(min(gaps), steps, gap(w.rect('E_DOU'), w.rect('E_PAL')),
                     gap(w.rect('E_DOU'), w.rect('E_FERRY')))


def bank_shapes(w, group):
    """水域外包。渠按端点较大净宽扫线，塘另计整圆，湖计整圈岸线。
    瑶池各口至库心的逻辑边不画成水沟，越坎从堰顶起算。"""
    g = w.waters[group]
    parts = []
    for k,n in g['nodes'].items():
        if n.get('kind')=='pond':
            parts.append((w.pt(k), w.pt(k), n['width_m']/2, {k}))
    if 'pool_xy_m' in g:
        poly=g['pool_xy_m']
        lake=next(k for k,n in g['nodes'].items() if n.get('kind')=='lake')
        require(inside_poly(w.pt(lake),poly),'LAKE_BOUND',lake)
        for a,b in segments(poly+poly[:1]):
            parts.append((a,b,0,{lake}))
    for a,b in w.runs(group):
        if 'YAO' in (a,b):
            mouth = b if a=='YAO' else a
            shore=w.waters['W3']['pool_xy_m']
            require(any(delta(p,w.pt(mouth))<EPS for p in shore), 'MOUTH',mouth)
            continue
        channel = [w.nodes[k]['width_m'] for k in (a,b) if w.nodes[k].get('kind') not in ('pond','lake')]
        # 分流或汇回处取支渠口径，干流节点本身的全宽只属于干流。
        if a=='SPLIT' or b in ('JOIN','PLUNGE'):
            if group!='W1':
                channel=[w.nodes[b if a=='SPLIT' else a]['width_m']]
        parts.append((w.pt(a),w.pt(b),max(channel or [2])/2,{a,b}))
    return parts


def water_gaps(w):
    rules=w.d['isolation']
    allowed=rules['allowed_junctions']
    ponds={}
    for a,b,m in rules['pond_pairs_m']:
        margin=delta(w.pt(a),w.pt(b))-(w.nodes[a]['width_m']+w.nodes[b]['width_m'])/2
        require(margin>=m,'POND_GAP',f'{a} 至 {b} 净隔 {margin:.3f} < {m}')
        ponds[a+'/'+b]=margin
    shapes={k:bank_shapes(w,k) for k in w.waters}
    contacts={k:set(itertools.chain.from_iterable(w.runs(k))) for k in w.waters}
    results={}
    for u,v in PAIRS(sorted(shapes),2):
        pair=u+'/'+v
        shared=contacts[u]&contacts[v]
        require(shared==set(allowed.get(pair,[])), 'MIX', (pair,shared))
    for u,v in PAIRS(sorted(shapes),2):
        pair=u+'/'+v
        shared=contacts[u]&contacts[v]
        min_d=1e9
        for a,b,h1,e1 in shapes[u]:
            for c,d,h2,e2 in shapes[v]:
                # 仅放行同一指定汇口的两条入射边。不豁免整组或其他位置。
                if e1 & e2 & shared:
                    continue
                if 'YAO' in shared and (('YAO' in e1 and e2&{'P_IN','NE_IN'}) or
                                        ('YAO' in e2 and e1&{'P_IN','NE_IN'})):
                    continue
                d0 = clearance(a,b,c,d)-h1-h2
                min_d=min(min_d,d0)
                for g,x,y in ((u,c,d),(v,a,b)):
                    pool = w.waters[g].get('pool_xy_m')
                    if pool and any(inside_poly(pt,pool) and not any(delta(pt,h)<EPS for h in pool) for pt in (x,y)):
                        require(False, 'WETLAND', f'{pair} {e1} {e2}')
        limit=rules['minimum_bank_gap_m'].get(pair,rules['default_unconnected_m'])
        require(min_d>=limit, 'BANK', f'{pair} {min_d:.3f} < {limit}')
        results[pair]=min_d
    for g in w.waters:
        for (a,b),(c,d) in PAIRS(w.runs(g),2):
            if {a,b}.isdisjoint({c,d}):
                require(clearance(w.pt(a),w.pt(b),w.pt(c),w.pt(d))>EPS,'SELF_MIX',(g,a,b,c,d))
    for a,b in PAIRS(('NW_IN','P_IN','NE_IN'),2):
        require(delta(w.pt(a),w.pt(b))-(w.nodes[a]['width_m']+w.nodes[b]['width_m'])/2>=rules['separate_inlets_m'],'MOUTH_GAP',(a,b))
    w.out.update(ponds=ponds,banks=results)


def water_crossings(w):
    design=w.d['hydraulic_crossings']
    found={}
    for road in w.roads:
        for a,b in segments(w.path(road)):
            for g in w.waters:
                for u,v in w.runs(g):
                    if 'YAO' in (u,v):
                        continue
                    t=intersection(a,b,w.pt(u),w.pt(v))
                    if not t:
                        continue
                    x,y,z=interp(a,b,t[0])
                    k=road+'/'+(v if t[1]>1-EPS else u)
                    require(k in design,'UNDESIGNED_CROSSING',(k,x,y))
                    thick,reserve,name=design[k]
                    water=w.nodes[u]['flood_m']*(1-t[1])+w.nodes[v]['flood_m']*t[1]
                    free=z-thick-water
                    if road not in ('KING','FERRY'):
                        require(free>=reserve-EPS,'WATER_CLEAR',(name,free,reserve))
                    found[k]=(x,y,z,water,free)
    require(design.keys()==found.keys(),'CROSSING_LOST',design.keys()-found.keys())
    w.out['hydraulic']=found


def water(w):
    ns=w.nodes
    z=w.z
    high=lambda k: ns[k]['flood_m']
    bed=lambda k: ns[k]['bed_m']
    require(set(w.waters)=={f'W{i}' for i in range(1,9)},'WATER_COUNT','缺失水系')
    require(z('SPLIT')>z('INTAKE')>z('ZI_LAKE')>z('OUTLET')>z('JOIN')>z('CT') and
            high('JOIN')<z('OUT_BR') and w.pt('TJ')[0]<w.pt('JOIN')[0]<w.pt('CT')[0],
            'LAKE_SLOPE','紫微西引东出或汇口倒坡')
    weir=w.waters['W3']['weir']
    fall=weir['crest_m']-high('PLUNGE')
    require(fall>=weir['min_drop_to_flood_m'] and max(high(i) for i in ('SOURCE','FERRY','PLUNGE'))<weir['crest_m'],
            'BACKWATER',f'天河汛水距坎顶 {fall} m')
    require(z('YAO')==z('SILL')==weir['crest_m']==bed('SILL') and high('YAO')>high('SILL')>z('SILL')
            and weir['bank_top_m']>high('YAO') and weir['road_m']==w.z('E_BR')
            and weir['soffit_m']-high('SILL')>=weir['min_freeboard_m'] and weir['span_m']>ns['SILL']['width_m']
            and w.pt('FERRY')[0]<w.pt('PLUNGE')[0]<w.pt('SPLIT')[0],'WEIR','只允涨水越坎，回落停泄')
    c=w.waters['W4']['containment']
    require(not c['outlets'] and c['rim_m']-high('TREAT')>=w.d['isolation']['seal_min_m'] and
            bed(c['intake'])-high('DRAIN')>=c['air_gap_min_m'],'SEAL','污塘越堤或净管倒吸')
    sea=w.waters['W1']['sea']
    require(all(bed(k)<sea['rock_crown_m']<sea['surface_m']<sea['high_m']<=z(k)-sea['min_pressure_margin_m']
                and w.pt(k)[0]>sea['cliff_x_m'] and w.pt('WHITE')[1]<w.pt(k)[1]<w.pt('F_ROOT')[1]
                for k in ('JET_N','JET_S')),'TIDE','淹没泉口压头不足或南北颠倒')
    require(bed('SPILL7')==w.waters['W7']['overflow_crest_m'] and z('DOU')>z('SPILL7')>bed('SPILL7')>z('SLUICE'),
            'EAST_WEIR','库东溢流顶与西闸混淆')
    require(w.pt('F_DI')[1]<w.pt('SINK')[1]<w.pt('F_KANG')[1] and
            w.pt('WHITE')[1]<w.pt('F_JI')[1] and z('WHITE')==sea['surface_m'],'EAST','氐亢、箕北岩峡')
    require(w.pt('FERRY')[1]==w.pt('PLUNGE')[1] and all(z(i)<0 for i in w.waters['W1']['nodes']), 'MAIN', '天河线位')
    edges=[]
    for k,n in ns.items():
        require((bed(k)<z(k) or k=='SILL') and high(k)>z(k) and n['width_m']>0,'LEVELS',k)
        require(any(w.levels[l]['bounds_m'][0][2]<=bed(k)<high(k)<=w.levels[l]['bounds_m'][1][2]
                    for l in w.owners(w.pt(k))),'WATER_Z',k)
        if k in w.ports:
            p=w.ports[k]
            require(p['width_m']==n['width_m'] and p['clear_m']>=high(k)-bed(k)+.5,'THROAT',k)
    for g in w.waters:
        for a,b in w.runs(g):
            dh=z(a)-z(b)
            flood=high(a)-high(b)
            require(delta(w.pt(a),w.pt(b))>0 and (dh>0 or (a,b)==('YAO','SILL')) and flood>0,'FLOW',(g,a,b))
            edges.append((a,b))
    require({*ns}==set(itertools.chain.from_iterable(edges)) and len(edges)==len(set(edges)), 'ORPHAN','未接水口或重复边')
    # 端点白名单封闭，防止干流从非计划出口绕入其他谷地。
    ends={b for _,b in edges}-{a for a,_ in edges}
    starts={a for a,_ in edges}-{b for _,b in edges}
    require(ends==set('JET_N JET_S TROUGH VET WASH_TAP TREAT WEAVE OX_USE WHITE PLANT STONE'.split()) and
            starts==set('SOURCE POST_SRC DRAIN GREEN_SRC PEACH_SRC NORTH_SRC WELL'.split()), 'ENDPOINT',(starts,ends))
    water_gaps(w)
    water_crossings(w)
    w.out.update(edges=len(edges),weir=fall)


def bridges(w):
    ship=w.d['navigation']
    west,tj,ct=(w.d['bridges'][k] for k in ('WEST','TJ','CT'))
    n=w.nodes
    z=w.z
    vessel=ship['ship_lwh_m']
    car=w.d['vehicle']
    lane=ship['lane_m']
    require(lane>=vessel[1]+2*ship['bank_margin_m'],'LANE','航路横漂余量')
    for k in w.waters['W1']['reaches']['RIVER']['path']:
        require(n[k]['width_m']>=lane+2*ship['bank_margin_m'] and
                z(k)-n[k]['bed_m']>=ship['draft_m']+ship['bottom_margin_m'],'DRAFT',k)
    # 狭口只有渡船。渡船泊定与货船穿过分时，校核的是两个工况。
    l,b,h=west['boat_m']
    air=west['sky_m']
    width=n['FERRY']['width_m']
    ramp=west['landing_run_m']
    levels=[z('FERRY'),n['FERRY']['flood_m']]
    slopes=[abs(west['bank_m']-a-west['deck_above_water_m'])*100/ramp for a in levels]
    require(west['berth_m'][0]>=l+2 and west['berth_m'][1]>=b+1 and
            air>=max(h,vessel[2])+ship['top_margin_m'] and width>=l+2 and
            west['corridor_m']>=max(l+2,lane) and west['ramp_width_m']>=2.5 and
            max(slopes)<=west['grade_max_pct'] and z('FERRY')-n['FERRY']['bed_m']>=west['draft_m']+.5,
            'FERRY','西渡泊位或跳板')
    bank=w.path('FERRY')
    require(delta(bank[1],bank[2])==width and bank[0][2]==bank[3][2]==west['bank_m'] and
            delta(bank[0],bank[1])==delta(bank[2],bank[3])==ramp and
            bank[1][2]==bank[2][2]==round(levels[0]+west['deck_above_water_m'],3), 'FERRY_ALIGN','西渡靠泊')
    # 两侧护缘、北岸并列石阶和车坡均作实体占位。
    side=(tj['width_m']-car['width_m'])/2-tj['edge_m']
    require(side>=car['margin_m'] and tj['sky_m']>=car['height_m']+car['headroom_m'], 'FLOAT_WIDTH',side)
    rise=n['TJ']['flood_m']-z('TJ')
    slope=100*rise/tj['gangway_m']
    opening=len(tj['removed'])*tj['module_length_m']
    require(tj['pontoons']==9 and tj['removed']==[4,5,6] and
            opening>=lane+2*ship['bank_margin_m'] and n['TJ']['width_m']==tj['pontoons']*tj['module_length_m']
            and w.lm[tj['landmark']]['size_m'][:2]==[tj['width_m'],n['TJ']['width_m']]
            and tj['deck_m']==z('B_TJ')==z('TJ')+tj['freeboard_m']
            and z('TJ')-tj['pontoon_draft_m']-n['TJ']['bed_m']>=ship['bottom_margin_m'],'FLOAT_OPEN','九段或启闭净空')
    require(abs(tj['steps_x_m'])-tj['steps_width_m']/2>=tj['width_m']/2+1
            and slope<=min(tj['service_grade_pct'],car['max_grade_pct'])
            and abs(w.pt('TJ_S')[1])==abs(w.pt('TJ_N')[1])==n['TJ']['width_m']/2+tj['gangway_m'],
            'FLOAT_SLOPE','石阶或接岸坡')
    # 石拱按抛物线内弧，取整条航带最不利边缘。桥面各折线段与拱腹的最薄处另查驻点。
    y0=ct['clear_span_m']/2
    coeff=ct['intrados_rise_m']/y0**2
    soffit=lambda y: ct['intrados_crown_m']-coeff*y*y
    room=soffit(lane/2)-n['CT']['flood_m']
    require(lane/2<y0 and room>=vessel[2]+ship['top_margin_m'], 'ARCH_SHIP',room)
    deck=ct['profile_yz_m']
    gauge=(ct['width_m']-car['width_m'])/2-ct['edge_m']
    min_stone=math.inf
    for (a,h1),(b,h2) in segments(deck):
        require(b>a and abs(h2-h1)*100/(b-a)<=ct['grade_max_pct']<=car['max_grade_pct'],'ARCH_SLOPE',(a,b))
        m=(h2-h1)/(b-a)
        for t in (a,b,-m/(2*coeff),-y0,y0):
            if a<=t<=b and abs(t)<=y0:
                min_stone=min(min_stone,h1+(t-a)*m-soffit(t))
    require(gauge>=car['margin_m'] and ct['sky_m']>=car['height_m']+car['headroom_m']
            and min_stone>=ct['min_stone_m'] and w.lm['B_CT']['size_m'][:2]==[ct['width_m'],deck[-1][0]-deck[0][0]],
            'ARCH_STONE',min_stone)
    require([[y,z0] for _,y,z0 in w.path('COURT')[1:1+len(deck)]][::-1]==deck, 'ARCH_DECK','车道与纵断面不同源')
    w.out['bridge']=dict(ferry=max(slopes),floating=side,open=opening,lift=slope,arch=room,
                         ship=room-vessel[2],stone=min_stone,car=gauge)


# ---------- 米制运动学。旋转外廓和最近点在同一基面求解，纵向另校 ----------
def drive(start, legs, step):
    x,y,a=start
    poses=[(x,y,a)]
    for length,r in legs:
        count=max(1,ceil(length/step))
        s=length/count
        for _ in range(count):
            if r:
                b=a+s/r
                x+=r*(sin(b)-sin(a))
                y+=r*(cos(a)-cos(b))
                a=b
            else:
                x+=s*cos(a)
                y+=s*sin(a)
            poses.append((x,y,a))
    return poses


def hull(pose,dims):
    x,y,a=pose
    rear,front,hw=dims
    ca,sa=cos(a),sin(a)
    return [(x+i*ca-j*sa, y+i*sa+j*ca)
            for i,j in [(-rear,-hw),(front,-hw),(front,hw),(-rear,hw)]]


def arc_loop(pose,r,step):
    length=pi*r/3
    return drive(pose,[(length,r),(5*length,-r),(length,r)],step)


def bound(dims,r,step):
    return step*.5*(1+hypot(max(dims[:2]),dims[2])/r)


def rect_distance(p,dims,ob):
    """车体与轴平行障碍的分离轴检测，再取双方角点至对边最短距离。"""
    x,y,a=p
    rear,front,h=dims
    c,s=cos(a),sin(a)
    l=(front+rear)/2
    x+=(front-rear)*c/2
    y+=(front-rear)*s/2
    x1,y1,x2,y2=ob
    dx,dy=(x1+x2)/2-x,(y1+y2)/2-y
    u,v=(x2-x1)/2,(y2-y1)/2
    ac,ass=abs(c),abs(s)
    if (abs(dx)<=l*ac+h*ass+u and abs(dy)<=l*ass+h*ac+v and
            abs(dx*c+dy*s)<=l+ac*u+ass*v and abs(dy*c-dx*s)<=h+ass*u+ac*v):
        return 0
    a=min(hypot(max(0,x1-i,i-x2),max(0,y1-j,j-y2)) for i,j in hull(p,dims))
    b=min(hypot(max(0,abs((i-x)*c+(j-y)*s)-l),max(0,abs((j-y)*c-(i-x)*s)-h))
          for i,j in corners(ob))
    return min(a,b)


def narrowest(poses,dims,obstacles,r,step):
    best=math.inf
    radius=hypot(max(dims[:2]),dims[2])
    for i,p in enumerate(poses):
        x,y,_=p
        for name,box in obstacles.items():
            pad0=radius+best
            if x<box[0]-pad0 or x>box[2]+pad0 or y<box[1]-pad0 or y>box[3]+pad0:
                continue
            g=rect_distance(p,dims,box)
            if g<best:
                best=g
                hit=(i,name,p)
    return (best-bound(dims,r,step),best,*hit)


def swept_boundary(poses,dims,ring,r,step,arc_error=0):
    """闭边到车体的连续下界。首姿态在内部，且至闭边的距离始终为正，即不越界。"""
    require(inside_poly(poses[0],ring),'INITIAL','首姿态在界外')
    edges=[(a,b,min(a[0],b[0]),min(a[1],b[1]),max(a[0],b[0]),max(a[1],b[1]))
           for a,b in segments(ring+ring[:1])]
    rear,front,half=dims
    radius=hypot(max(rear,front),half)
    body=(-rear,-half,front,half)
    best=math.inf
    for i,(x,y,a) in enumerate(poses):
        c,s=cos(a),sin(a)
        def local(p):
            return (p[0]-x)*c+(p[1]-y)*s, (p[1]-y)*c-(p[0]-x)*s
        for p,q,x1,y1,x2,y2 in edges:
            d=radius+best
            if x<x1-d or x>x2+d or y<y1-d or y>y2+d:
                continue
            u,v=local(p),local(q)
            # 若初筛通过，精确取外廓四边与该段的距离。
            if max(u[0],v[0])<-rear-best or min(u[0],v[0])>front+best or max(u[1],v[1])<-half-best or min(u[1],v[1])>half+best:
                continue
            value=edge_box(u,v,body)
            if value<best:
                best=value
                hit=(i,poses[i],p,q)
    return (best-bound(dims,r,step)-arc_error,best,*hit)


def assignments(path):
    tree=ast.parse((ROOT/path).read_text('utf-8-sig'))
    return {n.targets[0].id:n.value for n in tree.body if isinstance(n,ast.Assign)
            and isinstance(n.targets[0],ast.Name)}


def check_legacy_sources(w):
    h=w.d['legacy']['hall']
    nt=w.d['legacy']['north']
    a=assignments(h['file'])
    rects={name.value:[ast.literal_eval(x) for x in rect.args] for name,rect in (i.elts for i in a['OBSTACLES'].elts)}
    require(rects==h['obstacles_m'] and ast.literal_eval(a['R_TURN'])==w.d['vehicle']['turn_radius_m'] and
            ast.literal_eval(a['DX_SHIFT'])==h['shift_m'], 'HALL_SOURCE','原通行脚本障碍或路线改变')
    b=assignments(nt['file'])
    boxes=lambda expr:[ast.literal_eval(x) for x in expr.args]
    require(boxes(b['passing'])==nt['bay_m'] and boxes(b['yard'])==nt['yard_m']
            and [boxes(v) for v in b['walls'].elts]==nt['walls_m'], 'NORTH_SOURCE','原西段边界改变')
    up=b['up']
    legs=up.args[1].elts
    require(list(ast.literal_eval(up.args[0])[:2])==nt['start_m'] and
            [ast.literal_eval(legs[i].elts[0]) for i in [0,2,4]]==nt['run_m'] and
            [ast.literal_eval(legs[i].elts[1]) for i in [1,3]]==nt['turns_m'] and
            2*ast.literal_eval(b['road'].args[0].elts[0].args[0])==nt['road_m'],'NORTH_SOURCE','弯或车道变动')


def hall(w):
    h=w.d['legacy']['hall']
    ob=h['obstacles_m']
    car=w.d['vehicle']
    r,step=car['turn_radius_m'],car['step_m']
    dims=(car['rear_m'],car['front_m'],car['width_m']/2)
    x,y,z=w.pt(h['pivot'])
    screen=ob['内屏四星']
    door=ob['端门东主门垛与开扇']
    require(w.lm[h['pivot']]['size_m']==[56,20,13.5] and h['net_m']==h['raw_m']-2*h['leaf_m']==5.9
            and ob['通明殿南中门东垛与开扇'][0]*2==h['net_m']
            and door[0]*2==h['opening_m']==7.5 and screen[2]-screen[0]==20
            and w.rect(h['screen'])==tuple(n+t for n,t in zip(screen,[x,y,x,y]))
            and w.rect(h['gate'])[1]-y-screen[3]==h['wall_gap_m']==21.5
            and door[1]==56 and h['hall_clear_m']==6 and h['gate_clear_m']==6.6,'HALL_DIM','端门、开扇、内屏或中门')
    require([x+h['entry_m'][0],y+h['entry_m'][1],z]==w.path('COURT')[-1], 'HALL_CONNECT','绕屏起点')
    theta=math.acos(1-h['shift_m']/(2*r))
    a=r*theta
    tail=h['entry_m'][1]-h['first_m']-4*r*sin(theta)-h['between_m']-h['exit_m'][1]
    path=drive([*h['entry_m'],-pi/2],[(h['first_m'],0),(a,r),(a,-r),(h['between_m'],0),(a,-r),(a,r),(tail,0)],step)
    require(delta(path[-1],h['exit_m'])<EPS and abs(path[-1][2]+pi/2)<EPS,'HALL_EXIT','朝庭落点')
    south=[(u,v,t+pi) for u,v,t in reversed(path)]
    results={}
    for name,loop,vehicle,limit in [('北行',path,dims,.8),('南行',south,dims,.8),('六列',path,(3,3,2.1),.5)]:
        res=narrowest(loop,vehicle,ob,r,step)
        require(res[0]>limit,'HALL_SWEEP', (name,res))
        results[name]=res
    for k,b in [('西坪',[-26,14,-6,32]),('东坪',[16,14,26.5,32])]:
        results[k]=narrowest(south,dims,{k:b},r,step)
        require(results[k][0]>2,'CEREMONY',k)
    w.out.update(hall=results,hall_poses=path)


def north_ring(n):
    # 与西段原脚本的缓冲区、避车坪、南坪取并。两个九十度弯各用 n 弦，弓高另扣。
    def arc(x,y,r,start,sign):
        return [(x+r*cos(start+sign*j*pi/(2*n)),y+r*sin(start+sign*j*pi/(2*n))) for j in range(n+1)]
    return ([(-6,67)]+arc(30,58,9,pi/2,-1)+arc(54,42,15,pi,1)
            +[(54,23),(106,23),(106,27),(144,27),(144,15),(182,15),(182,45),(144,45),
              (144,33),(106,33),(106,34),(54,34)]
            +arc(54,42,9,3*pi/2,-1)+arc(30,58,15,0,1)+[(-6,73)])


def north(w):
    n=w.d['legacy']['north']
    start=n['origin_m']
    u,v,z=start
    r1,r2=n['turns_m']
    d1,d2,d3=n['run_m']
    step=w.d['vehicle']['step_m']
    # 料尾和前角在圆弯的连续径向包络，独立于离散扫掠与锁定尺寸。
    rear,front,half=n['loaded_m']
    reach=math.hypot(r2+half,max(rear,front))
    require(reach<r2+n['road_m']/2,'NORTH_OUTER',f'料端越界 {reach-r2-n["road_m"]/2:.6f} m')
    require(n['road_m']==6 and (r1,r2)==(-12,12) and (d1,d2,d3)==(30,16,96)
            and n['grade_pct']==4 and n['trail_m']==w.roads['PACK']['width_m']==2.4
            and n['return_R_m']==10 and n['bay_m']==[54,23,106,34] and n['yard_m']==[144,15,182,45],
            'NORTH_DIM','两弯、驮道或坪界')
    rise_run=d1+d2+pi*r2
    top=round(z+rise_run*n['grade_pct']/100,3)
    require(w.pt('I20')==[u,v+70,z] and w.pt('I57')==[u+30,v+70,z+1.2]
            and w.pt('I36')==[u+182,v+30,top], 'NORTH_ALIGN','起坡或换驮')
    for k,b in [('F_BAY',n['bay_m']),('F_YARD',n['yard_m']),('F_BI',n['walls_m'][0]),('F_SHI',n['walls_m'][1])]:
        require(w.rect(k)==tuple(z0+t for z0,t in zip(b,[u,v,u,v])) and w.z(k)==top,'NORTH_LAND',k)
    drive_up=drive([*n['start_m'],0],[(d1,0),(r2*pi/2,r1),(d2,0),(r2*pi/2,r2),(d3,0)],step)
    loop=arc_loop(drive_up[-1],n['return_R_m'],step)
    down=[(x,y,a+pi) for x,y,a in reversed(drive_up)]
    angle=math.acos(.85)
    bay=drive([58,30,0],[(r2*angle,r1),(r2*angle,r2),(18,0),(r2*angle,r2),(r2*angle,r1)],step)
    require(delta(drive_up[-1],[150,30])<EPS and delta(loop[-1],down[0])<EPS
            and cos(loop[-1][2]-down[0][2])>1-EPS,
            'NORTH_TURN','南坪未能原路回车')
    loaded,empty=n['loaded_m'],n['empty_m']
    ring=north_ring(64)
    results={}
    for key,path,dims in [('进场',drive_up,loaded),('空返',down,empty),('回转',loop,empty),('避车',bay,loaded)]:
        res=swept_boundary(path,dims,ring,10,step,15*(1-cos(pi/256)))
        require(res[0]>.5,'NORTH_SWEEP',(key,res))
        results[key]=res
    park=(*n['park_m'],0)
    require(rect_distance((*n['dock_m'],0),loaded,n['walls_m'][-1])>1.89 and
            rect_distance(park,loaded,[54,28.9,144,31.1])>1.35,'PASSING','下行净距或卸料位')
    require(all(not inside_poly(p,ring) for b in n['walls_m'] for p in corners(pad(b,-.001))), 'WALL','障碍占道')
    w.out.update(north=results,north_poses=drive_up,north_loop=loop,north_bay=bay,north_ring=ring,
                 haul=rise_run+d3,top=top)


def vehicles(w):
    car=w.d['vehicle']
    dims=car['rear_m'],car['front_m'],car['width_m']/2
    step=car['step_m']
    r=car['turn_radius_m']
    require(dims==(3.5,5.5,1.6) and r==12 and car['height_m']==4.8 and 0<step<=.05,
            'VEHICLE','原工作车或采样改变')
    output={}
    controls=w.d['chariot_controls']
    require(set(controls)=={'KING','COURT','COACH'},'VEHICLE','三条干线')
    for key,ctl in controls.items():
        road=w.roads[key]
        path=w.path(key)
        # 坡道与桥均为直行。解析检验连续双向扫掠矩形，坡折另计车头极限俯仰。
        i=[road['points'].index(k) for k in ctl['required']]
        require(i==sorted(i) and len(set(p[0] for p in path))==1 and
                all((b[1]-a[1])*(path[-1][1]-path[0][1])>0 for a,b in segments(path)), 'ALIGN',key)
        for k in ctl['required']:
            if k in w.ports:
                require(w.ports[k]['width_m']>=car['width_m']+2*car['margin_m'] and
                        w.ports[k]['clear_m']>=car['height_m']+car['headroom_m'], 'CHOKE',k)
        widths=[road['width_m'],ctl['open_side_m']]
        heights=[road['clear_m']]
        for k,wide,high in ctl['gates']:
            require(w.pt(k)[0]==path[0][0] and w.lm[k]['size_m'][0]>=wide and w.lm[k]['size_m'][2]>=high,'GATE',k)
            widths.append(wide)
            heights.append(high)
        if key=='COURT':
            h=w.d['legacy']['hall']
            require([g[1:] for g in ctl['gates']]==[[h['opening_m'],h['gate_clear_m']],[h['net_m'],h['hall_clear_m']]],'GATE','端门通明')
        slope=grade(path)
        pitch=car['pitch_allowance_m']
        require(slope<=car['max_grade_pct'] and max(dims[:2])*slope/100<=pitch,'PITCH',key)
        free=min(heights)-car['height_m']-pitch
        lateral=(min(widths)-car['width_m'])/2
        if key=='KING':
            lateral=min(lateral,w.out['bridge']['floating'])
        if key=='COURT':
            lateral=min(lateral,w.out['bridge']['car'])
        require(free>=car['headroom_m'] and lateral>=car['margin_m'], 'ENVELOPE',key)
        x=path[0][0]
        l,h=sorted((path[0][1],path[-1][1]))
        sweep=(x-dims[2],l-max(dims[:2]),x+dims[2],h+max(dims[:2]))
        for k,item in w.lm.items():
            if item['kind'] in ('building','site','wall','tower','gate') and k not in {g[0] for g in ctl['gates']}:
                require(gap(sweep,w.rect(k))>=car['margin_m'],'MAIN_BLOCK',(key,k))
        output[key]=dict(length=span(path),slope=slope,free=free,lateral=lateral,sweep=sweep)
    path=w.path('COACH')
    y0=path[-1][1]
    x=path[-1][0]
    left,top,right,bottom=w.rect(controls['COACH']['yard'])
    half=w.roads['COACH']['width_m']/2
    ring=[(x-half,y0-12),(x+half,y0-12),(x+half,top),(right,top),(right,bottom),(left,bottom),(left,top),(x-half,top)]
    poses=arc_loop((x,y0,pi/2),r,step)
    require(delta(poses[0],poses[-1])<EPS and sin(poses[-1][2])<-1+EPS and
            path[-1][2]==path[-2][2]==w.z('E_YARD') and top<=y0<bottom,'TURN_ALIGN',poses[-1])
    res=swept_boundary(poses,dims,ring,r,step)
    require(res[0]>=car['margin_m'],'TURN_LIMIT',res)
    for k,l,b in controls['COACH']['staging_m']:
        require(k in ('D_COACH','E_YARD') and w.lm[k]['size_m'][0]>=b>=car['width_m']+2*car['margin_m'] and
                w.lm[k]['size_m'][1]>=l>=sum(dims[:2])+2*car['margin_m'],'HOLD',k)
    w.out.update(vehicles=output,turn=poses,turn_ring=ring,turn_gap=res)


# ---------- 两署选址。按既有街网建图，闭市直接去掉市内街 ----------
def distances(lines, source):
    """只把线段中已同高的交叉点当成转接点。"""
    lines=[(tuple(a),tuple(b)) for a,b in lines if a!=b]
    cuts=[{a,b} for a,b in lines]
    for i,j in PAIRS(range(len(lines)),2):
        a,b=lines[i]
        c,d=lines[j]
        hit=intersection(a,b,c,d)
        if hit:
            t=interp(a,b,hit[0])
            if len(t)==2 or abs(t[2]-interp(c,d,hit[1])[2])<EPS:
                p=tuple(round(x,6) for x in t)
                cuts[i].add(p)
                cuts[j].add(p)
        else:
            for p,u,v in ((a,c,d),(b,c,d),(c,a,b),(d,a,b)):
                if dist(p,nearest(p,u,v))<EPS:
                    cuts[i].add(p)
                    cuts[j].add(p)
    graph=collections.defaultdict(dict)
    for (p,_),marks in zip(lines,cuts):
        for a,b in segments(sorted(marks,key=lambda a:dist(p,a))):
            graph[a][b]=graph[b][a]=dist(a,b)
    costs={tuple(source):0}
    queue=[(0,tuple(source))]
    while queue:
        d,p=heapq.heappop(queue)
        if d>costs[p]:
            continue
        for q,length in graph[p].items():
            if d+length<costs.get(q,math.inf):
                costs[q]=d+length
                heapq.heappush(queue,(d+length,q))
    return costs


def city(w):
    c=w.d['city']
    h=c['aisle_min_m']/2
    wards=c['wards']
    wall_names=c['tower_order']
    require(len(wards)==22 and len(c['markets'])==2 and
            set(wards)==set(wall_names['西']+wall_names['东']), 'WARDS','缺坊、改名或增坊')
    for s,side in [('W','西'),('E','东')]:
        keys=['C_'+s+str(i) for i in range(1,12)]
        require(all(w.lm[k]['name']==side+'垣'+name+'楼' for k,name in zip(keys,wall_names[side])) and
                all(w.pt(k)[1]>w.pt(q)[1] for k,q in segments(keys)), 'WALL_NAMES',side)
    counts=collections.Counter(len(g['gates']) for g in wards.values())
    require(counts=={4:10,2:8,3:4} and w.pt('C_SG')[0]==w.pt('C_BUREAU')[0]<w.pt('C_NG')[0]
            and all(within(p,wards['梁']['rect_m']) for p in corners(w.rect('C_LIANG'))), 'CITY_AXIS', counts)
    blocks=[g['rect_m'] for g in wards.values()]+[w.rect(k) for k in c['markets']]+[w.rect('C_CAI')]
    require(all(gap(a,b)>=h*2 for a,b in PAIRS(blocks,2)), 'GRID_SPACE', '坊、市、署之间道路不足')
    aisles=c['public_aisles']
    roads=[]
    for u,v in aisles:
        require(all(edge_box(u,v,b)>=h-EPS for b in blocks),'CLOSED',(u,v))
        roads.append((u,v))
    gatepoints={}
    for name,ward in wards.items():
        x,y,r,b=ward['rect_m']
        portals=ward['gates']
        require(set(portals) in [set(t) for t in ('WE','NSWE','NSE','NSW')],'WARD_DOOR',name)
        for d,p in portals.items():
            require((x<=p[0]<=r and y<=p[1]<=b) and
                    {'N':p[1]==y,'E':p[0]==r,'S':p[1]==b,'W':p[0]==x}[d], 'WARD_SIDE',name)
            dest=min((nearest(p,a,e) for a,e in aisles),key=lambda n:delta(p,n))
            require(0<delta(p,dest)<=20 and all(edge_box(p,dest,t)>0 for t in blocks if t!=ward['rect_m']), 'LANE',name)
            roads.append((p,dest))
        gatepoints[name]=list(portals.values())
    for k in ['MONEY','CITY_GATE','CITY_AXIS']:
        roads.extend((a[:2],b[:2]) for a,b in segments(w.path(k)))
    entry=w.pt('CAI_IN')[:2]
    closed=distances(roads,entry)
    require(all(tuple(w.pt(k)[:2]) in closed for k in ['I12','C_NG','C_SG','I46'])
            and all(any(tuple(p) in closed for p in gates) for gates in gatepoints.values()), 'LOCKED','闭市断路')
    visits={}
    city_lines=[]
    for k,m in c['markets'].items():
        x,y,r,b=w.rect(k)
        xs,ys=m['axes_x_m'],m['axes_y_m']
        require(len(set(xs))==len(set(ys))==2 and x<xs[0]<xs[1]<r and y<ys[0]<ys[1]<b and m['street_width_m']>=6,'MARKET_GRID',k)
        streets=[([i,y],[i,b]) for i in xs]+[([x,j],[r,j]) for j in ys]
        # 四边各二门，每口越过墙外短段接坊街。
        for a,e in streets:
            for p in (a,e):
                dest=min((nearest(p,f,g) for f,g in aisles),key=lambda n:delta(p,n))
                require(0<delta(p,dest)<=16 and tuple(p) not in closed,'MARKET_GATE',(k,p))
                roads.append((p,dest))
            roads.append((a,e))
        city_lines.extend(streets)
        for id0 in m['shop_access']:
            rect=w.rect(id0)
            require(all(within(p,w.rect(k)) for p in corners(rect)) and
                    all(edge_box(a,e,rect)>=m['street_width_m']/2 for a,e in streets),'MARKET_UNIT',id0)
            mid=w.pt(id0)[:2]
            dest=min((nearest(mid,a,e) for a,e in streets),key=lambda n:delta(mid,n))
            end=[min(max(dest[j],rect[j]),rect[j+2]) for j in (0,1)]
            visits[id0]=tuple(end)
            roads.append((dest,end))
    opened=distances(roads,entry)
    require(all(p in opened for p in visits.values()), 'OPEN','开市目标不可达')
    visits={k:opened[p] for k,p in visits.items()}
    visits['北埠']=closed[tuple(w.pt('I12')[:2])]
    visits['最远坊门']=max(min(closed.get(tuple(p),math.inf) for p in gates) for gates in gatepoints.values())
    w.out.update(trade=visits,market_lines=city_lines)


def sites(w):
    sites=w.d['new_sites']
    require(set(sites)=={'B_LEI','C_CAI','E_DOU'},'SITES','新增项目')
    for s,v in sites.items():
        rect=w.rect(s)
        for k in w.lm:
            if k!=s:
                require(gap(rect,w.rect(k))>=v['keepout_m'], 'OCCUPIED',f'{s} 侵入 {k}')
        for name,ward in w.d['city']['wards'].items():
            require(gap(rect,ward['rect_m'])>=v['keepout_m'],'WARD_BLOCK',f'{s} 侵入 {name}')
        x,y,z=v['reception_m']
        require(within((x,y),rect) and (x in rect[::2] or y in rect[1::2]) and w.z(s)==z, 'FRONTAGE',s)
    lei=w.rect('B_LEI')
    cai=w.rect('C_CAI')
    require(w.pt('B_EYIN')[0]<lei[0] and w.pt('B_EYIN')[1]==w.pt('LEI_IN')[1]
            and w.pt('I17')[1]<lei[1] and w.rect('F_HAND')[0]>lei[2], 'THUNDER_SITE',lei)
    require(cai[0]>w.pt('I46')[0] and cai[1]>w.pt('CAI_ST')[1] and cai[3]<w.pt('C_SG')[1]
            and w.pt('C_E1')[0]<cai[0]<cai[2]<w.pt('C_E2')[0], 'MONEY_SITE',cai)
    clear={}
    for id0,roads in [('B_LEI',['TIERS','HORSE','CAMP','PATROL']),('C_CAI',['INNER','CITY_AXIS','CITY_GATE'])]:
        for road in roads:
            d=min(edge_box(a,b,w.rect(id0)) for a,b in segments(w.path(road)))-w.roads[road]['width_m']/2
            require(d>=sites[id0]['keepout_m'], 'ROAD_RESERVE',road)
            clear[road]=d
    lines=[(a,b) for k in ('THUNDER','PATROL','CAMP','HORSE','BARK','LAW','YE','MING')
           for a,b in segments(w.path(k))]
    costs=distances(lines,w.pt('LEI_IN'))
    targets={'东太阴门':w.pt('B_EYIN'),'太微北门':w.pt('B_NG'),'校场':w.pt('B_DRILL'),
             '右执法楼':w.path('LAW')[-1],'明堂':w.path('MING')[0],'灵台':w.path('PATROL')[-1]}
    require(all(tuple(p) in costs for p in targets.values()), 'DUTY','雷府巡道断开')
    # 太阳门两处是封墙，不能拿图名充接口。外巡道不准切入垣内。
    for a,b in lines:
        require(all(edge_box(a,b,w.rect(k))>2 for k in ['B_EYANG','B_WYANG']) and
                (edge_box(a,b,w.rect('F_HAND'))>0 or any(tuple(p)==tuple(w.pt('I44')) for p in (a,b))),
                'FALSE_GATE',(a,b))
    w.out.update(duty={k:costs[tuple(p)] for k,p in targets.items()},reserved=clear)
    city(w)


def connectivity(w):
    # 门、桥、石阶三种路权分别验证。伯仲位置用完整路径端点，不以地标中心距离代替。
    paths={
        '轮牧':('HORSE TIERS POST STABLE','I44','D_NG'),
        '上朝':('SOUTH CROSS ARCH_S COURT','I30','I48'),
        '西渡采购':('CLOUD WEST FERRY NORTH_C CITY_AXIS','I23','I12'),
        '闭园':('POST GUEST DAM WEST FERRY','I38','I09'),
        '天厨援宴':('KITCHEN TIERS GUEST CHEF','A_OUT','COOK_IN'),
        '上台过桥':('POST TIERS','I38','I42'),
        '绕河源':('SHOULDER RIDGE_W RIDGE_S','I40','I33'),
        '建木接枝':('ARCH_S TREE','I16','I35')}
    extra={'A_OUT':w.path('KITCHEN')[0], 'COOK_IN':w.path('CHEF')[-1]}
    lookup=lambda k:extra[k] if k in extra else w.pt(k)
    result={}
    for title,(names,start,end) in paths.items():
        lines=[edge for k in names.split() for edge in segments(w.path(k))]
        costs=distances(lines,lookup(start))
        require(tuple(lookup(end)) in costs,'PATH',title)
        result[title]=costs[tuple(lookup(end))]
    require(w.path('SOUTH')[-1]==w.pt('I32') and w.roads['CROSS']['points']==['I32','I33','I34']
            and w.pt('I30')[0]>w.pt('I31')[0] and w.pt('I30')[1]>w.pt('I31')[1]>w.pt('I32')[1]>w.pt('I33')[1]>w.pt('I34')[1],
            'TUNNEL','关内路序')
    require(w.path('PACK')[-1]==w.pt('I26') and w.path('A_STOP')[-1][1]<w.rect('A_HOME')[1]
            and min(p[1] for p in w.path('RIDGE_E'))>w.pt('GORGE')[1],'DEAD_END','鞍部、坝脚或岩峡')
    w.out['network']=result


def validate(w):
    validate_land(w)
    check_ports(w)
    check_portal(w)
    water(w)
    bridges(w)
    vehicles(w)
    check_legacy_sources(w)
    hall(w)
    north(w)
    sites(w)
    connectivity(w)
    parcel_check(w)


def negatives(w):
    """改动独立深拷贝，再走生产函数。须命中预定原因，其他异常与误放行都使本次失败。"""
    passed=[]
    def case(label, code, fn, path, value):
        data=copy.deepcopy(w.d)
        ptr=data
        keys=[int(k) if k.isdigit() else k for k in path.split('/')]
        for key in keys[:-1]:
            ptr=ptr[key]
        ptr[keys[-1]]=value
        try:
            fn(World(data))
        except Invalid as exc:
            if exc.code != code:
                raise
            passed.append((label,code))
            return
        raise Invalid('MUTANT_PASS',label)

    case('接缝移 1 mm','SEAM_MM',check_ports,'cross_zone_interfaces/I01/ends/1/local_mm/0',
         w.ports['I01']['ends'][1]['local_mm'][0]+1)
    case('断面顶角错 1 mm','SEAM_SECTION',check_ports,'cross_zone_interfaces/I17/ends/0/section_local_mm/2/2',
         w.ports['I17']['ends'][0]['section_local_mm'][2][2]+1)
    case('宫门内两路同线异高','COINCIDENT_GRADE',check_ports,'routes/IMPERIAL/points/1',[0,-399,4.264])
    case('云门错移 1 m','SEAM_MM',check_ports,'cross_zone_interfaces/I23/translation_m/2',99)
    case('瑶池坎低过汛水','BACKWATER',water,'water_systems/W3/weir/crest_m',-1)
    case('内湖向引口倒坡','LAKE_SLOPE',water,'water_systems/W2/nodes/ZI_LAKE/world_m/2',-.7)
    case('净塘逼近饮马塘','POND_GAP',water,'water_systems/W4/nodes/TREAT/world_m',[-899,-644,14])
    case('污水溢边','SEAL',water,'water_systems/W4/containment/rim_m',14.6)
    green=w.waters['W5']['reaches']['GREEN']['path']
    case('翠水跨接中潭','MIX',water,'water_systems/W5/reaches/GREEN/path',green[:2]+['MIDDLE']+green[2:])
    case('海潮压过泉头','TIDE',water,'water_systems/W1/sea/high_m',-65)
    case('朝天桥拱腹撞船','ARCH_SHIP',bridges,'bridges/CT/intrados_crown_m',.4)
    case('浮桥护缘擦车','FLOAT_WIDTH',bridges,'bridges/TJ/width_m',3.8)
    case('天津只拆中一段','FLOAT_OPEN',bridges,'bridges/TJ/removed',[5])
    case('西渡跳板过陡','FERRY',bridges,'bridges/WEST/landing_run_m',1)
    case('监南收窄','ENVELOPE',lambda m:(bridges(m),vehicles(m)),'routes/COACH/width_m',3.8)
    case('开扇净口被挤','HALL_DIM',hall,'legacy/hall/net_m',3.6)
    case('北门开扇侵入车身','HALL_SWEEP',hall,'legacy/hall/obstacles_m/通明殿北中门东垛与开扇/0',1.5)
    case('书库缩路至 4 m','NORTH_OUTER',north,'legacy/north/road_m',4)
    case('云门两景同显','ISOLATE',check_portal,'portal/crossfade_visible',True)
    for new,old in [('B_LEI','B_EOFF'),('C_CAI','C_BUREAU'),('E_DOU','D_WEN')]:
        case(w.lm[new]['name']+'压'+w.lm[old]['name'],'OCCUPIED',sites,
             'landmarks/'+new+'/world_cm',w.lm[old]['world_cm'])
    case('误标新星点','NO_STAR',validate_land,'landmarks/E_DOU/star_marker',True)
    case('封堵南北大街','CLOSED',city,'city/public_aisles/3/1',[-316,620])
    bad=probe(w)
    bad['local_m'][0]=.002
    try:
        check_objects(w,[bad])
    except Invalid as exc:
        if exc.code!='OBJECT_MM':
            raise
        passed.append(('物件局部错 1 mm',exc.code))
    else:
        raise Invalid('MUTANT_PASS','毫米校准')
    w.out['negatives']=passed


# ---------- 总图。仅用有边界的几何图元，浏览器可逐一量取 ----------
INK='#132f40'
TEXT='#254454'
MUTED='#506977'
PAPER='#fffdf7'
TEAL='#04796e'
RED='#ab3d28'
GOLD='#996126'
WATER='#106b91'
ZONE={'A':('#dbe8e3','#216e60'),'B':('#ede3ce','#976122'),'C':('#f2dcd6','#a34a38'),
      'D':('#dfe6ee','#425f84'),'E':('#d9ebee','#146e83'),'F':('#e8ebdd','#667344')}
W,H=4800,4572
SCALE=1.2
X0,Y0=1736,1792


def project(p):
    return X0+p[0]*SCALE,Y0+p[1]*SCALE


def polybox(b,fn):
    a,c=fn(b[:2]),fn(b[2:])
    return (*a,*c)


def linebox(x,y,c,d):
    return min(x,c),min(y,d),max(x,c),max(y,d)


class Plate:
    """所有米制视图在绘制前转为图纸单位。每个面板都声明文字可用框。"""
    def __init__(self,w,digest):
        self.w=w
        self.digest=digest
        self.out=[f'<svg xmlns="http://www.w3.org/2000/svg" width="1600mm" height="{H//3}mm" viewBox="0 0 {W} {H}" role="img" aria-labelledby="title desc">',
                  '<title id="title">天宫 UE5 总控与坐标分区图 · TG-00</title>',
                  '<desc id="desc">主箱庭米制平面、独立离恨天、两向纵剖、八组水系、三渡和车驾扫掠。北上东右，世界坐标单位米。</desc>',
                  '<style>text{font-family:"Microsoft YaHei","Noto Sans SC",sans-serif} .mono{font-family:Consolas,monospace} .label{paint-order:stroke;stroke:#fffcf4;stroke-width:4px;stroke-linejoin:round}</style>']
        self.section=None
        self.labels=0
        self.rect((0,0,W,H),'#e8edf0')

    def group(self,key,box):
        if self.section:
            self.out.append('</g>')
        self.section=key
        self.out.append(f'<g id="{key}" data-panel="{" ".join(map(num,box))}">')

    def shape(self,tag,attrs,fill='none',stroke='none',weight=1,role='',note='',extra=''):
        check=f' data-check="{role}"' if role else ''
        paint=f'fill="{fill}" stroke="{stroke}" stroke-width="{num(weight)}"'
        body=f'<{tag} {attrs} {paint}{check}{extra}'
        if note:
            self.out.append(f'{body}><title>{html.escape(note)}</title></{tag}>')
        else:
            self.out.append(body+'/>')

    def rect(self,b,fill='none',stroke='none',weight=1,role='',note='',extra=''):
        x,y,r,t=b
        require(r>=x and t>=y,'SVG_RECT',b)
        self.shape('rect',f'x="{num(x)}" y="{num(y)}" width="{num(r-x)}" height="{num(t-y)}"',fill,stroke,weight,
                   role or ('frame' if stroke!='none' else ''),note,extra)

    def poly(self,points,stroke=INK,weight=1,fill='none',close=False,role='',dash='',note='',extra=''):
        tag='polygon' if close else 'polyline'
        pts=' '.join(f'{num(p[0])},{num(p[1])}' for p in points)
        if dash:
            extra+=f' stroke-dasharray="{dash}"'
        self.shape(tag,f'points="{pts}"',fill,stroke,weight,role,note,extra+' stroke-linejoin="round" stroke-linecap="round"')

    def line(self,a,b,stroke=INK,weight=1,role='frame',dash=''):
        self.poly([a,b],stroke,weight,role=role,dash=dash)

    def txt(self,x,y,s,size=22,color=TEXT,bold=False,align='start',style=''):
        cl=f' class="{style}"' if style else ''
        self.out.append(f'<text x="{num(x)}" y="{num(y)}" font-size="{num(size)}" fill="{color}" '
                        f'text-anchor="{align}" font-weight="{700 if bold else 400}"{cl}>{html.escape(str(s))}</text>')

    def panel(self,key,b,title,code):
        self.group(key,b)
        self.rect(b,PAPER,'#9caeb2',1.6)
        x,y,r,_=b
        self.rect((x+22,y+23,x+29,y+51),TEAL)
        self.txt(x+46,y+49,title,29,INK,True)
        self.txt(r-28,y+47,code,20,MUTED,True,'end','mono')
        self.line((x+22,y+72),(r-22,y+72),'#b4c4c6',1.4)

    def end(self):
        return '\n'.join(self.out+['</g>','</svg>',''])


def header(s):
    w=s.w
    s.group('heading',(0,0,W,212))
    s.rect((0,0,W,210),INK)
    s.rect((60,42,72,164),'#d4ad65')
    s.txt(106,104,'天宫世界',64,'#fffbeb',True)
    s.txt(414,99,'UE5 总控与坐标分区图',47,'#fffbeb',True)
    s.txt(110,159,'钟山天庭    /    阶段 1     ·     六区共用放样底图     ·     地标取基面中心     ·     总图不标星点',25,'#c0d5d9')
    for x,title,info in [(1800,'放样基准','天津第五段常水桥面   O (0, 0, 0)'),(2600,'世界轴向','东 +X    南 +Y    上 +Z    1 m = 100 uu'),
                         (3470,'图幅与量取','整幅 1600 × 1524 mm    主图 1∶2500')]:
        s.line((x-38,55),(x-38,157),'#50727a',1.6)
        s.txt(x,81,title,23,'#a9cbcc',True)
        s.txt(x,136,info,28,'#fcf8ec',True)
    s.rect((4370,41,4738,168),'#204956','#86aeb2',2)
    s.txt(4554,99,'TG-00',45,'#f6d695',True,'middle','mono')
    s.txt(4554,143,'S1   /   '+s.digest[:12],21,'#dbe8e6',False,'middle','mono')


class Index:
    """只用于避让标注，不能代替浏览器的实际字形复核。"""
    def __init__(self):
        self.bins=collections.defaultdict(list)

    def cells(self,b):
        return itertools.product(range(int(b[0]//48),int(b[2]//48)+1),range(int(b[1]//48),int(b[3]//48)+1))

    def add(self,b):
        for cell in self.cells(b):
            self.bins[cell].append(b)

    def hit(self,b):
        for cell in self.cells(b):
            for a in self.bins.get(cell,()):
                if b[0]<=a[2] and a[0]<=b[2] and b[1]<=a[3] and a[1]<=b[3]:
                    return True
        return False

    def line(self,a,b,d=4):
        n=max(1,ceil(delta(a,b)/8))
        for j in range(n):
            self.add(pad(linebox(*interp(a,b,j/n),*interp(a,b,(j+1)/n)),d))


def arrow(s,a,b,col,size):
    dx,dy=b[0]-a[0],b[1]-a[1]
    length=hypot(dx,dy)
    if length<.001:
        return
    x,y=dx/length*size,dy/length*size
    s.poly([b,(b[0]-x+.42*y,b[1]-y-.42*x),(b[0]-x-.42*y,b[1]-y+.42*x)],
           col,1,col,True)


def boundaries(w):
    """将共边切成最短段，去掉同区矩形拼缝。"""
    tiles=[(w.levels[k]['zone'][-1],b) for k,b in w.tiles if w.levels[k]['mode']=='stream']
    xs=sorted(set(x for _,t in tiles for x in t[::2]))
    ys=sorted(set(y for _,t in tiles for y in t[1::2]))
    walls=collections.defaultdict(set)
    for x0,x1 in segments(xs):
        for y0,y1 in segments(ys):
            names=[k for k,b in tiles if within(((x0+x1)/2,(y0+y1)/2),b)]
            require(len(names)==1,'BOUNDARY',(x0,y0))
            c=corners((x0,y0,x1,y1))
            for a,b in segments(c+c[:1]):
                walls[tuple(sorted((a,b)))].add(names[0])
    return [k for k,v in walls.items() if len(v)>1]


def label_map(s,idx,labels):
    """围绕地标向外试放。注记离开轮廓后，拉引线，避让已经放好的文字。"""
    w=s.w
    prior=Index()
    viewport=(157,381,3312,3169)
    for pt,msg,size,col,style in labels:
        if style!='zone':
            a=project(w.pt(pt))
            idx.add(pad((*a,*a),3))
    for pt,msg,size,col,style in labels:
        a=project(w.pt(pt))
        tw=sum(1.02 if ord(ch)>255 else .66 if ch!=' ' else .35 for ch in msg)*size+13
        th=size*1.52+8
        best=None
        for rad in range(0,560,7):
            for t in range(16):
                angle=(t-4)*pi/8
                x=a[0]+rad*cos(angle)
                y=a[1]+rad*sin(angle)
                box=(x-tw/2,y-th/2,x+tw/2,y+th/2)
                if not (within(box[:2],viewport) and within(box[2:],viewport)) or idx.hit(box):
                    continue
                if msg.startswith('TG-') and not all(any(w.levels[o]['zone']==msg[:4] for o in w.owners(((u-X0)/SCALE,(v-Y0)/SCALE))) for u,v in corners(box)):
                    continue
                end=(max(box[0],min(box[2],a[0])),max(box[1],min(box[3],a[1])))
                if any(prior.hit(pad((*p,*p),1)) for p in (interp(a,end,i/25) for i in range(2,26))):
                    continue
                best=(box,x,y,end)
                break
            if best:
                break
        require(best is not None,'LABEL',msg)
        box,x,y,end=best
        if delta(a,end)>6 and style!='zone':
            s.line(a,end,col,1.45,'leader')
            idx.line(a,end,2)
        if style in ('zone','new'):
            s.rect(box,col if style=='zone' else '#fff6e4',col,1.5)
        s.txt(x,y+size*.34,msg,size,'#ffffff' if style=='zone' else col,style!='small','middle',
              'label' if style not in ('zone','new') else '')
        idx.add(pad(box,3))
        prior.add(box)
        s.labels+=1


def plan(s):
    w=s.w
    s.panel('main',(60,242,3378,3266),'01    主箱庭放样平面    /    世界米制网格','TG-00    1 : 2500    |    GRID 100 m')
    idx=Index()
    low,high=w.d['coordinate_system']['core_bounds_m']
    b=polybox(low[:2]+high[:2],project)
    # Y=-1210 映射到 340。坐标沿图内上沿标注，避让近边构件。
    for k,t in w.tiles:
        if w.levels[k]['mode']=='stream':
            s.rect(polybox(t,project),ZONE[w.levels[k]['zone'][-1]][0])
    for x in range(-1300,1301,w.d['drawing']['grid_m']):
        u=project([x,0])[0]
        s.line((u,b[1]),(u,b[3]),'#889e98' if x%200==0 else '#b3c1b7',.9 if x%200==0 else .6,'','4 7')
        if x%200==0:
            s.txt(u,b[1]+28,f'{x:+d}' if x else '0',19,INK,True,'middle','mono')
            idx.add((u-40,b[1]+2,u+40,b[1]+38))
    for y in range(-1200,1101,w.d['drawing']['grid_m']):
        v=project([0,y])[1]
        s.line((b[0],v),(b[2],v),'#889e98' if y%200==0 else '#b3c1b7',.9 if y%200==0 else .6,'','4 7')
        if y%200==0:
            s.txt(139,v+6,f'{y:+d}' if y else '0',18,INK,True,'end','mono')
    for a,c in boundaries(w):
        p,q=project(a),project(c)
        s.line(p,q,'#4d6864',2.1,'zone','12 7 2 7')
        idx.line(p,q,4)
    s.rect(b,'none',INK,2.5)
    # 海崖与浅海。远景不扩大可走范围。
    coast=[project(p) for p in [[1220,-1168],[1220,94],[1298,206],[1298,1100]]]
    s.poly(coast,'#59777e',2.3,role='coast',dash='9 6')
    for a,c in segments(coast):
        idx.line(a,c,3)
    # 坊墙、并列垣楼和里巷。
    for name,ward in w.d['city']['wards'].items():
        box=polybox(ward['rect_m'],project)
        s.rect(box,'#fff4dc','#906554',1.6,'building',name+'坊')
        for a,c in segments(corners(box)+corners(box)[:1]):
            idx.line(a,c,3)
        for side,xy in ward['gates'].items():
            x,y=project(xy)
            v=5 if side in 'NS' else 0
            s.line((x-v,y-(5-v)),(x+v,y+(5-v)),ZONE['C'][0],4,'')
        if name!='梁':
            ax=(box[0]+box[2])/2
            ay=(box[1]+box[3])/2
            s.txt(ax,ay+5,name,16,'#825746',True,'middle')
            idx.add((ax-25,ay-16,ax+25,ay+16))
    for a,c in w.out['market_lines']:
        s.line(project(a),project(c),PAPER,7,'')
    initial=len(s.out)
    for k,lm in w.lm.items():
        if k=='E_DOU':
            continue
        box=polybox(w.rect(k),project)
        pre=k[0]
        col=ZONE[pre][1]
        kind=lm['kind']
        if kind in ('bridge','ferry'):
            continue
        if kind in ('terrain','precinct','court'):
            s.rect(box,'none',col,1.7,'building',lm['name'],' stroke-dasharray="7 4"')
            for a,c in segments(corners(box)+corners(box)[:1]):
                idx.line(a,c,3)
        else:
            fill='#ffd196' if kind=='site' else col if kind in ('wall','tower','gate') else '#fffaf0'
            border=RED if kind=='site' else col
            s.rect(box,fill,border,3.8 if kind=='site' else 1.75,'building',lm['name']+'  '+k)
            idx.add(pad(box,4))
            if kind=='site':
                s.rect(pad(box,-7),'none',border,1.7,'building')
    footprints=s.out[initial:]
    del s.out[initial:]
    # 线位和水面同源，河段沿程变宽。地下水路单画虚线。
    for group,g in w.waters.items():
        col={'W4':'#86503e','W5':'#08736f','W6':'#3568a0'}.get(group,WATER)
        if 'pool_xy_m' in g:
            poly=list(map(project,g['pool_xy_m']))
            s.poly(poly,col,2,'#a2d7df',True,'bank')
            for a,c in segments(poly+poly[:1]):
                idx.line(a,c,4)
        for k,n in g['nodes'].items():
            if n.get('kind')=='pond':
                u,v=project(w.pt(k))
                radius=n['width_m']*SCALE/2
                poly=[(u+radius*cos(j*pi/18),v+radius*sin(j*pi/18)) for j in range(36)]
                s.poly(poly,col,1.6,'#cab59f' if group=='W4' else '#99d1db',True,'bank')
                for a,c in segments(poly+poly[:1]):
                    idx.line(a,c,3)
        for k,q in g['reaches'].items():
            for a,c in segments(q['path']):
                if 'YAO' in (a,c):
                    continue
                p,e=project(w.pt(a)),project(w.pt(c))
                width=min(w.nodes[z]['width_m'] for z in (a,c))*SCALE
                underground=q['mode'] in ('pressure','subsurface')
                if k=='RIVER':
                    # 弯折口以同半径回填，不让两段斜接处留下三角空隙。
                    if a!='SOURCE':
                        rr=w.nodes[a]['width_m']*SCALE/2
                        s.poly([(p[0]+rr*cos(j*pi/24),p[1]+rr*sin(j*pi/24)) for j in range(48)],
                               'none',0,'#80bdcf',True)
                    angle=math.atan2(e[1]-p[1],e[0]-p[0])
                    f=lambda a: (sin(angle)*w.nodes[a]['width_m']*SCALE/2,-cos(angle)*w.nodes[a]['width_m']*SCALE/2)
                    v,j=f(a),f(c)
                    path=[(pt[0]+sign*dx,pt[1]+sign*dy) for pt,(dx,dy),sign in ((p,v,1),(e,j,1),(e,j,-1),(p,v,-1))]
                    s.poly(path,'none',0,'#80bdcf',True)
                    for aa,bb in ((path[0],path[1]),(path[2],path[3])):
                        s.line(aa,bb,col,1.7,'bank')
                        idx.line(aa,bb,3)
                else:
                    if group=='W2' and ('ZI_LAKE' in (a,c)):
                        if c=='ZI_LAKE':
                            e=project([-162,-510])
                        else:
                            p=project([158,-510])
                    if group=='W6' and ('MIDDLE' in (a,c)):
                        width=3.6
                    width=max(3,min(13,width))
                    s.line(p,e,col,width,'','8 8' if underground else '')
                idx.line(p,e,5 if k=='RIVER' else width/2+2)
                if delta(p,e)>26:
                    dst=interp(p,e,.62)
                    arrow(s,p,dst,col if k=='RIVER' else '#f1fffa' if width>=9 else '#155371' if group!='W4' else RED,18 if k=='RIVER' else 12)
    s.out.extend(footprints)
    # 城墙只概括折线，避免把讨论位置画成门。门楼用原放样框。
    walls=[['A_W7','A_W6','A_W5','A_GAL','A_W4','A_W3','A_W2','A_W1',[-150,-875],[100,-875],'A_E1',
            'A_E2','A_E3','A_E4','A_E5','A_E6','A_E7','A_E8','A_GATE','A_W7'],
           ['B_NG',[475,-620],[448,-596],'B_WYIN','B_WHUA','B_WYANG',[448,-140.5],'B_WYE',
            'B_WLAW','B_DUAN','B_ELAW','B_EYE',[752,-140.5],'B_EYANG','B_EHUA','B_EYIN',[752,-596],[725,-620],'B_NG'],
           ['C_SG']+['C_W'+str(i) for i in range(1,12)]+['C_NG']+['C_E'+str(i) for i in range(11,0,-1)]+['C_SG']]
    for ids in walls:
        pp=[project(w.pt(k)) for k in ids]
        for i,(a,c) in enumerate(segments(pp)):
            if ids[i] in ('A_E5','A_GAL'):
                continue
            s.line(a,c,'#596254',3.2,'wall')
            idx.line(a,c,4)
    # 叠放顺序遵从道路高差。
    priority=['CREEK','POST','COACH','GALLERY']
    for rid in sorted(w.roads,key=lambda r:priority.index(r)+1 if r in priority else 0):
        rd=w.roads[rid]
        if rid in ('HIGH','ROCK'):
            continue
        xy=list(map(project,w.path(rid)))
        width=rd['width_m']*SCALE
        color={'ferry':WATER,'gallery':'#6c5387','steps':'#896536','royal':'#aa4228',
               'pack':'#7a5636','tunnel':'#ae572e','foot':'#83613d'}.get(rd['kind'],'#976e3b')
        dash={'steps':'3 4','pack':'4 5','tunnel':'12 10','ferry':'5 5'}.get(rd['kind'],'')
        if rd['kind'] not in ('steps','pack','tunnel','foot','ferry'):
            s.poly(xy,PAPER,width+2)
        s.poly(xy,color,width if dash else width*.68,dash=dash,note=rd['name'])
        for a,c in segments(xy):
            idx.line(a,c,width/2+2)
    nt=w.d['legacy']['north']
    ox,oy,_=nt['origin_m']
    xx=[project((ox+p[0],oy+p[1])) for p in w.out['north_poses'][::14]]
    s.poly(xx,GOLD,nt['road_m']*SCALE)
    for a,c in segments(xx):
        idx.line(a,c,5)
    ph=w.pt('B_TONG')
    s.poly([project((ph[0]+p[0],ph[1]+p[1])) for p in w.out['hall_poses'][::12]],RED,4)
    for k in ['B_TJ','B_CT','B_OUTBR','B_INBR','D_STONE','E_BR','A_BR']:
        box=polybox(w.rect(k),project)
        s.rect(box,'#fff5d7',INK,1.9,'building',w.lm[k]['name'])
        idx.add(pad(box,3))
    for j in range(1,9):
        yy=project([0,-27+6*j])[1]
        s.line((X0-5,yy),(X0+5,yy),INK,1,'building')
    # 小方框为施工接口，星点完全不进入本图。
    for k,p in w.ports.items():
        x,y=project(p['world_m'])
        t=4.2 if p['kind']=='water' else 4.6
        box=(x-t,y-t,x+t,y+t)
        s.rect(box,'#fdf7e4',WATER if p['kind']=='water' else '#6e4418',1.55,'interface',k+'  '+p['name'])
        idx.add(pad(box,4))
    # 各区分区号、主要建筑、道路和水口。标签距实体较远时自动加引线。
    labels=[]
    def put(k,msg,size=19,c=TEXT,style='small'):
        labels.append((k,msg,size,c,style))
    for k,p,name in [('F',[-212,-1128],'四山'),('A',[-142,-825],'紫微宫'),('B',[442,-810],'太微垣'),
                     ('C',[-828,497],'天市垣'),('D',[-379,-777],'驿监文昌'),('E',[-807,-285],'瑶池')]:
        put(p,'TG-'+k+'   '+name,24,ZONE[k][1],'zone')
    for k in ['B_LEI','C_CAI']:
        put(k,w.lm[k]['name']+'   /   无星点',23,RED,'new')
    put('I23','I23   云门 → 兜率宫分图',20,RED,'new')
    for k,title in [('B_TJ','天津 · 原点 O'),('B_CT','朝天桥'),('E_FERRY','西渡 · 舟'),('B_TONG','通明殿'),
                    ('A_GATE','阊阖门'),('B_DUAN','端门'),('D_SG','御马监南门'),('E_YARD','回车场'),('E_PAL','瑶池宫'),
                    ('C_PIER','北埠'),('C_SOUTH','南市'),('C_NORTH','东北市'),('B_DRILL','北斗校场'),('A_HOME','帝居'),
                    ('I30','东南麓入洞'),('I31','山腹南天门'),('I32','北洞口'),('I33','岭内十字'),('I34','盆地三岔')]:
        put(k,title,21,INK,'key')
    for k,msg in [('SOURCE','W1  石罅'),('TURN','天河'),('SINK','氐亢伏口'),('CAVE','地下潭'),
                  ('ZI_LAKE','W2  内湖'),('INTAKE','西引'),('OUTLET','东出'),('JOIN','汇河'),
                  ('POST_SRC','W3  驿溪'),('DRINK','饮马塘'),('TREAT','W4  净水塘'),
                  ('GREEN_SRC','W5  翠水'),('PEACH_SRC','W6  桃园泉'),('YAO','瑶池'),
                  ('SILL','石坎'),('DOU','W7  斗库'),('SLUICE','西闸'),('LIP','斗箕白瀑'),
                  ('WELL','W8  井泉'),('STONE','石潭'),('PLANT','灌口')]:
        put(k,msg+'  '+num(w.z(k)),18,WATER if k!='TREAT' else RED,'key')
    for k in 'D_NE D_POST D_HOST D_WEN E_PEAR D_FIELD A_GARDEN A_ARMY A_YIN A_SHU A_LAW A_IN A_CHEF B_TOP B_MID B_LOW B_HUBEN B_NG B_LING B_OBS B_MING B_WLAW B_EYIN C_PRISON C_COURT C_LIANG C_BUREAU C_SG C_NG F_ROOT F_HAND'.split():
        put(k,w.lm[k]['name'],18)
    for seq in w.d['constellations'].values():
        for k in seq:
            if k not in ('F_DOU','F_JING'):
                put(k,w.lm[k]['name'],19,INK,'key')
    for k,title in [([-1187,210],'劲草山'),([262,1058],'平邪山'),([1195,369],'束木山'),([245,-1130],'蛟龙山'),
                    ([1224,-365],'北海'),([-360,551],'南北大街'),([-100,-300],'三台道'),([0,-193],'御道'),
                    ([155,489],'津路'),([478,475],'朝天道'),([85,742],'市道'),('I06','阁道'),('I22','西磴折返'),
                    ('I17','房宿轮牧'),('I26','坝脚止'),('I27','西南鞍部'),('I25','虚宿低鞍'),('I28','东肩'),
                    ('JET_N','岩棚海泉'),('F_BAY','避车坪'),('I19','娄宿岔口')]:
        put(k,title,22 if title.endswith('山') else 18,MUTED,'zone' if title.endswith('山') else 'small')
    label_map(s,idx,labels)
    s.txt(106,3235,'N ↑     北上东右       X 东向  /  Y 南向       标高与平面均为米       □ 交接面',21,INK,True)
    for x,col,title in [(1120,WATER,'水流'),(1300,GOLD,'地面路'),(1510,RED,'车驾'),(1710,'#6c5387','阁道'),(1910,'#4d6864','片界'),(2120,'#957244','驮道或石阶')]:
        s.line((x,3227),(x+49,3227),col,5,'frame','7 5' if x>=1900 else '')
        s.txt(x+62,3235,title,21,INK)
    for i in range(5):
        x=2620+i*120
        s.rect((x,3202,x+120,3216),INK if not i%2 else PAPER,INK)
    for i,t in [(0,'0'),(1,'100'),(2,'200'),(5,'500 m')]:
        s.txt(2620+i*120,3246,t,19,INK,True,'middle')


def schedules(s):
    w=s.w
    x,r=3404,4740
    s.panel('zones',(x,242,r,887),'02    图册分工与放样包络','TG-A — TG-F   /   m')
    for u,t in [(3437,'图册'),(3570,'工作层与区域'),(4165,'X 范围'),(4360,'Y 范围'),(4560,'Z 范围')]:
        s.txt(u,353,t,20,MUTED,True)
    for j,(letter,zone) in enumerate(w.zones.items()):
        color=ZONE[letter[-1]]
        y=373+j*76
        lv=zone['sublevels'][0]
        b=w.levels[lv]['bounds_m']
        s.rect((3428,y,4716,y+67),color[0])
        s.rect((3428,y,3436,y+67),color[1])
        s.txt(3452,y+42,letter,25,color[1],True,'start','mono')
        s.txt(3570,y+27,zone['name'],20,INK,True)
        s.txt(3570,y+54,lv+('  +  L_TG_DouShuai' if letter=='TG-E' else ''),18,color[1],False,'start','mono')
        for i,u in enumerate((4165,4360,4560)):
            s.txt(u,y+42,f'{b[0][i]}..{b[1][i]}',21,INK,True,'start','mono')
    s.txt(3435,863,'外框用于加载。分片以虚线及分块表为准，TG-E 独立层另见 03。',20,MUTED)
    s.panel('cloud',(x,906,r,1630),'03    西磴折返与独立高崖','I22 — I23    /    TG-E')
    s.txt(3436,1024,'西磴局部    1∶625',23,INK,True)
    s.txt(4020,1024,'离恨天    1∶1250',23,INK,True)
    s.txt(4704,1024,'L_TG_DouShuai',21,TEAL,True,'end','mono')
    s.rect((3435,1049,3964,1479),'#f5f1e6','#bcc9c2',1.5)
    s.rect((4007,1049,4707,1479),'#edf3ee','#aec6bb',1.5)
    cloud=w.ports['I23']
    start,end,palace=w.pt('I23'),cloud['target_m'],w.pt('E_DOU')
    portal=w.d['portal']
    steps=lambda route:[round(abs(b[2]-a[2])/portal['flight_m'][0]) for a,b in segments(w.path(route)) if b[2]!=a[2]]
    east,west=steps('CLOUD')
    high,=steps('HIGH')
    map1=lambda p:(3518+(p[0]-start[0])*4.8,1105+(p[1]-min(a[1] for a in w.path('CLOUD')))*4.8)
    map2=lambda p:(4320+(p[0]-palace[0])*2.4,1178+(p[1]-palace[1])*2.4)
    for fn,key in [(map1,'CLOUD'),(map2,'HIGH')]:
        poly=[fn(p) for p in w.path(key)]
        a=4.8 if key=='CLOUD' else 2.4
        span_px=w.roads[key]['width_m']*a
        s.poly(poly,INK,span_px+5,role='wall')
        s.poly(poly,'#ffe3a9',span_px)
        for i,(f,t) in enumerate(segments(poly)):
            if w.path(key)[i][2]!=w.path(key)[i+1][2]:
                for st in range(1,20):
                    x0,y0=interp(f,t,st/20)
                    s.line((x0-1.8*a,y0),(x0+1.8*a,y0),RED,1.5,'')
            arrow(s,f,interp(f,t,.62),TEAL,14)
    s.line((3825,1073),(3825,1456),GOLD,10)
    s.txt(3877,1112,'金阶',19,GOLD,True,'middle')
    s.txt(3877,1450,'西渡',19,GOLD,True,'middle')
    s.txt(3880,1238,'I22',19,RED,True,'middle','mono')
    s.txt(3880,1266,f'{w.z("I22"):+g}',19,RED,True,'middle','mono')
    s.txt(3640,1085,f'{w.path("CLOUD")[2][2]:+g}',18,INK,True,'middle','mono')
    s.txt(3718,1368,f'{west} 级',20,INK)
    s.txt(3690,1407,f'东梯 {east} 级',18,MUTED)
    s.txt(3518,1243,'I23',19,RED,True,'middle','mono')
    s.txt(3518,1434,f'{start[2]:+g}',20,RED,True,'middle','mono')
    b=polybox(w.rect('E_DOU'),map2)
    s.rect(b,'#ffe5bc',RED,3,'building')
    s.rect(pad(b,-10),'none',RED,1.6,'building')
    s.txt(4320,1143,'离恨天兜率宫',29,RED,True,'middle')
    s.txt(4320,1187,' × '.join(map(num,w.lm['E_DOU']['size_m'][:2]))+f' m    /    {palace[2]:+g}',21,INK,True,'middle')
    s.txt(4320,1234,'无星点 · 本作按考据定址',19,RED,True,'middle')
    s.txt(4050,1389,f'{high} 级上崖',21,INK,True)
    s.txt(4050,1433,'独立光影与拾取',19,MUTED)
    s.txt(4443,1415,f'I23   {end[2]:+g}',22,TEAL,True,'start','mono')
    shift=', '.join(f'{i:+g}' for i in cloud['translation_m']).replace('-','−')
    elbow=' + '.join(map(num,portal['elbow_m']))
    s.txt(3436,1522,f'双端直角廊 {elbow} m     /     净 {cloud["width_m"]} × {cloud["clear_m"]} m     /     平移 Δ ({shift}) m     /     不同时显景',21,INK,True)
    s.txt(3436,1563,f'主层云门 ({xyz(start)})      →      上层接面 ({xyz(end)})      →      宫基中心 ({xyz(palace)})'.replace('-','−'),20,TEXT)
    ext=w.levels['L_TG_DouShuai']['bounds_m']
    limits='       '.join(f'{i}  {a} 至 {b}' for i,a,b in zip('XYZ',*ext)).replace('-','−')
    s.txt(3436,1603,f'独立层范围    {limits}       ·       严禁高阁叠压下层',20,MUTED)
    s.panel('flows',(x,1648,r,2429),'04    八组水系与控制标高','NORMAL / FLOOD    ·    m')
    z=lambda k:num(w.z(k))
    a=lambda k:z(k)+' / '+num(w.nodes[k]['flood_m'])
    for j,(k,name,line,info) in enumerate([
        ('W1','天河干流',f'石罅 {z("SOURCE")} → 西渡 {z("FERRY")} → 天津 {z("TJ")} → 朝天桥 {z("CT")} → 伏口 {z("SINK")}',f'地下跌潭 {z("CAVE")}，海泉压头 {z("JET_N")} / {z("JET_S")}。白瀑另谷，地下禁航。'),
        ('W2','紫微内湖',f'分水 {z("SPLIT")} → 引口 {z("INTAKE")} → 湖 {z("ZI_LAKE")} → 出口 {z("OUTLET")} → 汇河 {z("JOIN")}','文昌南桥下穿入，东垣外南折，经下台东桥回河。'),
        ('W3','驿溪与瑶池',f'溪源 {z("POST_SRC")} → 饮马塘 {z("DRINK")} → 瑶池 {a("YAO")} → 坎顶 {z("SILL")} → 落潭 {a("PLUNGE")}','另分北渠 → 驿传间石涵 → 蓄水池 → 饮槽、马医、洗马净管。'),
        ('W4','洗马独沟',f'污沟 {z("DRAIN")} → 沉沙池 {z("SAND")} → 净水塘 {a("TREAT")}     /     封边顶 {num(w.waters["W4"]["containment"]["rim_m"])}',f'独立收水。净管离污沟最高水位 {w.nodes["WASH_TAP"]["bed_m"]-w.nodes["DRAIN"]["flood_m"]:.1f} m，满塘停洗。'),
        ('W5','翠水',f'泉 {z("GREEN_SRC")} → 厨取 {z("KITCHEN")} → 酒取 {z("WINE")} → 洗瓮 {z("RINSE")} → 池东北 {z("NE_IN")}','取水台与小桥错开，下游过旧桥与送果廊。'),
        ('W6','桃园山泉',f'后园 {z("PEACH_SRC")} → 上潭 {z("UPPER")} → 中潭 {z("MIDDLE")} → 下潭 {z("LOWER")} → 独涵 {z("CUL6")} → 池北 {z("P_IN")}','与西涧、翠水分三口入池。'),
        ('W7','斗宿水库',f'汇水 {z("NORTH_SRC")} → 库 {z("DOU")} → 东肩溢口 {z("SPILL7")} → 岩峡 {z("GORGE")} → 崖 {z("LIP")} → 海 {z("WHITE")}',f'西闸 {z("SLUICE")} → 牛饮 {z("OX_USE")}、女宿水院 {z("WEAVE")}。与蛟龙山南两泉隔山。'),
        ('W8','井宿泉',f'泉谷 {z("WELL")} → 分泉 {z("FORK8")} → 东引苗圃 {z("PLANT")}    /    余泉南下石潭 {z("STONE")}','南麓独流，鬼宿祠南阶与引渠分居岭路两侧。')]):
        y=1738+j*84
        if j%2==0:
            s.rect((3429,y,4715,y+77),'#ebf1ef')
        s.txt(3443,y+46,k,23,RED if k=='W4' else WATER,True,'start','mono')
        s.txt(3511,y+46,name,21,INK,True)
        s.txt(3690,y+30,line,20,WATER if k!='W4' else RED,True)
        s.txt(3690,y+61,info,18,MUTED)


def bridge_panels(s):
    w=s.w
    m=w.out['bridge']
    west,tj,ct=(w.d['bridges'][k] for k in ('WEST','TJ','CT'))
    ship=w.d['navigation']
    vessel=ship['ship_lwh_m']
    lane=ship['lane_m']
    flood=w.nodes['CT']['flood_m']
    half=ct['clear_span_m']/2
    landing=west['landing_run_m']
    s.panel('crossings',(3404,2447,4740,3266),'05    三渡限界与船车分时','WIDTH / ELEVATION    ·    m')
    def right(y,name,lines):
        s.txt(4102,y,name,24,INK,True)
        for i,t in enumerate(lines):
            s.txt(4102,y+41+i*33,t,20,TEXT)
    s.txt(3441,2561,'西渡  /  岸至岸剖面',21,TEAL,True)
    s.line((3437,2652),(4052,2652),WATER,4)
    s.poly([(3445,2617),(3515,2617),(3659,2631),(3673,2631)],GOLD,7,role='bridge')
    s.poly([(4044,2617),(3974,2617),(3830,2631),(3816,2631)],GOLD,7,role='bridge')
    s.poly([(3706,2631),(3790,2631),(3779,2663),(3717,2663)],INK,2,'#d1a357',True,'bridge')
    s.txt(3748,2703,f'{landing} m 跳板     /     水面 {w.nodes["FERRY"]["width_m"]} m     /     {landing} m 跳板',19,TEXT,True,'middle')
    right(2565,'西渡    只设渡船',[
        '泊位 '+' × '.join(map(num,west['berth_m']))+' m，渡船 '+' × '.join(map(num,west['boat_m']))+' m。',
        f'跳板宽 {west["ramp_width_m"]} m，常、汛两态最大坡 {m["ferry"]:.2f}%。',
        '过船先等靠岸，渡船开航时封横向船道。'])
    s.line((3430,2740),(4714,2740),'#b4c4c6',1.4)
    s.txt(3441,2782,'天津  /  九段展开',21,TEAL,True)
    for j in range(9):
        x=3445+68*j
        central=j+1 in w.d['bridges']['TJ']['removed']
        s.rect((x,2812,x+62,2862),'#fff2dd' if central else '#deeceb',RED if central else TEAL,2,'bridge')
        s.txt(x+31,2844,str(j+1),20,RED if central else INK,True,'middle','mono')
    s.line((3649,2881),(3847,2881),RED,2)
    s.txt(3748,2916,f'{tj["removed"][0]}–{tj["removed"][-1]} 段拆开    /    航口 {num(m["open"])} m',20,RED,True,'middle')
    right(2785,'天津    常水第五段中心 ±0.00',[
        f'{tj["pontoons"]} × {tj["module_length_m"]} m，桥宽 {tj["width_m"]} m，护缘后车侧余 {m["floating"]:.2f} m。',
        f'{tj["gangway_m"]} m 接岸板，涨水抬 {w.nodes["TJ"]["flood_m"]-w.z("TJ"):.2f} m，接坡 {m["lift"]:.2f}%。',
        '北岸西侧另列石阶。合桥通车，开口停驾。'])
    s.line((3430,2965),(4714,2965),'#b4c4c6',1.4)
    s.txt(3441,3006,'朝天桥  /  拱腹验船（竖向放大）',21,TEAL,True)
    p=lambda x,z:(3748+x*9,3117-z*18)
    dome=[p(half*j/48,ct['intrados_crown_m']-ct['intrados_rise_m']*(j/48)**2) for j in range(-48,49)]
    s.poly(dome,INK,4,role='bridge')
    s.poly([p(t,z) for t,z in ct['profile_yz_m'] if abs(t)<=12 or abs(t)==36],GOLD,5,role='bridge')
    s.line(p(-33,flood),p(33,flood),WATER,3)
    s.rect((*p(-lane/2,flood+vessel[2]),*p(lane/2,flood)),'#b4d7da',WATER,1.5,'bridge')
    s.txt(3748,3206,f'净跨 {ct["clear_span_m"]} m    /    中央 {lane} m 航带    /    汛水 {flood:.2f}'.replace('-','−'),20,TEXT,True,'middle')
    right(3009,'朝天桥    车船立交',[
        f'桥面宽 {ct["width_m"]} m，最高 {max(z for _,z in ct["profile_yz_m"]):+.2f}，最大坡 {num(w.out["vehicles"]["COURT"]["slope"])}%。',
        f'拱腹最低通航净空 {m["arch"]:.3f} m，船高 {vessel[2]:.2f} m。',
        f'船顶余 {m["ship"]:.3f} m，最薄拱厚 {m["stone"]:.3f} m。',f'验算船长 {vessel[0]} m、宽 {vessel[1]} m、吃水 {ship["draft_m"]} m。'])
    s.txt(3439,3246,'三渡按本箱庭船型验算。渡口不架桥，汛限以上、风浪及启闭实机另测。',18,MUTED)


def profile_chain(w,key):
    if key=='NS':
        chain=list(reversed(w.path('IMPERIAL')))
        king=w.path('KING')
        segments0=[king[king.index(w.pt('A_GATE'))::-1],w.path('FLOAT_S')[::-1],
                   w.path('CROSS')[::-1],w.path('SOUTH')[::-1]]
    else:
        chain=w.path('POST')
        m=w.path('HORSE')
        segments0=[w.path('TIERS'),m[:m.index(w.pt('I44'))+1]]
    for path in segments0:
        require(chain[-1]==path[0],'SECTION',key)
        chain.extend(path[1:])
    return chain


def sections(s):
    w=s.w
    for j,section in enumerate(w.d['drawing']['profiles']):
        x=60+j*2350
        r=x+2330
        key=section['id']
        chain=profile_chain(w,key)
        station=[0.]
        for a,b in segments(chain):
            station.append(station[-1]+delta(a,b))
        end=station[-1]
        ratio=(r-x-174)/end
        vs=2.68 if not j else 5.5
        ref=3617 if not j else 3645
        fn=lambda d,z:(x+90+d*ratio,ref-z*vs)
        s.panel('section'+key,(x,3287,r,3746),'0'+str(6+j)+'    '+section['name'],
                f'{end:.1f} m   /   V : H = {vs/ratio:.2f}')
        for z in ([50,25,0,-15] if not j else [25,15,5,0]):
            _,a=fn(0,z)
            s.line((x+78,a),(r-69,a),'#9fb4b3',1.5 if z==0 else 1,'','6 5')
            s.txt(x+67,a+5,f'{z:+d}' if z else '0',16,MUTED,True,'end','mono')
        pp=[fn(d,p[2]) for d,p in zip(station,chain)]
        s.poly([(pp[0][0],3676)]+pp+[(pp[-1][0],3676)],'none',0,'#dce9df',True)
        s.poly(pp,TEAL,4,role='section')
        for t,mark in ([('A_BR','ZI_LAKE'),('B_TJ','TJ')] if not j else [('B_INBR','IN_BR'),('B_OUTBR','OUT_BR')]):
            i=chain.index(w.pt(t))
            a,b=fn(station[i],w.z(mark))
            size=44 if not j else 13
            s.line((a-size,b),(a+size,b),WATER,4,'section')
        for i,(k,title) in enumerate(section['stops']):
            idx=chain.index(w.pt(k))
            u,v=pp[idx]
            lx=x+100+(r-x-200)*i/(len(section['stops'])-1)
            s.txt(lx,3397,title,20,INK,True,'middle')
            s.txt(lx,3426,f'{w.z(k):+.2f}',18,TEAL,True,'middle','mono')
            s.poly([(lx,3438),(u,3465),(u,v-5)],'#789594',1.15,role='leader')
            s.rect((u-4,v-4,u+4,v+4),TEAL)
        for n in range(0,int(end),250):
            if (end-n)*ratio<95:
                continue
            t,_=fn(n,0)
            s.line((t,3676),(t,3687),MUTED,1.4)
            s.txt(t,3713,str(n),17,MUTED,True,'middle','mono')
        s.txt(r-36,3713,'桩距 m',18,MUTED,True,'end')


def sweep(s,poses,dims,fn,col,step=3):
    # 外廓每三姿态成带，直线段用两端连线，检算仍用全采样。
    path=poses[::step]+[poses[-1]]
    left=[]
    right=[]
    for p in path:
        q=hull(p,dims)
        left.append(fn(q[0]))
        right.append(fn(q[3]))
    for k in (1,2):
        e=[fn(hull(p,dims)[k]) for p in path]
        start=[fn(hull(p,dims)[0 if k==1 else 3]) for p in path]
        s.poly(start+e[::-1],'none',0,col,True,extra=' fill-opacity=".28"')
    s.poly(left+right[::-1],'none',0,col,True,extra=' fill-opacity=".38"')
    s.poly([fn(p) for p in path],col,1.9,dash='5 4')
    for k in (1,2):
        s.poly([fn(hull(p,dims)[k]) for p in path],col,1.4)
    for n in (0,len(path)//3,2*len(path)//3,len(path)-1):
        s.poly([fn(p) for p in hull(path[n],dims)],col,1.5,'none',True,'vehicle')


def note_rows(s,x,y,rows,dy=44,size=21):
    for j,t in enumerate(rows):
        s.txt(x,y+j*dy,t,size,INK if j==0 else TEXT,j==0)


def details(s):
    w=s.w
    c=w.d['vehicle']
    dims=(c['rear_m'],c['front_m'],c['width_m']/2)
    h=w.d['legacy']['hall']
    s.panel('hall',(60,3770,1160,4452),'08    端门至朝庭    /    原图平移','1 : 500    TG-B')
    p=lambda v:(337+6*v[0],4006+6*v[1])
    for title,box in h['obstacles_m'].items():
        s.rect(polybox(box,p),'#9a6143' if title=='内屏四星' else '#c1b69f',INK,1.5,'building',title)
    s.rect(polybox((-26,14,-6,32),p),'#ccdcd5',TEAL,1,'building')
    s.rect(polybox((16,14,26.5,32),p),'#ccdcd5',TEAL,1,'building')
    poses=w.out['hall_poses']
    sweep(s,poses,dims,p,RED)
    s.txt(163,3912,'朝庭 ↑',17,INK,True)
    s.txt(116,4389,'北行 R12',19,MUTED,True)
    for k in ('北行','南行'):
        hit=w.out['hall'][k]
        s.poly([p(q) for q in hull(hit[-1],dims)],INK,2,'none',True,'vehicle')
    s.line((575,3870),(575,4422),'#c1cdcb',1.5)
    note_rows(s,607,3901,['通明殿   56 × 20 m','中门 6.40 − 2 × 0.25 = 5.90 m','净高 6.0 m，中轴平穿。','端门净宽 7.50 m，开扇计入扫掠。','内屏长 20 m，偏西 6 m。','屏南面至端门内墙面 21.50 m。'],42)
    results=w.out['hall']
    for i,title in enumerate(('北行','南行','六列')):
        y=4183+i*58
        s.rect((600,y-29,1127,y+16),'#e7f0eb')
        s.txt(615,y,title,20,TEAL,True)
        s.txt(690,y,f'{results[title][0]:.3f} m',20,INK,True,'start','mono')
        s.txt(813,y,results[title][3].replace('通明殿',''),18,MUTED)
    s.txt(610,4391,'墨线标两向最窄姿态，绿框为演礼队列。',19,TEXT)
    s.txt(610,4422,f'每向 {len(poses)} 姿态，步长 ≤ 0.05 m。',19,TEXT)
    s.panel('north',(1181,3770,2616,4452),'09    壁宿书库至室宿工场    /    料车扫掠','1 : 500    TG-F')
    p=lambda v:(1367+6*v[0],3857+6*v[1])
    n=w.d['legacy']['north']
    s.poly([p(a) for a in w.out['north_ring']],INK,2,'#f7ecd3',True,'building')
    for box in n['walls_m']:
        s.rect(polybox(box,p),'#c1b69f',INK,1.5,'building')
    sweep(s,w.out['north_poses'],n['loaded_m'],p,GOLD,5)
    sweep(s,w.out['north_bay'],n['loaded_m'],p,TEAL,4)
    sweep(s,w.out['north_loop'],n['empty_m'],p,RED,4)
    hit=w.out['north']['进场']
    s.poly([p(a) for a in hull(hit[3],n['loaded_m'])],INK,2,'none',True,'vehicle')
    s.txt(1250,3938,'驿桥西分路起坡',21,INK,True)
    s.txt(1250,3981,'首 83.699 m    /   +4%',20,MUTED)
    s.txt(1250,4020,'两弯 R12',20,MUTED)
    s.txt(1250,4056,'弯间直坡 16 m',20,MUTED)
    s.txt(1850,3891,'壁宿书库',19,INK,True,'middle')
    s.txt(2171,3891,'室宿工场',19,INK,True,'middle')
    s.txt(1840,4121,'避车坪 52 × 11 m',21,TEAL,True,'middle')
    s.txt(2342,4172,'南坪 38 × 30 m',21,RED,True,'middle')
    s.txt(2342,4217,'东换驮 2.40 m →',20,MUTED,True,'middle')
    s.txt(1740,4240,'6 m 车道    /    全程单车放行    /    空车回转 R10',19,INK,True)
    s.line((1210,4327),(2584,4327),'#c1cdcb',1)
    for j,(k,v) in enumerate(w.out['north'].items()):
        x=1230+j*343
        s.txt(x,4373,k+'余量',19,MUTED)
        s.txt(x,4418,f'{v[0]:.3f} m',28,TEAL,True,'start','mono')
    s.panel('turn',(2637,3770,3670,4452),'10    宫东回车    /    单车放行','1 : 300    TG-E')
    x,y,_=w.pt('I47')
    p=lambda v:(2910+10*(v[0]-x),4001+10*(v[1]-y))
    s.poly([p(a) for a in w.out['turn_ring']],INK,2,'#f7ecd3',True,'building')
    sweep(s,w.out['turn'],dims,p,RED)
    s.poly([p(a) for a in hull(w.out['turn_gap'][3],dims)],INK,2.4,'none',True,'vehicle')
    s.txt(2814,3905,'南门来车',18,INK,True,'end')
    s.txt(2975,3905,'原坡北返',18,INK,True)
    s.txt(2910,4432,'44 × 46 m    /    西侧步行入宫',18,MUTED,True,'middle')
    beam,=[v for (a,b,_,_),v in w.out['clearances'].items() if a=='GALLERY' and b=='COACH']
    led=w.pt('I47')[1]-w.rect('E_YARD')[1]
    note_rows(s,3171,3902,[f'御马监南门  {w.path("COACH")[0][2]:+.2f}',f'阁道下净高 {beam:.3f} m',
        f'车道宽 {w.roads["COACH"]["width_m"]} m，最大坡 {w.out["vehicles"]["COACH"]["slope"]:.1f}%。','下候车位在回车场内。',
        f'入场直行 {num(led)} m 后起转，',f'转向半径 {w.d["vehicle"]["turn_radius_m"]} m。','车轴回到原点，车头向北。','上端候在套车场。'],43,20)
    s.rect((3164,4274,3642,4409),'#e4efe8')
    s.txt(3181,4319,'扣除离散误差后，回转段余',19,TEAL,True)
    s.txt(3181,4380,f'{w.out["turn_gap"][0]:.3f} m',39,TEAL,True,'start','mono')
    s.panel('audit',(3691,3770,4740,4452),'11    总控验算摘要','STAGE 1    /    PASS')
    for i,(key,value) in enumerate(summary_rows(w)):
        y=3863+56*i
        if i%2==0:
            s.rect((3715,y,4716,y+49),'#eef3ef')
        s.txt(3732,y+33,key,20,MUTED)
        s.txt(4695,y+33,value,20,INK,True,'end')
    s.group('footer',(60,4470,4740,4544))
    s.rect((60,4470,4740,4544),INK)
    s.txt(94,4516,'放样    /    Z 为基面高程，外廓含场地预留。剖面按路线累计平距展开。运动余量已扣离散误差，属几何验证。',22,'#f5f5ef',True)
    s.txt(4697,4516,'K8    /    天宫UE5放样坐标.json    ·    天宫总控校验.py    ·    本作按考据定址，不增星点',22,'#b9d7d7',True,'end')


def summary_rows(w):
    q=w.out
    car=w.d['vehicle']
    king=(car['rear_m']+car['front_m'],car['width_m'],car['height_m'])
    return [('分区 / 工作层 / 地标',f'{len(w.zones)} 区   /   {len(w.levels)} 层   /   {len(w.lm)} 处'),
            ('接口 / 跨层 / 最大残差',f'{len(w.ports)} 处   /   {q["cuts"]} 处   /   {q["offset"]/1000:.3f} m'),
            ('水系 / 节点 / 分段',f'{len(w.waters)} 组   /   {len(w.nodes)} 点   /   {q["edges"]} 段'),
            ('瑶池坎高于落潭汛水',f'{q["weir"]:.3f} m'),
            ('净水塘至饮马塘岸际',f'{q["ponds"]["TREAT/DRINK"]:.3f} m'),
            ('过桥、过涵与水上架空',f'{len(q["hydraulic"])} 处'),
            ('车驾尺寸 / 车轴转弯半径',' × '.join(f'{v:.1f}' for v in king)+f' m   /   R{num(car["turn_radius_m"])}'),
            ('三干线最大坡度','   /   '.join(f'{q["vehicles"][k]["slope"]:.1f}%' for k in ('KING','COURT','COACH'))),
            ('市门全闭仍可达','22 坊门   +   北埠'),
            ('负向反例按预期被拒',f'{len(q["negatives"])} / {len(q["negatives"])}')]


def render(w,digest):
    s=Plate(w,digest)
    header(s)
    plan(s)
    schedules(s)
    bridge_panels(s)
    sections(s)
    details(s)
    xml=s.end()
    root=ET.fromstring(xml)
    require(root.get('viewBox')==f'0 0 {W} {H}' and len(root.findall('{*}g'))==13,'XML','主图图框或分图丢失')
    return xml


# ---------- Edge 字形实测。保留完整原 SVG，脚本只读取 DOM，绝不挪字 ----------
DOM_QA = r"""
window.addEventListener("load", async () => {
  await document.fonts.ready;
  const svg=document.querySelector('svg');
  const elements=Array.from(svg.querySelectorAll('text'));
  const errors={clips:[],overlaps:[],lines:[],empty:[]};
  const toBox=el=>{
    const r=el.getBBox(), stroke=el.classList.contains("label")?2:0;
    return [r.x-stroke,r.y-stroke,r.x+r.width+stroke,r.y+r.height+stroke];
  };
  const inside=(r,b)=>r[0]>=b[0] && r[1]>=b[1] && r[2]<=b[2] && r[3]<=b[3];
  const overlap=(a,b)=>a[0]<b[2] && a[2]>b[0] && a[1]<b[3] && a[3]>b[1];
  const hits=(p,q,r,thick)=>{
    let low=0,high=1;
    for(let i=0;i<2;i++){
      const d=q[i]-p[i],lo=r[i]-thick,hi=r[i+2]+thick;
      if(!d){ if(p[i]<lo || p[i]>hi)return false; continue; }
      const t=(lo-p[i])/d, u=(hi-p[i])/d;
      low=Math.max(low,Math.min(t,u)); high=Math.min(high,Math.max(t,u));
      if(low>high)return false;
    }
    return true;
  };
  const lines=[];
  const counts={};
  for(const el of svg.querySelectorAll("[data-check]")){
    const role=el.dataset.check;
    if(getComputedStyle(el).stroke==="none")continue;
    let p=[];
    if(el.tagName==="rect"){
      const {x,y,width:w,height:h}=el.getBBox();
      p=[[x,y],[x+w,y],[x+w,y+h],[x,y+h],[x,y]];
    }else{
      p=Array.from(el.points,v=>[v.x,v.y]);
      if(el.tagName==="polygon")p.push(p[0]);
    }
    let sw=Number(el.getAttribute("stroke-width"))/2;
    for(let i=1;i<p.length;i++){
      lines.push([p[i-1],p[i],sw,role]);
      counts[role]=(counts[role]||0)+1;
    }
  }
  const view=svg.viewBox.baseVal, boxes=[];
  for(const el of elements){
    const content=el.textContent, panel=el.closest("g[data-panel]");
    const r=toBox(el), b=panel.dataset.panel.split(' ').map(Number);
    const style=getComputedStyle(el);
    if(!content.trim()||!el.getComputedTextLength()||el.getBoundingClientRect().height<1||
       style.visibility!=="visible"||Number(style.opacity)===0)errors.empty.push(content);
    if(!inside(r,b)||!inside(r,[0,0,view.width,view.height]))errors.clips.push([content,r,panel.id]);
    for(const [t,a] of boxes)if(overlap(r,a))errors.overlaps.push([content,t]);
    for(const [p,q,sw,role] of lines)if(hits(p,q,r,sw))errors.lines.push([content,role,p,q]);
    boxes.push([content,r]);
  }
  const report={texts:boxes.length,segments:lines.length,roles:counts,
    ua:navigator.userAgent,fonts:document.fonts.status,diagnostics:{}};
  for(const [k,v] of Object.entries(errors)){report[k]=v.length;if(v.length)report.diagnostics[k]=v.slice(0,30);}
  const result=document.createElement("pre");result.id='qa';
  result.textContent=JSON.stringify(report);
  document.body.replaceChildren(result);
});
"""


def edge_path():
    candidates=[os.environ.get('EDGE_PATH'),shutil.which('msedge')]
    for key in ('ProgramFiles(x86)','ProgramFiles','LOCALAPPDATA'):
        if os.environ.get(key):
            candidates.append(str(Path(os.environ[key])/'Microsoft/Edge/Application/msedge.exe'))
    for c in candidates:
        if c and Path(c).is_file():
            return c
    raise FileNotFoundError('找不到 Microsoft Edge。可设置 EDGE_PATH 指向本机 msedge.exe。')


def run_edge(directory, path, *flags):
    args=[edge_path(),'--headless=new','--disable-gpu','--no-first-run','--disable-extensions',
          '--disable-background-networking','--hide-scrollbars','--force-device-scale-factor=1',
          '--user-data-dir='+str(directory/'profile'),*flags,path.as_uri()]
    proc=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                        creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0),timeout=90)
    require(proc.returncode==0,'EDGE',proc.stderr[-500:].decode('utf-8','replace'))
    return proc.stdout.decode('utf-8','replace')


def edge(svg):
    with tempfile.TemporaryDirectory(prefix='K8-TG-Edge-') as folder:
        path=Path(folder)
        original=path/'TG-00.svg'
        original.write_bytes(svg.encode('utf-8'))
        png=path/'TG-00.png'
        page=path/'measure.html'
        width,height=ceil(1600*96/25.4),ceil(H/3*96/25.4)
        run_edge(path,original,f'--window-size={width},{height}','--screenshot='+str(png))
        snap=png.read_bytes()
        require(snap[:8]==b'\x89PNG\r\n\x1a\n' and struct.unpack('>II',snap[16:24])==(width,height) and
                len(snap)>100000,'PNG','Edge 未生成完整图像')
        page.write_text('<!doctype html><meta charset=utf-8><style>body{margin:0}</style><body>'
                        +svg+'<script>'+DOM_QA+'</script>',encoding='utf-8')
        dom=run_edge(path,page,f'--window-size={width},{height}','--virtual-time-budget=3500','--dump-dom')
        match=re.search(r'<pre id="qa">(.*?)</pre>',dom,re.S)
        require(match,'EDGE_DOM',dom[-500:])
        data=json.loads(html.unescape(match[1]))
        require(data['texts']==len(list(ET.fromstring(svg).iter('{http://www.w3.org/2000/svg}text')))
                and data['roles']['building']>0 and data['fonts']=='loaded' and 'Edg/' in data['ua'],'EDGE_TEXT',data)
        require(not data['diagnostics'],'EDGE_QA',data)
    require(not png.exists(),'TEMP','临时 PNG 未清理')
    return dict(**data,width=width,height=height)


def parcel_check(w):
    """把实体预留界与道路、湿边叠合。院落范围允许纳入其自身房屋，不把大院当实墙。"""
    fixed={k:w.rect(k) for k,v in w.lm.items() if v['kind'] in ('building','site','tower','wall')}
    for a,b in PAIRS(fixed,2):
        require(gap(fixed[a],fixed[b])>0,'BUILDING_CLASH',(a,b))
    for k,route in w.roads.items():
        path=w.path(k)
        for name,box in fixed.items():
            if name in w.d['access_exceptions'].get(k,[]):
                # 只接受明确到达建筑的端点与五帝内座仪制轴。
                require((k,name)==('IMPERIAL','A_FIVE') or any(within(p,box) for p in (path[0],path[-1])),
                        'ACCESS',(k,name))
                continue
            for a,b in segments(path):
                if gap(linebox(*a[:2],*b[:2]),box)>route['width_m']/2:
                    continue
                require(edge_box(a,b,box)>=route['width_m']/2,'ROAD_CLASH',(k,name))
    for g in w.waters:
        for a,b,r,ids in bank_shapes(w,g):
            for name,box in fixed.items():
                if gap(linebox(*a[:2],*b[:2]),box)>r:
                    continue
                require(edge_box(a,b,box)>r,'BANK_CLASH',(g,ids,name))
    require(not inside_poly(w.pt('E_LIGHT'),w.waters['W3']['pool_xy_m']) and
            inside_poly(w.pt('E_SLEEP'),w.waters['W3']['pool_xy_m']),'ISLAND','光碧堂在岸，寝阁在洲')


# ---------- 正文只替换有名数据区，手写的取舍和说明不被生成器覆盖 ----------
def table(columns,rows):
    data=[columns,['---']*len(columns)]
    data.extend(rows)
    require(all(len(r)==len(columns) for r in data),'COLUMNS',columns)
    return '\n'.join('| '+' | '.join(str(c).replace('|','&#124;') for c in row)+' |' for row in data)


def code(s):
    return '`'+s+'`'


def fmt_box(points):
    return ' 至 '.join('('+xyz(t)+')' for t in points)


def ranges(b):
    return f'X [{num(b[0])}, {num(b[2])}]，Y [{num(b[1])}, {num(b[3])}]'


def make_tables(w,digest):
    d={}
    q=w.out
    lv=[]
    tiles=[]
    def short(k):
        return 'E′' if k=='L_TG_DouShuai' else w.levels[k]['zone'][-1]
    for k,v in w.levels.items():
        lv.append([v['zone'],code(k),'独立云门' if v['mode']=='isolated' else '无缝流式',
                   xyz(v['origin_m']),fmt_box(v['bounds_m'])])
        tiles.append([short(k),'<br>'.join(ranges(t) for t in v['rects_xy_m'])])
    d['levels']=table(['区','SubLevel','加载','层原点 m','三维 AABB，最小角至最大角 m'],lv)+'\n\n'+table(['分块','专属矩形并集，单位 m。E′ 为离恨天'],tiles)
    d['sites']=table(['放样 ID','项目','基面中心 m','外廓 L × W × H m','门线中心 m','归属'],[
        [code(k),w.lm[k]['name'],xyz(w.pt(k)),' × '.join(map(num,w.lm[k]['size_m'])),xyz(v['reception_m']),code(w.lm[k]['sublevel'])]
        for k,v in w.d['new_sites'].items()])
    rows=[]
    for k,p in sorted(w.ports.items(),key=lambda item:(item[0][0]=='H',item[0])):
        slope=max(abs(t) for _,t in q['adjacent'][k])
        label=' ↔ '.join(short(v['sublevel']) for v in p['ends'])
        r=', '.join(dict.fromkeys(t for t,_ in q['adjacent'][k]))
        info=p.get('note','')
        if p['kind']=='water':
            info='渠底 '+num(w.nodes[k]['bed_m'])+'，汛 '+num(w.nodes[k]['flood_m'])
        rows.append([code(k),label,p['name'],xyz(p['world_m']),num(p['width_m'])+' × '+num(p['clear_m']),
                     f'{slope:.3f} / {p["grade_max_pct"]}',code(r)+('，'+info if info else '')])
    d['ports']=table(['接口','端面','接点','世界 X, Y, Z m','宽 × 高 m','实坡 / 限坡 %','路线或工况'],rows)
    bridge=q['bridge']
    roads=table(['干线（到局部运动接点）','轴线平距 m','最大坡','直道侧余 m','顶余 m（已扣俯仰）'],[
        [w.roads[k]['name'],num(t['length']),num(t['slope'])+'%',num(t['lateral']),num(t['free'])]
        for k,t in q['vehicles'].items()])
    vert=table(['上层','下层','交点 X, Y m','梁下实净 m','硬下限 m'],[
        [w.roads[a]['name'],w.roads[b]['name'],xyz([x,y]),f'{v:.3f}',
         next(g['min_clear_m'] for g in w.d['grade_separations'] if g['route']==a and g['over']==b)]
        for (a,b,x,y),v in q['clearances'].items()])
    d['traffic']=roads+'\n\n'+vert+'\n\n'+table(['渡口','实算结果','通行限制'],[
        ['西渡',f'24 m 水面，10 × 4 m 泊位，16 × 3 m 跳板最大坡 {bridge["ferry"]:.2f}%','渡船 7.5 × 2.6 × 2.7 m，分时靠泊'],
        ['天津',f'桥宽 9 m，侧余 {bridge["floating"]:.2f} m。汛升 0.4 m，接板坡 {bridge["lift"]:.2f}% ',f'开口 {bridge["open"]} m。合桥禁船，拆桥禁车'],
        ['朝天桥',f'桥面 10 m，拱下汛期航带边缘净 {bridge["arch"]:.3f} m，船顶余 {bridge["ship"]:.3f} m',
         f'验船 10 × 3.4 × 3.2 m，吃水 1.2 m。拱石最薄 {bridge["stone"]:.3f} m']])
    waterlines=[]
    for k,g in w.waters.items():
        def ends(a):
            return w.nodes[a]['name']+' ('+xyz(w.pt(a))+')'
        for reach,j in g['reaches'].items():
            a,b=j['path'][0],j['path'][-1]
            status={'gravity':'自流','subsurface':'跌潭','pressure':'压头','overflow':'越坎'}[j['mode']]
            waterlines.append([k,code(reach)+' '+j['name'],ends(a),ends(b),status+' '+num(w.z(a)-w.z(b))])
    marks=[]
    for k,g in w.waters.items():
        for ref,t in g['nodes'].items():
            marks.append([k,code(ref),t['name'],xyz(w.pt(ref)[:2]),num(w.z(ref)),num(t['bed_m']),
                          num(t['flood_m']),num(t['width_m'])])
    cap='数值为 m。水位取设计常态，W7 取越堰工况，压流段列水头。湖面宽度按岸线多边形量，表列湖节点的宽为接口控制水带，塘列直径。'
    d['water']=table(['组','支段','起点 XYZ m','终点 XYZ m','类型与落差 m'],waterlines)+'\n\n'+cap+'\n\n'+table(
        ['组','编号','控制点','X, Y','水位','底','高水位','宽'],marks)
    dist_rows=[]
    for k,z in sorted(w.d['isolation']['minimum_bank_gap_m'].items()):
        ids=k.split('/')
        a,b=sorted(ids)
        dist_rows.append([k,' / '.join(w.waters[i]['name'].split('、')[0] for i in ids),num(z),f'{q["banks"][a+"/"+b]:.3f}'])
    for a,b,z in w.d['isolation']['pond_pairs_m']:
        dist_rows.append([a+' / '+b,w.nodes[a]['name']+'与'+w.nodes[b]['name'],z,f'{q["ponds"][a+"/"+b]:.3f}'])
    hydro=[]
    for k,(x,y,z,high,clear) in q['hydraulic'].items():
        thick,reserve,name=w.d['hydraulic_crossings'][k]
        hydro.append([name,xyz((x,y,z)),num(high),num(thick) if thick else '浮动',
                      f'{clear:.3f}' if thick else '另验浮动',num(reserve) if reserve else '见三渡'])
    d['gaps']=table(['系统或节点','隔离对象','下限 m','实测 m'],dist_rows)+(
        '\n\n未专列组合仍逐对核验，非交口默认净隔 '+num(w.d['isolation']['default_unconnected_m'])+
        ' m。下表按交点处控制标高验槽内高水位，朝天桥另验整条航带。地下路段按水头检余量。\n\n')+table(
        ['交越点','上层 X, Y, Z m','高水 m','扣结构 m','余空 m','下限 m'], hydro)
    d['style']=table(['母本码','参照','适用区域','单层净高 m','处理'],[
        [k,v['model'],{'PAL':'紫微、太微、明堂与雷府','CIV':'天市、正署、贯索、天纪、驿监、文昌',
                        'GAR':'瑶池、蟠桃园、离恨天','ROC':'四山、二十八宿、南天门与西北双阙'}[k],
         '–'.join(f'{u:.1f}' for u in v['clear_m']),v['rule']] for k,v in w.d['architecture'].items()])
    d['workers']=table(['区 / 前缀','生成脚本','单件 JSON','矢量图目录','本区手册'],[
        [code(t['sheet_prefix']+'…'),code(t['script']),code(t['objects']),code(t['svg_dir']),code(t['manual'])] for t in w.zones.values()])
    verified=summary_rows(w)+[
        ('主箱庭分块并集',str(q['area'])+' m²'),
        ('通明殿障碍与六列',f'每向 {len(q["hall_poses"])} 姿态。'+ '，'.join(k+' '+f'{v[0]:.3f} m' for k,v in q['hall'].items())),
        ('蛟龙山西段',f'平距 {q["haul"]:.3f} m。'+ '，'.join(k+' '+f'{v[0]:.3f} m' for k,v in q['north'].items())),
        ('瑶池场内回转',f'{len(q["turn"])} 姿态，最小保守余量 {q["turn_gap"][0]:.3f} m'),
        ('云门折角 / 阶梯',f'内角无直视余深 {q["portal"][0]:.2f} m，共 {q["portal"][1]} 级。上层宫界与瑶池宫、西渡平面净距各 {q["portal"][2]:.3f}、{q["portal"][3]:.3f} m'),
        ('雷府出勤','，'.join(k+f' {v:.1f} m' for k,v in q['duty'].items())),
        ('玄坛正署出巡','，'.join((w.lm[k]['name'] if k in w.lm else k)+f' {v:.0f} m' for k,v in q['trade'].items())),
        ('输入版次',w.d['contract_version']+' · JSON SHA-256 '+code(digest))]
    routes=table(['复核路径','实测折线长 m','适用范围'],[
        [k,f'{length:.1f}',description] for (k,length),description in zip(q['network'].items(),[
        '交马坪至监北门，不穿营','东南入洞至端门外接点','云门到北埠，含横渡，不计等船','文昌西门外至西渡南岸，含横渡',
        '天厨南缘至小庖厨东侧','文昌西门至太微北门外','西磴上岔至岭内十字','朝天桥南引至建木接枝'])])
    d['results']=table(['检项','结果'],verified)+'\n\n'+routes+'\n\n'+table(['反例','必须命中的断言','实测'],[
        [k,code(v),'已拒绝'] for k,v in q['negatives']])
    titles={'gate':'门','building':'建筑','site':'新址','wall':'墙屏','tower':'楼','terrain':'地形',
            'precinct':'范围','court':'场坪','work':'构筑','bridge':'桥','ferry':'渡'}
    parts=[]
    for k,zone in w.zones.items():
        parts.append('### '+k+'　'+zone['name'])
        parts.append(table(['ID','名称 / 类别','世界 XYZ cm','L × W × H m','SubLevel','母本','FadeGroup','人物及职务锚点'],[
            [code(ref),v['name']+' · '+titles[v['kind']],xyz(v['world_cm']),' × '.join(map(num,v['size_m'])),
             code(v['sublevel']),v['arch_style'],code(v['fade_group']),'、'.join(v['people']) or '—']
            for ref,v in w.lm.items() if v['zone']==k]))
    d['landmarks']='\n\n'.join(parts)
    return d


def update_spec(w,digest):
    doc=SPEC.read_text('utf-8-sig')
    require(doc.count('![天宫世界 UE5 总控与坐标分区图](天宫UE5总控与坐标分区图.svg)')==1,'EMBED','主图缺失')
    for name,body in make_tables(w,digest).items():
        begin=f'<!-- TG:{name}:begin -->'
        end=f'<!-- TG:{name}:end -->'
        require(doc.count(begin)==doc.count(end)==1,'SECTION_TAG',name)
        a,remain=doc.split(begin)
        _,b=remain.split(end)
        doc=a+begin+'\n\n'+body+'\n\n'+end+b
    return doc


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='只校验，不写入')
    parser.add_argument('--edge', action='store_true', help='用 Microsoft Edge 无头渲染并检查所有文字')
    parser.add_argument('--objects', nargs='+', type=Path, help='额外校验阶段 2 片区清册，跨文件查重')
    args=parser.parse_args()
    raw=SOURCE.read_text('utf-8-sig')
    digest=hashlib.sha256(raw.encode('utf-8')).hexdigest()
    w=World(json.loads(raw,object_pairs_hook=unique))
    validate(w)
    negatives(w)
    if args.objects:
        rows=[]
        for f in args.objects:
            part=json.loads(f.read_text('utf-8-sig'),object_pairs_hook=unique)
            require(isinstance(part,list) and part,'ARRAY',f)
            rows.extend(part)
        check_objects(w,rows)
        print('PASS 清册',len(rows))
    svg=render(w,digest)
    doc=update_spec(w,digest)
    for label,value in summary_rows(w):
        print('PASS',label,value)
    for key in ('hall','north'):
        print('PASS',key,' '.join(f'{name} ≥ {data[0]:.3f} m' for name,data in w.out[key].items()))
    print('PASS XML',ATLAS.name,'输入版本',digest[:12])
    expected={ATLAS:svg,SPEC:doc}
    if args.check:
        for file,text in expected.items():
            require(file.is_file() and file.read_text('utf-8-sig')==text,'DRIFT',str(file))
        print('PASS 总图与放样表同源，无漂移')
    if args.edge:
        res=edge(svg)
        print(f"PASS Edge {res['width']}×{res['height']}  texts={res['texts']}  segments={res['segments']}  "
              f"clips={res['clips']}  overlaps={res['overlaps']}  lines={res['lines']}  empty={res['empty']}  PNG 已清理")
    if not args.check:
        for file,text in expected.items():
            if not file.is_file() or file.read_text('utf-8-sig')!=text:
                file.write_bytes(text.encode('utf-8'))
                print('已生成',file.relative_to(ROOT))


if __name__=='__main__':
    main()
