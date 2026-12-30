#!/usr/bin/env python3
"""K8 • TG-B 施工放样、成图及验收。仅需 Python 3 标准库和仓内一期只读几何库。

无参数重建本区清册、五图和手册。--check 只读比对，--edge 实测本机 Edge。
图上及清册中的单件以同一个 Part 为准。父基点用厘米，建模用米，出件用整数毫米。
旧通行脚本有顶层写文件操作，只读其 AST。临时浏览器文件全部随临时目录销毁。
"""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import html
import itertools
import json
import math
import re
import struct
import sys
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from dataclasses import dataclass
from math import ceil, cos, floor, hypot, pi, sin
from pathlib import Path

TECH = Path(__file__).resolve().parent
ROOT = TECH.parent
# 总控有 __main__ 保护。只复用它的数值工具、校验函数和 Edge 启动器，禁止生成旁区缓存。
sys.path.insert(0, str(TECH))
_old = sys.dont_write_bytecode
try:
    sys.dont_write_bytecode = True
    import 天宫总控校验 as ctl
finally:
    sys.dont_write_bytecode = _old
    sys.path.pop(0)

require, Invalid, mm = ctl.require, ctl.Invalid, ctl.scaled
num, pairs = ctl.num, ctl.segments
ZONE, LEVEL = 'TG-B', 'L_TG_TaiWei'
SOURCE = TECH / '天宫UE5放样坐标.json'
ATLAS = ROOT / '天宫舆图/TG-B'
BOOK = ROOT / '天宫舆图/TG-B建筑施工说明与物件清册.md'
LISTING = TECH / '天宫施工物件清册_TG-B.json'
raw = SOURCE.read_text(encoding='utf-8-sig')
DIGEST = hashlib.sha256(raw.encode()).hexdigest()
D = json.loads(raw, object_pairs_hook=ctl.unique)
W = ctl.World(D)
B = {k[2:]: v for k, v in W.lm.items() if v['zone'] == ZONE}
PORTS = {k: v for k, v in W.ports.items() if any(e['sublevel'] == LEVEL for e in v['ends'])}
TILES = W.levels[LEVEL]['rects_xy_m']
H = D['legacy']['hall']
V = D['vehicle']
TJ, CT, NAV = D['bridges']['TJ'], D['bridges']['CT'], D['navigation']
PT = W.pt
CAR = V['rear_m'], V['front_m'], V['width_m']/2
R, STEP = V['turn_radius_m'], V['step_m']
FORMATION = (3, 3, 2.1)
SIDE = ((-1, '西'), (1, '东'))
NS = ((-1, '北'), (1, '南'))
SHEETS = {
    1: '太微垣、三台、北斗七台、九天应元府与天津、朝天两桥 · 总平面及纵剖面',
    2: '凌霄殿与凌霄月台 · 重檐庑殿',
    3: '通明殿、端门、内屏与殿外朝庭 · 七间穿堂',
    4: '殿后诸署、七营与垣外礼制建筑',
    5: '九天应元府 · 闻仲雷部本府',
}
SERIES = {
    1: 'TOP MID LOW INBR OUTBR HUBEN DRILL DIP1 DIP2 DIP3 DIP4 DIP5 DIP6 DIP7 NG WYIN EYIN WHUA EHUA WYANG EYANG TJ CT',
    2: 'LING DAIS',
    3: 'TONG SCREEN DUAN COURT WWU EWU WLAW ELAW WYE EYE',
    4: 'REAR CAMPW CAMPE ARCH LANG WATCH WOFF EOFF GUARD COUNCIL WAIT GUEST MING OBS',
    5: 'LEI',
}
SHEET = {k: i for i, group in SERIES.items() for k in group.split()}
require(SHEET.keys() == B.keys() and len(B) == 50, 'TG_B', '本区地标集有变')
require(set(PORTS) == set('I01 I02 I03 I04 I10 I11 I12 I13 I15 I16 I17 I41 I42 I43 I45 I48 I51 I54 H02 H03 H04 H05 H07'.split()),
        'B_PORTS', '本区接口集有变')


def origin(b):
    return PT('B_'+b)


def size(b):
    return B[b]['size_m']


def box(x, y, w, d):
    return (x-w/2, y-d/2, x+w/2, y+d/2)


def translate(t, x, y):
    return t[0]+x, t[1]+y, t[2]+x, t[3]+y


def val(i, unit):
    return i//unit if i % unit == 0 else i/unit


def quant(x):
    # 接受二进制浮点运算的尾差，不把亚毫米坐标默默截为整毫米。
    k = round(1000*x)
    require(abs(1000*x-k) < 1e-6, 'MM', x)
    return k


def joinxyz(vec, sep=' / '):
    return sep.join(map(num, vec))


@dataclass
class Part:
    b: str
    kind: str
    row: dict
    param: object = None

    @property
    def id(self):
        return self.row['id']

    @property
    def name(self):
        return self.row['name']

    @property
    def xyz(self):
        return self.row['local_m']

    @property
    def wh(self):
        a, b, _ = self.row['size_mm']
        return (b/1000, a/1000) if self.row['yaw_deg'] % 180 else (a/1000, b/1000)

    @property
    def height(self):
        return self.row['size_mm'][2]/1000

    @property
    def rect(self):
        return box(*self.xyz[:2], *self.wh)

    def at(self, parent=None):
        if parent == self.b:
            return self.rect
        x, y, _ = origin(self.b)
        a, b, _ = origin(parent) if parent else (0, 0, 0)
        return translate(self.rect, x-a, y-b)


PARTS = defaultdict(list)
COUNTS = Counter()
TESTS = {}
STATUS = {}
# 每种几何的默认材质、镜头、组别、工序。门、坎、柱、础、座等各给独立实例。
STONE, WOOD, GILT, TILE = '白麻石细凿', '朱漆楠木', '鎏金青铜', '青灰筒瓦'
DEFAULTS = {
    'roof': (TILE, 'RoofShadow', 'ROOF', '出檐投影外限，脊瓦与檐饰同切，留投影代理'),
    'wall': ('朱垩夯土', 'VisionBlocker', 'WALL', '墙顶封实 Top Cap，承重及视线不随切顶撤除'),
    'cap': ('黛青石', 'Solid', 'WALL', '顶封实心压条，转角对缝'),
    'rail': (STONE, 'Cutout', 'RAIL', '端头接望柱，近景局部淡化，实体保留'),
    'door': (WOOD, 'VisionBlocker', 'DOOR', '双扇闭合位，开关同步视线及导航'),
    'liftbar': ('榆木包铜', 'VisionBlocker', 'GATE', '升起断行，沉入地槽后上沿贴合路面纵坡'),
    'sliding': (WOOD, 'VisionBlocker', 'DOOR', '移扇入侧槽，关闭时断导航及视线'),
    'window': ('深栗木直棂', 'Cutout', 'WALL', '窗槛以上直棂，窗下槛墙，窗头接过梁'),
    'plinth': (STONE, 'Solid', 'BASE', '覆莲柱础，木柱坐顶，不侵净道'),
    'column': (WOOD, 'Cutout', 'POST', '柱脚收在础上，柱头承栌斗，近景局部透视'),
    'pave': ('青砖海墁', 'Solid', 'FLOOR', '以顶面交接，承重面不做局部抠洞'),
    'zone': ('嵌石分缝', 'Open', 'YARD', '平嵌齐地，保留通行'),
    'step': (STONE, 'Solid', 'STAIR', '上下平台收口，踏步与导航同坡，边口防滑'),
    'seat': ('金漆乌木', 'Cutout', 'PROPS', '靠背朝北，弧围落足，席前留净道'),
    'desk': ('髹黑榆木', 'Cutout', 'PROPS', '卷沿束腰，桌脚收进面边，前缘可近用'),
    'shelf': ('栗木包铜', 'Cutout', 'PROPS', '实深含背板，分格抽取，留正面开取区'),
    'marker': ('细錾青石', 'Open', 'INLAY', '刻字朝南，齐地嵌入，不设阻行碰撞'),
    'stele': ('乌青石嵌铜', 'Cutout', 'PROPS', '束腰碑趺，铭面朝列队侧'),
    'banner': ('朱纛织金', 'Cutout', 'BANNER', '八棱石座、立竿与收边幡幅合量，不外飘入道'),
    'rack': ('乌木铜箍', 'Cutout', 'PROPS', '下足双撑，挂槽朝使用面'),
    'drum': ('铜钉漆木蒙皮', 'Cutout', 'PROPS', '鼓腔水平，双耳立架与槌座合量'),
    'bell': (GILT, 'Cutout', 'PROPS', '穿耳悬于横枋，含撞槌静止限界'),
    'bench': ('素面榉木', 'Cutout', 'PROPS', '靠墙安置，座面圆边'),
    'altar': ('汉白玉嵌铜', 'Solid', 'BASE', '须弥座逐层内收，外沿不倒悬'),
    'platform': (STONE, 'Solid', 'BASE', '台明包边，踏道另计'),
    'tent': ('朱漆松木', 'Cutout', 'LODGE', '开敞前廊，双坡瓦面单切，侧背屏风封口'),
    'pontoon': ('桐油榆木铜箍', 'Solid', 'DECK', '桥面标高用顶面，端耳收于段内'),
    'bridge': ('青石券砌', 'Solid', 'DECK', '行走面与拱腹分形碰撞，禁止整盒封孔'),
}
FURNISH = set('seat desk shelf stele banner rack drum bell bench altar crane ding whip sand armillary tea screen seal flag'.split())


def add(b, kind, name, x, y, z, l, w, h, *, yaw=0, mat='', rule='', group='', note='', unit='', param=None):
    base = B[b]
    xyz = [quant(v) for v in (x, y, z)]
    dims = [quant(v) for v in (l, w, h)]
    require(min(dims) > 0 and yaw in (0, 90, 180, 270), 'PART', (b, name, dims, yaw))
    mw = [mm(u, 10)+v for u, v in zip(base['world_cm'], xyz)]
    code = b+('_'+unit if unit else '')
    COUNTS[code] += 1
    material, camera, layer, use = DEFAULTS.get(kind, (GILT, 'Cutout', 'PROPS', '按详图外轮廓放样，活动区另留'))
    suffix = group or ('01_'+(unit+'_' if unit else '')+layer)
    row = dict(id=f'TG-B-{code}-{COUNTS[code]:04d}', name=name, zone=ZONE, sheet=f'TG-B-{SHEET[b]:03d}',
               sublevel=base['sublevel'], building='B_'+b, world_cm=[val(i, 10) for i in mw],
               local_m=[val(i, 1000) for i in xyz], size_mm=dims, yaw_deg=yaw,
               fade_group=base['fade_group']+'_'+suffix, camera_rule=rule or camera,
               material_group=mat or material, arch_style=base['arch_style'], note=note or use)
    obj = Part(b, kind, row, param)
    PARTS[b].append(obj)
    return obj


def allparts():
    return [p for b in SHEET for p in PARTS[b]]


def find(b, name):
    hits = [p for p in PARTS[b] if p.name == name]
    require(len(hits) == 1, 'PART_LOOKUP', (b, name))
    return hits[0]


def column(b, x, y, base, top, dia=.6, foot=1, riser=.24, name='檐柱', unit=''):
    add(b, 'plinth', name+'覆莲柱础', x, y, base, foot, foot, riser, unit=unit)
    add(b, 'column', name, x, y, base+riser, dia, dia, top-base-riser, unit=unit,
        mat='丹漆描金楠木' if '金柱' in name else WOOD)


def stairs(b, name, x, y, z, breadth, n, rise=.15, run=.35, up='N', unit=''):
    # 俯视从北起顺时针，局部 X 为梯宽，局部 Y 为水平投影长。
    return add(b, 'step', name, x, y, z, breadth, n*run, n*rise, yaw='NESW'.index(up)*90,
               param=(n, up), unit=unit,
               note=f'向{dict(N="北", E="东", S="南", W="西")[up]}上 {n} 级，踢 {quant(rise)}、踏 {quant(run)} mm，顶面 Z {num(origin(b)[2]+z+n*rise)} m')


def wall(b, name, a, c, axis, z, height, thickness=.4, vertical=False, unit='', **kwargs):
    require(c > a, 'WALL', (name, a, c))
    x, y = (axis, (a+c)/2) if vertical else ((a+c)/2, axis)
    return add(b, 'wall', name, x, y, z, c-a, thickness, height, yaw=90 if vertical else 0, unit=unit, **kwargs)


def facade(b, name, start, end, axis, z, height, holes=(), vertical=False, t=.4, unit=''):
    """从一维实墙逐段扣出真实洞口。门扇符号与净口皆从这一组洞口生成。"""
    last = start
    for pos, width, kind, title, high, direction in sorted(holes):
        a, c = pos-width/2, pos+width/2
        require(a >= last and c <= end and high <= height, 'OPENING', (b, title, a, c, last))
        if a > last:
            wall(b, name, last, a, axis, z, height, t, vertical, unit)
        x, y = (axis, pos) if vertical else (pos, axis)
        angle = 90 if vertical else 0
        if kind == 'window':
            wall(b, title+'槛墙', a, c, axis, z, 1.1, t, vertical, unit)
            add(b, kind, title, x, y, z+1.1, width, .16, high-1.1, yaw=angle, unit=unit)
        else:
            add(b, kind, title, x, y, z, width, .16, high, param=direction, yaw=angle, unit=unit)
        if height > high:
            add(b, 'cap', title+'过梁', x, y, z+high, width, t, height-high, yaw=angle, unit=unit,
                mat=WOOD, note='洞口净空以上至墙顶，梁头与柱枋榫接')
        last = c
    if end > last:
        wall(b, name, last, end, axis, z, height, t, vertical, unit)


def door(x, width, label, rise=4.2, swing=0):
    return x, width, 'door' if swing else 'sliding', label, rise, swing


def window(x, w, label='直棂明窗'):
    return x, w, 'window', label, 3.8, 0


def roof(b, name, x, y, l, w, cut, top, unit='', note='', group=''):
    return add(b, 'roof', name, x, y, cut, l, w, top-cut, unit=unit, note=note, group=group)


def podium(b, l=None, w=None, z=0, depth=.35, name='台明面层'):
    return add(b, 'pave', name, 0, 0, z-depth, l or size(b)[0], w or size(b)[1], depth)


# ----- 01  道路附属、两座干流桥与北梁 -----
DIP_NAMES = ('贪狼', '巨门', '禄存', '文曲', '廉贞', '武曲', '破军')
DIP_USE = ('军纪点验案', '本命生籍总册案', '禄籍对勘案', '斗柄指时仪', '军法案', '军仓核粮案', '兵戈陈架')
NORTH_STOPS = {'东路': (612, -648), '北门': (600, -636), '西路': (588, -648), '山梁': (600, -660)}


def region_parts():
    for b in ('TOP', 'MID', 'LOW'):
        podium(b, depth=.24, name=B[b]['name']+'台面放样层').row.update(
            note='天然台地轮廓，车道按纵坡独立切边，下台东缘末 2 m 依坡收头')
        add(b, 'stele', B[b]['name']+'指路碣', -16, -7, 0, 1.12, .56, 2.2, note='向道书台名，退至车道有效边外')
    for b, crossing in [('INBR', 'IN_BR'), ('OUTBR', 'OUT_BR')]:
        l, w, _ = size(b)
        t = D['hydraulic_crossings']['TIERS/'+crossing][0]
        add(b, 'bridge', B[b]['name']+'单跨梁', 0, 0, -t, l, w, t, mat='石梁包面',
            note='两端支承，顺水带不设墩，顶面接三台道')
        for side, n in NS:
            add(b, 'rail', n+'侧望柱石栏', 0, side*(w/2-.25), 0, l, .5, 1.1)
    for b in ['WYANG', 'EYANG']:
        add(b, 'wall', B[b]['name'], 0, 0, 0, *size(b), note='两端咬合垣身，全高连续，禁洞、禁门、禁导航链接')
    for b in ['NG', 'WHUA', 'EHUA', 'WYIN', 'EYIN', 'WYE', 'EYE']:
        l, w, h = size(b)
        axis = b.endswith(('YIN', 'HUA'))
        gap = 8 if b == 'NG' else 6 if not b.endswith('YE') else 5
        high = 7 if b == 'NG' else 6.5 if axis else 5
        face, depth = (w, l) if axis else (l, w)
        for s, n in (NS if axis else SIDE):
            v = s*(face+gap)/4
            add(b, 'wall', n+'门墩', 0 if axis else v, v if axis else 0, 0,
                (face-gap)/2, depth, high, yaw=90 if axis else 0, mat='包砖夯土')
        # 太阴门按垣外扇面放样，扇厚全收在轴内。东门面 752.000 至雷府 797.000 净距 45 m。
        offset = {'EYIN':-.09,'WYIN':.09}.get(b,0)
        add(b, 'sliding', B[b]['name']+'双扇横闩', offset, 0, 0, gap, .18, high, yaw=90 if axis else 0,
            param=-1 if b.startswith('E') and axis else 1,
            note=('扇外脸贴垣轴，扇厚 180 向内。' if offset else '')+'扇入门墩侧凹槽，横闩抽离，洞净宽 '+num(gap)+' m')
        roof(b, '门楼重檐' if h > 13 else '门楼庑顶', 0, 0, l, w, high, h)

    for k in range(1, 8):
        b = 'DIP'+str(k)
        podium(b)
        purpose = DIP_USE[k-1]
        name = B[b]['name']+DIP_NAMES[k-1]
        facade(b, name+'背墙', -12, 12, -9, 0, 5.6, [window(-6, 4), window(6, 4)])
        for s, n in SIDE:
            wall(b, n+'山墙', -9, 9, s*12, 0, 5.6, .42, True)
            for y in (-11.5, 11.5):
                for x in (4, 14):
                    column(b, s*x, y, 0, 5.6)
        facade(b, name+'正墙', -12, 12, 9, 0, 5.6, [door(0, 5, '南门'), window(-7, 3), window(7, 3)])
        if k == 4:
            add(b, 'armillary', purpose, 0, -3, 0, 3.2, 3.2, 3.8, note='斗柄定时标盘，区别灵台观天浑仪')
        else:
            add(b, 'rack' if k == 7 else 'desk', purpose, 0, -3, 0, 4.2, 1.22, 2.6 if k == 7 else .91)
        roof(b, name+'重檐', 0, 0, 34, 31, 5.6, 14)
    add('DRILL', 'zone', '北斗校场场界嵌边', 0, 0, -.06, 92, 70, .06,
        note='南中留六米宽上坡切口，顺 CAMP 至场心收平')
    for side, n in SIDE:
        add('DRILL', 'banner', '校场'+n+'纛', side*42, -30, 0, .98, .98, 5.2)
        add('DRILL', 'rack', n+'侧演武架', side*43, 6, 0, 6, 1.1, 2.5, yaw=90)
    add('DRILL', 'platform', '李靖点将台', 0, -29, 0, 16, 8, .75)
    stairs('DRILL', '点将台南阶', 0, -24.125, 0, 6, 5)
    add('HUBEN', 'tent', '虎贲骑官值舍', -13, -7, 0, 12, 20, 5.6, note='沿三台道西侧退让，东面出骑')
    roof('HUBEN', '值舍坡顶', -13, -7, 14, 22, 5.6, 13)
    add('HUBEN', 'rack', '换缰架', 13, 10, 0, 6, .65, 1.48, yaw=90)
    add('HUBEN', 'desk', '骑官点验案', -13, -10, 0, 3.1, .96, .9)
    add('HUBEN', 'banner', '虎贲军纛', -16, 14, 0, 1.4, 1.4, 5.4)
    for title, (x, y) in NORTH_STOPS.items():
        add('NG', 'marker', title+'候行横石', x-origin('NG')[0], y-origin('NG')[1], -.08,
            5 if title in ('山梁', '北门') else 7, .24, .08, yaw=0 if x == origin('NG')[0] else 90,
            note='门外 I42 停线嵌地，南北军列与东西牧马分相放行')

    span = TJ['module_length_m']
    for j in range(1, TJ['pontoons']+1):
        y = (j-5)*span
        group = '01_P'+str(j)
        state = ('解扣先向东平移再向岸收至 '+str(BERTH[j])+' m' if j in TJ['removed'] else '开桥时系岸留置')
        add('TJ', 'pontoon', f'天津第{j}段浮排', 0, y, -2, TJ['width_m'], span, 2, group=group,
            note=state+'，常水顶面 Z 0，升汛随水上浮')
        for s, title in SIDE:
            add('TJ', 'pontoon', f'第{j}段{title}舷浮箱', s*2.6, y, -TJ['freeboard_m']-TJ['pontoon_draft_m'],
                2.4, span-.2, TJ['freeboard_m']+TJ['pontoon_draft_m']-2, group=group, note='排下浮箱，验吃水到底，不另叠桥面')
            add('TJ', 'rail', f'第{j}段{title}舷可卸护缘', s*4.25, y, 0, TJ['edge_m'], span, 1.05, group=group,
                mat='榆木麻索', note='随排起卸，桥断先闭陆闸')
    for s, n in NS:
        add('TJ', 'bridge', n+'岸铰接板', 0, s*(27+TJ['gangway_m']/2), -.36,
            TJ['width_m'], TJ['gangway_m'], .36, mat=WOOD, note='岸端固定，排端升降，限坡 6%')
        for hand, side in SIDE:
            add('TJ', 'rail', n+'岸接板'+side+'护缘', hand*4.25, s*35, 0, TJ['edge_m'], TJ['gangway_m'], 1.45,
                note='护缘净高 1050，底随铰板，按常水至汛水合包络留位')
        grade = .02 if s < 0 else 0
        add('TJ', 'liftbar', n+'岸横闸', 0, s*43.4, grade, 9, .2, 1.26,
            note='升闸封行。闸板下沉 1260 收平，闸顶依路面铣坡，北岸轴两侧高差各 5 mm，铰板不入槽')
        add('TJ', 'pave', n+'岸横闸地槽', 0, s*43.4, grade-1.4, 9, .28, 1.4,
            note='掏槽收板，底部留 140，槽口两边各留 40，盖缝随横闸联动，禁用整盒封槽',group='01_GATE')
    # 阶脚转台与 KING 共坡，北缘 +0.200 正接首踢。上端到坡顶前仅作平行，避免在半坡相接。
    x, width = TJ['steps_x_m'], TJ['steps_width_m']
    add('TJ', 'pave', '北岸阶脚转台', -8.25, -45.5, -.3, 7.5, 3, .5,
        note='西接独立阶，东接御道。南边顶 +0.050，北边顶 +0.200，沿 Y 向北升 5%，面层实厚 350')
    stairs('TJ', '北岸独立石阶', x, -51.375, .2, width, 25, .152, .35)
    add('TJ', 'pave', '北岸阶顶平道', x, -89.375, 3.65, width, 67.25, .35, note='接阶顶 +4.000，至 Y −123 折东回御道')
    add('TJ', 'pave', '北岸阶顶转台', -8.25, -124.5, 3.65, 7.5, 3, .35, note='向东接御道 +4.000，转台开口宽 3000')
    for hand, side in SIDE:
        u = x+hand*(width/2+.2)
        add('TJ', 'rail', '北岸石阶'+side+'栏', u, -51.375, .2, .4, 8.75, 4.85,
            note='阶外临空设栏，顺步线另升 1050，不扣 4000 人行带')
        add('TJ', 'rail', '北岸平道'+side+'栏', u, -89.375, 4, .4, 67.25, 1.05,
            note='落在平道外沿挑石，保持人行净宽，转台端收头')

    add('CT', 'bridge', '朝天桥抛物线石拱', 0, 0, -5.2, *size('CT'),
        note='Z 以桥冠为父基点。拱腹 z=2−y²/144，拱脚 −2。包络盒禁作实体碰撞')
    for s, n in NS:
        add('CT','wall',n+'拱座水下基脚',0,s*(CT['clear_span_m']/2+1),W.nodes['CT']['bed_m']-origin('CT')[2],
            10,2,soffit(24)-W.nodes['CT']['bed_m'],mat='青石券砌',rule='Solid',group='01_BASE',
            note='内皮离航轴 24000，外皮 26000，床面落脚，拱脚 −2.000 m')
    for s, n in SIDE:
        add('CT', 'rail', n+'侧石栏随坡放样', s*(CT['width_m']-CT['edge_m'])/2, 0, -3.2, CT['edge_m'], 160, 4.3,
            note='随七个桥面坡折点，官式低栏高 1100 mm，清册为全段投影包络')


# ----- 02  凌霄前殿 -----
LX = [-50, -44, -36, -28, -20, -12, -6, 6, 12, 20, 28, 36, 44, 50]
LY = [-32, -26, -18, -10, -3, 3, 10, 18, 26, 32]
EMPERORS = [('中央黄帝含枢纽', 0, -17, '黄'), ('东方苍帝灵威仰', 7, -17, '青'),
            ('南方赤帝赤熛怒', 0, -12, '朱'), ('西方白帝白招拒', -7, -17, '白'),
            ('北方黑帝叶光纪', 0, -22, '玄')]


def ling_parts():
    podium('LING', depth=3)
    for x in LX:
        for y in LY:
            outer = abs(x) == 50 or abs(y) == 32
            perimeter = (abs(x) == 44 and abs(y) <= 26) or (abs(y) == 26 and abs(x) <= 44)
            frame = (abs(x) in (12, 28) and abs(y) <= 18) or (abs(y) == 18 and 12 <= abs(x) <= 28)
            if outer:
                column('LING', x, y, 0, B['LING']['clear_m'], .68, 1.12, .28)
            elif perimeter:
                column('LING', x, y, 0, 6, .76, 1.2, .28, '围身柱')
            elif frame:
                column('LING', x, y, 0, 6, .88, 1.4, .32, '内槽金柱')
    for s, n in NS:
        cuts = [door(0, 8, n+'中门', 5.4, -1 if s > 0 else 0)]
        for d, text in SIDE:
            cuts.append(door(24*d, 4.8, text+'次门'+n, 4.8))
            cuts.extend(window(x*d, 3.6, n+'檐直棂窗') for x in (9, 16, 32, 40))
        facade('LING', n+'面槛墙', -44, 44, 26*s, 0, 6, cuts, t=.6)
    for s, n in SIDE:
        holes = [door(0, 4.2, n+'廊门', 4.6)]
        holes.extend(window(y, 3.6, n+'山面直棂窗') for y in [-22, -14, -6.5, 6.5, 14, 22])
        facade('LING', n+'山墙', -26, 26, s*44, 0, 6, holes, True, .6)
    roof('LING', '凌霄殿重檐庑殿顶', 0, 0, 106, 70, 5.6, 24,
         note='外廊梁下 +5.60，内槽梁下 +6.00，金柱间挑空。瓦当、斗栱同组切顶保影')
    add('LING', 'platform', '玉帝御座须弥台', 0, -6.2, 0, 10, 6, .6)
    stairs('LING', '御座前四阶', 0, -2.5, 0, 5.6, 4)
    add('LING', 'seat', '凌霄玉帝御座', 0, -7.3, .6, 4.4, 2.2, 3.6, mat='赤金透雕云龙紫檀',
        note='常朝主座，双龙围屏，踏座与靠背合量，独立于五方礼座')
    add('LING', 'desk', '玉帝御前台案', 0, -4.55, .6, 5.2, 1.36, .98, mat='金边朱漆楠木')
    for name, x, y, colour in EMPERORS:
        add('LING', 'seat', name+'礼座', x, y, 0, 3.2, 2.2, 2.45, mat=colour+'漆鎏金云纹',
            note='五方应时临礼，座次依本作方位，区别紫微内座')
    for label, locs in [
            ('三公', [(x, 12) for x in (16, 20, 24)]),
            ('九卿', [(x, y) for y in (-12, -8, -4) for x in (16, 20, 24)]),
            ('内五诸侯', [(-9.5, y) for y in (-8, -4, 0, 4, 8)])]:
        for i, (x, y) in enumerate(locs, 1):
            add('LING', 'marker', label+f'班位标石 {i:02}', x, y, -.08, 1.65, .96, .08)
    for s, n in SIDE:
        add('LING', 'crane', n+'阶衔云铜鹤', s*7, -4, 0, 1.6, 2.3, 3.15, yaw=180 if s < 0 else 0,
            mat='错银青铜', note='云足收拢，鹤颈与尾羽按俯视投影放样')
        add('LING', 'ding', n+'列三足宝鼎', s*8, 15, 0, 2.66, 2.25, 2.6, note='含双耳与三足，设在中道两侧')
        for j, y in enumerate((-14, 0, 14), 1):
            add('LING', 'banner', n+f'序礼仪幡幢 {j}', s*32, y, 0, 1.24, 1.24, 5.2)
    podium('DAIS', depth=3, name='凌霄月台石面与包台')
    add('DAIS', 'pave', '月台北接殿阶过板', 0, -13, -.48, 24, 2, .48, note='月台北沿与殿面同高，中隔 2 m，铺板实接')
    for s, n in SIDE:
        stairs('DAIS', n+'御阶', s*6, 15.5, -3, 8, 20)
        add('DAIS', 'rail', n+'翼南石栏', s*27.5, 11.75, 0, 35, .5, 1.1)
        add('DAIS', 'rail', n+'沿勾栏', s*44.75, 0, 0, .5, 23, 1.1)
        add('DAIS', 'rail', n+'翼北石栏', s*28.5, -11.75, 0, 33, .5, 1.1)
        for y in (-8, 8):
            add('DAIS', 'banner', n+('北' if y < 0 else '南')+'月台仪幢', s*36, y, 0, 1.45, 1.45, 5.4)
    add('DAIS', 'slope', '云龙丹陛', 0, 15.5, -3, 4, 7, 3, mat='浅浮雕汉白玉', rule='Solid', group='01_STAIR',
        note='中央斜面与两侧御阶齐升 3000 mm，不用作车道')


# ----- 03  七间穿堂与偏西的四扇内屏 -----
TX = [-27, -18, -9, -4.2, 4.2, 9, 18, 27]
TY = [-9, 0, 9]
ANGLES = (-13.3, -10.7)
BANDS = {'西坪': (-26, 14, -6, 32), '东坪': (16, 14, 26.5, 32)}
PARK = (0, 19.5, pi/2)


def tong_parts():
    b = 'TONG'
    add(b, 'pave', '平穿御道', 0, 0, -.24, 8.4, 20, .24, note='中道 0% 纵坡，全程齐平，开殿先撤木槛')
    for s, n in SIDE:
        add(b, 'platform', n+'翼台基', s*18.5, 0, 0, 19, 20, .9, note='南北踏道与侧阶嵌入基沿，顶面 +0.90')
        add(b, 'platform', n+'次间砖台', 6.6*s, 0, 0, 4.8, 18, .3)
        for sign, face in NS:
            holes = [door(s*18.5, 2.6, n+face+'便门', 3.8), window(s*23.4, 3.2), window(s*12.8, 3.2)]
            facade(b, n+face+'檐墙', min(s*27, s*9), max(s*27, s*9), 9*sign, .9, 6, holes, t=.36)
            stairs(b, n+face+'六阶', s*18.5, sign*10.05, 0, 8, 6, up='N' if sign > 0 else 'S')
            add(b, 'wall', face+'中门'+n+'垛', 3.7*s, 8.4*sign, 0, 1, 1.2, 6)
            # 门轴在 |y|=8.2，后 0.4 m 入垛侧槽，露扇长 2.8，开到 |y|=5.0。
            add(b, 'leaf', face+'中门'+n+'开扇', s*(H['raw_m']-H['leaf_m'])/2, 6.6*sign, 0,
                H['raw_m']/2, H['leaf_m'], H['hall_clear_m'], yaw=90, param=(s, -sign),
                group='01_DOOR', rule='VisionBlocker', mat='朱漆金钉柏木',
                note='90° 开位，轴在 |y|=8.20，扇根入垛 400，露长 2800，厚含轴 250 mm')
            for x in (26.5, 9, 4.62):
                column(b, x*s, 8.4*sign, .9 if x >= 9 else .3, 6.9 if x >= 9 else 6, .56, .8, .2)
            for x in (16.65, 20.35):
                column(b, s*x, sign*8.4, .9, 6.9, .56, .8, .2, '便门抱框柱')
        # 旧图以 ±18 表示轴号；跨洞抬梁，正中不落柱。
        for x in (26.5, 16, 20):
            column(b, s*x, 0, .9, 6.9, .52, .74, .2, '值房柱')
        facade(b, n+'值房隔墙', min(s*27, s*9), max(s*27, s*9), 0, .9, 6,
               [door(s*18, 3, n+'值房内门', 3.8)], t=.28)
        facade(b, n+'前厅外墙', -9, 9, s*27, .9, 6,
               [door(4.5, 2.6, n+'侧便门', 3.8), window(-4.5, 4)], True, .36)
        facade(b, n+'次间侧隔墙', -9, 9, 9*s, .9, 6,
               [door(-1.6, 2.4, n+'值房联门', 3.8)], True, .28)
        stairs(b, n+'前厅侧阶', 28.05*s, 4.5, 0, 4, 6, up='W' if s > 0 else 'E')
        stairs(b, n+'次间内木阶', 8.3*s, -1.6, .3, 2.4, 4, up='E' if s > 0 else 'W').row['material_group'] = '耐磨硬木'
        stairs(b, n+'执殿落道阶', 4.55*s, .9, 0, 2.4, 2, up='E' if s > 0 else 'W')
        add(b, 'rack', n+'值执殿灵官兵器架', s*6.65, -7.18, .3, 2.86, .8, 2.45,
            note='金鞭兵械朝次间内侧取用，轮值灵官当值')
        add(b, 'bell', n+'值雷府急传符铃', s*7.85, -4.6, .3, .84, .84, 2.12,
            note='北半执殿位，悬铃与令符同架')
        add(b, 'bell' if s < 0 else 'drum', '传宣钟' if s < 0 else '传宣鼓', s*6.6, 5.8, .3, 2.6, 2.05, 3.6)
        for x, person in zip((23, 13), ('张道陵', '许逊') if s < 0 else ('葛玄', '丘弘济')):
            add(b, 'desk', person+n+'值房公案', s*x, -4.5, .9, 3.45, 1.14, .88)
            add(b, 'seat', person+'值椅', s*x, -5.95, .9, 1.04, .88, 1.24)
        add(b, 'shelf', n+'值房收牍柜', 25.95*s, -4.7, .9, 4.4, .55, 2.26, yaw=90)
        # 南庑实际在 |x|46.5，旧局部图 |x|28 处是折回的短角墙。连续咬合至纵墙。
        wall(b, n+'角门南颊', ANGLES[1], -10, s*28, 0, 4.2, .4, True)
        wall(b, n+'角门北颊', -14, ANGLES[0], s*28, 0, 4.2, .4, True)
        add(b, 'door', n+'庑可锁角门', 28*s, -12, 0, 2.6, .18, 4.2, yaw=90, param=-s,
            note='双扇向内，厅侧横闩。闭朝与两中门、两值房内门及联门同锁')
        wall(b, n+'庑短角墙', min(28*s, 46.5*s), max(28*s, 46.5*s), -14, 0, 4.2, .4)
        wall(b, n+'庑回折墙', -20, -14, 46.5*s, 0, 4.2, .4, True)
        wall(b, n+'翼角封边', -10, -9, 28*s, 0, 4.2, .4, True)
        wall(b, n+'翼北端接缝', min(27*s, 28*s), max(27*s, 28*s), -9, 0, 4.2, .4)
        add(b, 'zone', n+'坪侧界石', 28.5*s, 34.55, -.08, 1, 46.9, .08,
            note='齐平界石，车驾按障碍计，y=51 至 57 留横行铺面')
    for sign, face in NS:
        add(b, 'sill', face+'中门可拆木槛', 0, sign*8.8, 0, H['raw_m'], .22, .18, mat='铁包柏木',
            rule='Solid', group='01_DOOR', note='闭朝入槽。先将两端各 100 活榫收回，平抬外移至 |y|=12，西移入同侧藏槛槽，启驾前封平槽盖')
        add(b,'pave',face+'藏槛槽与齐平盖板',-7.5,12*sign,-.28,6.68,.52,.28,group='01_DOOR',
            note='内腔 6600 × 360 × 220。取放时封该侧边带，合盖承重，木槛使用同一 ID')
    add(b, 'desk', '直符收表长案', -13.3, 3.9, .9, 5.35, 1.2, .94, note='接急表，与文昌常牒分流')
    add(b, 'seal', '直符验印台', -22.55, 2.44, .9, 2.22, 1.28, .92, mat='乌木嵌青玉')
    add(b, 'shelf', '急卷柜', -24.35, 7.64, .9, 2.92, .55, 2.28)
    add(b, 'bench', '直符候验长凳', -13, 7.18, .9, 4.15, .62, .48)
    for i in range(3):
        add(b, 'tea', f'外客候宣轩茶几 {i+1}', 12.5+9.6*(i == 2), 2.05+3.64*(i == 1), .9, 1.9, .88, .64)
    add(b, 'bench', '候宣轩靠背榻', 10.5, 4.4, .9, 5.75, .76, 1.1, yaw=90)
    add(b, 'bench', '回廊候旨长榻', 23.32, 7.52, .9, 4.52, .84, .92)
    add(b, 'zone', '候宣轩回廊通带', 22.4, 4.5, .86, 8.8, 3.2, .04, note='无高差，侧门至内厅上覆廊枋')
    roof(b, '七间穿堂重檐顶', 0, 0, 56, 20, 6, 13.5, note='中门梁下 6 m，侧翼抬至 6.90 m，外檐投影另见纵剖')
    for i in range(4):
        add('SCREEN', 'screen', f'内屏第{i+1}扇', (i-1.5)*5, 0, 0, 5, 2, 3.8, mat='青砖覆琉璃',
            rule='VisionBlocker', group='01_WALL', note='四扇实接，面向端门，不得挪入屏东大道')
    for s, n in SIDE:
        add('DUAN', 'wall', n+'主门墩', s*8, 0, 0, 8, 3, 6.6)
        add('DUAN', 'leaf', '端门'+n+'开扇', s*3.875, -1.5, 0, 4, .25, 6.6, yaw=90, param=(s, -1),
            mat='朱漆金钉柏木', rule='VisionBlocker', group='01_DOOR', note='轴在殿局部 y=60，入槽 2 m，外露至 y=56')
        add('DUAN', 'sliding', '端门'+n+'偏门', 13.6*s, 0, 0, 3.2, .22, 4.6)
        # 从端门侧洞、执法楼到掖门和垣角，全段闭合。
        for a, c in [(15.2, 16), (28, 61), (75, 128)]:
            wall('DUAN', n+'南垣接段', min(a*s, c*s), max(a*s, c*s), 0, 0, 7, 3)
        tower, wing = ('WLAW', 'WWU') if s < 0 else ('ELAW', 'EWU')
        add(tower, 'platform', n+'执法楼基', 0, 0, 0, 12, 10, .6)
        add(tower, 'tent', n+'执法楼身', 0, 0, .6, 10, 8, 5.6, note='南面入下层，后背接垣，楼上露台守望')
        wall(tower, '执法楼封背', -6, 6, -2, 0, 7, .6)
        add(tower, 'desk', '闻仲纠察案' if s < 0 else '左执法查牒案', 0, 0, .6, 3.2, 1.12, .94)
        stairs(tower, '南阶', 0, 4.3, 0, 4, 4)
        roof(tower, '执法楼上檐', 0, 0, 12, 10, 6.2, 17)
        podium(wing)
        wall(wing, n+'庑南端封墙', -6.5, 6.5, 48.8, 0, 5.6, .4)
        facade(wing, n+'庑外墙', -49, 49, s*6.3, 0, 5.6,
               [door(-10, 4.4, n+'官署廊门', 4.6)]+[window(y, 4) for y in (-40, -30, -20, 0, 10, 20, 30, 40)], True)
        for y in range(-48, 49, 8):
            for j in (-1, 1):
                column(wing, 5.3*j, y, 0, 5.6, .52, .84, .2, n+'庑柱')
        roof(wing, n+'庑长廊顶', 0, 0, 13, 98, 5.6, 10)
    roof('DUAN', '端门重檐门楼', 0, 0, 24, 3, 6.6, 16)
    add('COURT', 'zone', '殿外朝庭露天场心', 0, 0, -.18, 78, 96, .18)
    add('COURT','marker','太微谒者赞引班石',10,-39,-.06,1.6,1.12,.06,
        note='东庑核帖后向西入庭唱班，西让御道，三公班石位于其东北。与亭为同一职司')
    for s, n in SIDE:
        for i in range(6):
            for j in range(4):
                add('COURT', 'marker', f'{n}班外列 {i+1}排{j+1}位', s*(12+6*j), -26+10*i, -.06, 1.6, 1.12, .06,
                    note='列队分区石，班列密度示意，不锁人数')


# ----- 04  殿后与垣外礼制组团 -----
# 轴号从西向东、从北向南。外廊柱至墙轴 4 m 以上，次门错开公案与档架。
HALL_GRID = {
    'REAR': ([-30, -25, -17, -9, -4, 4, 9, 17, 25, 30], [-16, -11, -4, 4, 11, 16]),
    'ARCH': ([-20, -16, -8, -3, 3, 8, 16, 20], [-20, -16, -8, 0, 8, 16, 20]),
    'WOFF': ([-29, -24, -16, -8, 0, 8, 16, 24, 29], [-25, -20, -12, -4, 4, 12, 20, 25]),
    'COUNCIL': ([-28, -23, -16, -8, 0, 8, 16, 23, 28], [-17, -12, -4, 4, 12, 17]),
    'GUEST': ([-27, -23, -15, -8, -4, 4, 8, 15, 23, 27], [-11, -7, 0, 7, 11]),
    'MING': ([-31, -26, -18, -8, -4, 4, 8, 18, 26, 31], [-20, -15, -7, -3, 3, 7, 15, 20]),
}
HALL_GRID['EOFF'] = HALL_GRID['WOFF']
HALL_GRID['WAIT'] = HALL_GRID['GUEST']
HUT_X, HUT_Y = [-26, -13, 0, 13, 26], [-19, 0, 19]
CAMPS = {'CAMPW': [(-20, -15), (20, -15), (-20, 13), (20, 13)],
         'CAMPE': [(-20, -15), (20, -15), (-20, 13)]}


def timber_hall(b):
    xs, ys = HALL_GRID[b]
    a, c = xs[-2], ys[-2]
    z = B[b]['clear_m']
    podium(b, depth=max(origin(b)[2], .32))
    for x in xs:
        for y in ys:
            if abs(x) == xs[-1] or abs(y) == ys[-1]:
                # 外檐在洞口正中时以穿枋接两侧柱。
                if x == 0 or y == 0:
                    continue
                column(b, x, y, 0, z, .58, .92, .22)
    for s, n in NS:
        cuts = [door(0, 5.6, n+'正门', 4.8, -s)]
        for side, _ in SIDE:
            for q in (.42, .78):
                cuts.append(window(side*a*q, 3.2))
        facade(b, n+'面墙', -a, a, s*c, 0, z, cuts, t=.48)
    for s, n in SIDE:
        cuts = [door(0, 4, n+'廊门', 4.2)]
        if b in ('WOFF', 'EOFF'):
            cuts += [door(12, 3.6, n+'侧院门')]
        cuts += [window(-c*.62, 2.6)]
        if b not in ('WOFF', 'EOFF'):
            cuts.append(window(c*.62, 2.6))
        facade(b, n+'山墙', -c, c, s*a, 0, z, cuts, True, .48)
    roof(b, B[b]['name']+'庑顶', 0, 0, *size(b)[:2], z, size(b)[2])


def back_parts():
    for b in HALL_GRID:
        timber_hall(b)
    for s, n in SIDE:
        for y in (-6, 6):
            column('REAR', 9*s, y, 0, 5.6, .72, 1.1, .26, '后殿金柱')
        facade('REAR', n+'暖阁隔扇', -11, 11, 14*s, 0, 5.6, [door(0, 3.4, n+'暖阁门')], True, .3)
        add('REAR', 'bench', n+'暖阁凭几榻', 19*s, -6, 0, 6.2, 2.1, .72)
        add('REAR', 'shelf', n+'阁封牍柜', 20*s, 8, 0, 5.8, .55, 2.2)
    add('REAR', 'desk', '玉帝退朝阅奏案', -5, -4.6, 0, 4.4, 1.25, .96)
    add('REAR', 'seat', '后殿常坐', -5, -6.45, 0, 2.6, 1.25, 1.76)
    stairs('REAR', '北面接营踏道', 0, -22.5, -3, 8, 20, up='S')
    add('REAR', 'pave', '后殿通凌霄殿夹道', 0, 32, -.46, 8, 26, .46,
        note='后殿南沿至凌霄北沿 26 m，同为 +3.00 m，夹道不再起阶')
    for s, n in SIDE:
        for j, x in enumerate((4, 7.6, 11.2, 14), 1):
            for k, y in enumerate((-9, 9), 1):
                add('ARCH', 'shelf', f'文书库{n}架 {j}列{k}段', s*x, y, 0, 10.8, .55, 2.68,
                    yaw=90, note='实深 550 mm，背板计入，十二格，南北端留横巷')
        add('ARCH', 'desk', n+'侧检卷案', s*9.6, 1.8, 0, 3.4, 1.05, .86)
    stairs('ARCH', '东侧接巡道石阶', 24.56, 0, -2, 5, 16, .125, .32, 'W')
    add('LANG','pave','郎署通院台地',0,0,-2,*size('LANG')[:2],2,unit='SITE',
        note='顶面 +2，十五庐下各让铺装厚 220，巷内与庐内无门槛高差')
    add('LANG','pave','北巷接望楼过道',-3,-34.5,-2,6,11,2,unit='LINK',
        note='X689 至 695，Y −484 至 −473，同高接望楼南沿，面层 +2.000')
    for direction,n in SIDE:
        add('LANG','rail','北巷过道'+n+'栏',-3+direction*2.85,-34.5,0,.30,11,1.1,unit='LINK')
    for i, (x, y) in enumerate(itertools.product(HUT_X, HUT_Y), 1):
        u = f'H{i:02}'
        b = 'LANG'
        add(b, 'pave', f'郎署第{i:02}庐', x, y, -.22, 10, 12, .22, unit=u)
        wall(b, '庐背', x-4.5, x+4.5, y-5, 0, 5.2, .32, unit=u)
        for s, n in SIDE:
            wall(b, n+'庐侧墙', y-5, y+5, x+s*4.5, 0, 5.2, .32, True, u)
        facade(b, '庐前墙', x-4.5, x+4.5, y+5, 0, 5.2,
               [door(x, 2.8, '值守庐门', 3.5), window(x+3, 1.648)], t=.32, unit=u)
        add(b, 'bench', f'{i:02}庐轮值榻', x-2.65, y-1.7, 0, 4, 1.4, .62, yaw=90, unit=u)
        add(b, 'rack', f'{i:02}庐戈架', x+2.9, y-2.35, 0, 2.5, .72, 2.38, yaw=90, unit=u)
        add(b, 'desk', f'{i:02}庐巡符案', x+2.65, y+2.4, 0, 2.36, .9, .85, unit=u)
        roof(b, f'{i:02}庐悬山顶', x, y, 10, 12, 5.2, 10, u)
    stairs('LANG', '郎署东接地面', 36.8, 0, -2, 4.4, 16, .125, .35, 'W')
    b = 'WATCH'
    podium(b,depth=2)
    for x in (-7.6, -3.5, 3.5, 7.6):
        for y in (-5.6, 5.6):
            column(b, x, y, 0, 5.6)
            add(b, 'column', '望楼上层柱', x, y, 6, .56, .56, 5.6, group='02_POST')
    add(b, 'pave', '望楼二层实板', 2.5, 0, 5.6, 11, 12, .4, rule='FloorMask', group='02_FLOOR',
        note='西侧楼梯井留空，孔口不封碰撞面')
    stairs(b, '西跑', -6.75, .5, 0, 2.1, 20, .15, .34, 'N')
    add(b, 'pave', '北折平台', -5.5, -4.38, 2.6, 5, 2.96, .4)
    stairs(b, '东返跑', -4.25, .5, 3, 2.1, 20, .15, .34, 'S')
    add(b, 'pave', '上层南接板', -5.5, 4.95, 5.6, 5, 2.1, .4, rule='FloorMask', group='02_FLOOR')
    add(b, 'drum', '郎将望楼警鼓', 2, -2.2, 6, 3, 1.6, 2.66, group='02_PROPS')
    add(b, 'desk', '郎将巡符案', 2, 2, 0, 3.2, 1, .92)
    roof(b, '望楼攒尖顶', 0, 0, 18, 14, 11.6, 19, group='02_ROOF')
    for b, cells in CAMPS.items():
        start = 1 if b == 'CAMPW' else 5
        for i, (x, y) in enumerate(cells+([(20, 13)] if b == 'CAMPE' else []), start):
            u = f'C{i}' if i < 8 else 'SENTRY'
            label = f'常陈第{i}营' if i < 8 else '宿卫独院'
            add(b, 'pave', label+'院坪', x, y, -.18, 35, 24, .18, unit=u)
            add(b, 'tent', label+'正房', x, y-5, 0, 28, 11, 5.2, unit=u)
            roof(b, label+'正房瓦顶', x, y-5, 31, 13, 5.2, 11, u)
            add(b, 'desk', label+'军簿案', x, y-7.5, 0, 3.85, 1.25, .96, unit=u)
            for s, n in SIDE:
                add(b, 'bench', label+n+'值榻', x+s*9, y-5, 0, 5.8, 1.45, .55, unit=u)
                add(b, 'rack', label+n+'列兵器架', x+s*12, y+6, 0, 6, .95, 2.65, yaw=90, unit=u)
            add(b, 'banner', label+'牙旗', x-6, y+8, 0, 1.28, 1.28, 5.6, unit=u)
    for b, owner in [('WOFF', '闻仲临朝纠察'), ('EOFF', '太白金星外事')]:
        toward = 1 if b=='WOFF' else -1
        add(b,'pave','署至庑廊门过街石',toward*35,0,-.22,7,4.4,.22,unit='LINK',
            note='沿 Y −279 接本侧庑门，长 7000，面标高 ±0.000')
        add(b,'pave','穿庑至朝庭过街石',toward*55.25,0,-.22,7.5,4.4,.22,unit='LINK',
            note='庑内沿到朝庭边，长 7500，顶面齐平。庑门关闭时止于庑外')
        for s, n in SIDE:
            facade(b, n+'厢隔墙', -20, 20, 12*s, 0, 5.6, [door(y, 3.6, n+'厢通门') for y in (-10, 0, 12)], True, .32)
            for i, y in enumerate((-14, -5, 6, 15), 1):
                add(b, 'desk', f'{n}厢录事案 {i}', s*17, y, 0, 3.6, 1.22, .89)
                add(b, 'shelf', f'{n}厢收牍柜 {i}', s*22.6, y, 0, 4, .55, 2.3, yaw=90)
            add(b, 'desk', owner+n+'席', s*6, -13, 0, 4.2, 1.26, .98)
            add(b, 'seat', owner+n+'座', s*6, -15, 0, 1.72, 1.34, 1.94)
        add(b, 'screen', owner+'折屏', 0, 6, 0, 7.2, .52, 3.25, mat=WOOD, rule='VisionBlocker')
    for s, n in SIDE:
        for k, y in enumerate((-22, -11, 0, 11, 22), 1):
            add('GUARD', 'rack', n+f'仪仗架{k}', s*24, y, 0, 6, 1.25, 2.8, yaw=90)
            add('GUARD', 'banner', n+f'演列幢{k}', s*15, y, 0, 1.3, 1.3, 5.1)
        add('COUNCIL', 'desk', n+'列议事长案', s*5.4, 0, 0, 12, 2, .86, yaw=90)
        for i in range(5):
            add('COUNCIL', 'seat', n+f'列议席 {i+1}', s*8, -5+i*2.5, 0, 1.1, 1, 1.34, yaw=90 if s > 0 else 270)
        add('COUNCIL', 'screen', n+'列山河屏', s*18, -6.4, 0, 6, .56, 3.5)
    add('GUARD', 'drum', '仪仗点列鼓', 0, -26, 0, 3, 1.65, 2.46)
    for b, purpose in [('GUEST', '外使'), ('WAIT', '候朝')]:
        for s, n in SIDE:
            facade(b, n+'侧隔扇', -7, 7, s*12, 0, 5.6, [door(0, 3.2, n+'侧门')], True, .28)
            add(b, 'desk', n+purpose+'案', s*6, -3.35, 0, 4.2, 1.1, .91)
            add(b, 'bench', n+purpose+'榻', s*17, 4.4, 0, 7.8, 1.4, .66)
            add(b, 'shelf', n+'寄物柜', s*18.4, -5.6, 0, 6, .55, 2.25)
            add(b, 'tea' if b == 'GUEST' else 'bench', n+('客茶几' if b == 'GUEST' else '候朝长凳'),
                s*17, -2, 0, 3.8, .92, .64)
    # 谒者亭在东庑北端内侧，父点归东庑，详图归本张。
    for x in (-3.4, 3.4):
        for y in (-47.25, -40.75):
            column('EWU', x, y, 0, 5.2, .44, .68, .18, '谒者亭柱', 'YEZHE')
    add('EWU', 'desk', '太微谒者核帖案', 0, -44, 0, 3.4, 1.2, .94, unit='YEZHE')
    add('EWU', 'shelf', '朝班名帖匣架', 2.64, -44, 0, 3.6, .55, 1.98, yaw=90, unit='YEZHE')
    roof('EWU', '谒者亭廊下内檐', 0, -44, 8, 8, 5.2, 5.6, 'YEZHE', note='东庑北端廊下亭，亭帽与庑架齐接')
    for p in PARTS['EWU']:
        if '_YEZHE-' in p.id:
            p.row['sheet'] = 'TG-B-004'


def ritual_parts():
    b = 'MING'
    # 中室四边都开门；南北两室与东西室之间绝无重复墙体。
    for s, n in SIDE:
        for x in (-1, 1):
            column(b, x*8, s*7, 0, 5.6, .72, 1.16, .26, '明堂金柱')
        facade(b, n+'室隔墙', -15, 15, s*8, 0, 5.6,
               [door(-11, 3, n+'室北联门'), door(0, 4.6, n+'中扇'), door(11, 3, n+'室南联门')], True, .36)
    for s, n in NS:
        facade(b, n+'室隔墙', -8, 8, 7*s, 0, 5.6, [door(0, 4.6, n+'中扇')], t=.36)
    add(b, 'altar', '明堂中央宗祀礼坛', 0, 0, 0, 6.4, 5.2, .6, note='四方朝向，南阶四级，坛周可环行')
    stairs(b, '宗祀坛南阶', 0, 3.3, 0, 3.6, 4)
    add(b, 'ding', '宗祀铜鼎', 0, 0, .6, 2.32, 1.88, 2.12)
    for n, x, y, yaw, colour in [('东', 19, -7, 90, '青'), ('南', 4.8, 11.2, 180, '朱'),
                                ('西', -19, 7, 270, '白'), ('北', -4.8, -11.2, 0, '玄')]:
        add(b, 'desk', n+'室月令颁布案', x, y, 0, 3.4, 1.2, .92, yaw=yaw, mat=colour+'漆楠木',
            note='颁行月令时朝中室陈设，近侧留执简位')
    add(b, 'desk', '太常卿正祀典籍案', -17.5, -6, 0, 5.2, 1.4, .94)
    add(b, 'shelf', '正祀典籍格', -20, -13.8, 0, 8, .55, 2.38)
    add(b, 'desk', '东室祭馔分供案', 18, 8, 0, 6.6, 1.55, .96)
    for s, n in SIDE:
        add(b, 'banner', n+'庭月令幢', 14*s, 18, 0, 1.1, 1.1, 4.8)
    stairs(b, '接朝天桥北路前庭六米踏道', 0, 25, -1, 8, 8, .125, .75)
    add(b,'pave','阶前横街南补铺',0,33,-1.24,48,4,.24,unit='LINK',
        note='接 PATROL 南边，沿 X358 至 406、Y −115 至 −111 铺平。MING 纵路相交处共面只铺一次')
    b = 'OBS'
    # PATROL 在东界脚 (+2) 收口。台体东部挖槽，踏步上至 +5。
    add(b, 'pave', '西探岩台', -3.5, 0, -3, 29, 32, 3)
    for s, n in NS:
        add(b, 'pave', n+'侧阶帮石台', 14.5, 9.5*s, -3, 7, 13, 3)
        add(b, 'rail', n+'低石栏', 0, s*15.78, 0, 36, .44, .92, note='东口入台，三面石栏齐边相接')
    add(b, 'rail', '西临岩岸低石栏', -17.78, 0, 0, .44, 31.12, .92)
    stairs(b, '灵台东登石阶', 14.5, 0, -3, 6, 20, up='W')
    add(b, 'altar', '浑仪圆台', -7.5, 0, 0, 8, 8, .6, param='round')
    stairs(b, '圆台东阶', -2.8, 0, 0, 3.2, 4, up='W')
    add(b, 'armillary', '灵台观天浑仪', -7.5, 0, .6, 5.6, 5.6, 5.8, mat='青铜嵌银刻度',
        note='子午、赤道、黄道三环合量，扫转限界直径 5600 mm，台面向西观天')
    add(b, 'stele', '测影圭表', -6, 10.2, 0, .88, 4.8, 3.6)
    for s, n in NS:
        facade(b, '气运记录室'+n+'墙', 2, 15, -9+s*4, 0, 5.2,
               [door(8, 3, '气运记录室南门')] if s > 0 else [window(8, 4)], t=.36)
    for x in (2, 15):
        facade(b, '记录室山墙', -13, -5, x, 0, 5.2, [window(-9, 3.2)], True, .36)
    add(b, 'desk', '司天正气运记录案', 6, -9.2, 0, 4.25, 1.2, .92)
    add(b, 'shelf', '灵台气运录柜', 13.8, -9.4, 0, 4.4, .55, 2.2, yaw=90)
    roof(b, '气运记录室单檐', 8.5, -9, 15, 10, 5.2, 8)


# ----- 05  雷府。正殿向西，前院列碑不占中路，东后院可独立遣兵 -----
LEI_X = [-40, -32, -16.8, -14, -10, -4, 4, 10, 14, 16.8, 24, 30, 40]
LEI_Y = [-32, -29, -20, -15, -11, -6, 0, 6, 11, 15, 20, 29, 32]
DISPATCH = [(24, 0), (24, -32), (24, -42), (-57, -42), (-57, -132), (-237, -132), (-237, -204), (-237, -248)]
LEI_RING = [(-11.7, -12.725), (11.7, -12.725), (11.7, 12.725), (-11.7, 12.725), (-11.7, -12.725)]


def lei_parts():
    b = 'LEI'
    podium(b, name='府院青砖地面')
    # 西门轴严格在 X=797。扇在内侧槽平移，6 m 通道不扣开扇。
    for s, n in NS:
        wall(b, n+'西垣', min(3*s, 32*s), max(3*s, 32*s), -39.7, 0, 5.2, .6, True, 'GATE')
        add(b, 'wall', n+'门台', -36.9, 4*s, 0, 5, 2, 6.5, unit='GATE')
    add(b, 'sliding', '西府门验令双扇', -39.92, 0, 0, 6, .16, 6.5, yaw=90, unit='GATE',
        note='外脸 X=797，向南北入槽，净 6000 × 6500，至 I45 为 17 m')
    roof(b, '西府门重檐', -36.5, 0, 7, 12, 6.5, 12.6, 'GATE')
    wall(b, '东院实墙', -32, 32, 39.7, 0, 5.2, .6, True, 'REAR')
    wall(b, '南院实墙', -39.4, 39.4, 31.7, 0, 5.2, .6, False, 'COURT')
    facade(b, '北巡道院墙', -39.4, 39.4, -31.7, 0, 5.2, [door(24, 5, '急令北门', 5)], t=.6, unit='ORDER')
    for s, n in NS:
        u = 'SEAL' if s < 0 else 'WATCH'
        label = '雷门使者验令岗亭' if s < 0 else '门下待令亭'
        add(b, 'tent', label, -35, 10*s, 0, 6, 7, 5.2, unit=u, note='面前院开敞，廊下停检')
        roof(b, label+'单檐', -35, 10*s, 7, 8, 5.2, 8.4, u)
        add(b, 'seal', label+'符案', -34.5, 10*s, 0, 2.85, 1, .96, yaw=90, unit=u, mat='铁包楠木')
        add(b, 'rack', n+'令牌架', -37, 10*s, 0, 2.8, .62, 2.1, yaw=90, unit=u)
        add(b, 'drum', n+'阵演雷鼓架', -34, 20*s, 0, 3.6, 2.3, 3.25, yaw=90, unit='PARADE')
        for i in range(12):
            k = i+1+(12 if s > 0 else 0)
            add(b, 'stele', f'二十四天君点卯列位碑 {k:02}', -30+2.2*(i % 6), s*(8+4*(i//6)), 0,
                1.25, .68, 2.18, yaw=0 if s < 0 else 180, unit='PARADE',
                note='朝内列位，按顺序留号，不推定三十六雷将合编或当值人数')
    add(b, 'zone', '演雷坪', -24.5, 0, -.08, 15, 30, .08, unit='PARADE', note='中留 6 m 迎令道，南北两列候点卯')
    add(b, 'platform', '九天应元正殿高台', 0, 0, 0, 28, 30, 1.2, unit='HALL')
    for s, n in SIDE:
        stairs(b, n+'陛', s*15.4, 0, 0, 6.4, 8, up='W' if s > 0 else 'E', unit='HALL')
        facade(b, n+'殿面', -11, 11, s*10, 1.2, 5.6,
               [window(-7.4, 3.4), door(0, 5.4, n+'殿门', 4.8, 1 if s < 0 else 0), window(7.4, 3.4)], True, .5, 'HALL')
        for y in (-14.6, -8, -4, 4, 8, 14.6):
            column(b, s*13.55, y, 1.2, 6.8, .56, .8, .21, '正殿廊柱', 'HALL')
        for y in (-7.8, 7.8):
            column(b, s*6.5, y, 1.2, 6.8, .68, 1.04, .24, '正殿金柱', 'HALL')
    for s, n in NS:
        facade(b, n+'殿墙', -10, 10, 11*s, 1.2, 5.6,
               [window(-6.6, 3), door(0, 4, n+'侧殿门', 4.4), window(6.6, 3)], t=.5, unit='HALL')
        for x in (-8, -4, 4, 8):
            column(b, x, s*14.6, 1.2, 6.8, .56, .8, .21, '正殿廊柱', 'HALL')
        stairs(b, n+'廊下阶', 0, 16.4*s, 0, 4.4, 8, up='N' if s > 0 else 'S', unit='HALL')
    roof(b, '应元殿重檐庑殿顶', 0, 0, 31, 33, 6.8, 17, 'HALL', note='脊南北向，西面受令，四面廊独立于司房切顶')
    add(b, 'altar', '闻仲法坛', 4.8, 0, 1.2, 6, 7.6, .6, unit='HALL',
        note='三级内收云雷纹，向西受令，东西两旁可绕行')
    stairs(b, '法坛西阶', 1.1, 0, 1.2, 3.2, 4, up='E', unit='HALL')
    add(b, 'seat', '闻仲法座', 6.4, 0, 1.8, 3.2, 1.72, 2.84, yaw=90, unit='HALL', mat='黑漆鎏银麒麟纹',
        note='东背西向，仪仗取旧形象，非旧兽现状')
    add(b, 'desk', '闻仲雷令案', 3.45, 0, 1.8, 4.35, 1.12, 1, yaw=90, unit='HALL')
    add(b, 'sand', '九天应元雷阵沙盘', -3.8, -5.2, 1.2, 5.6, 3.2, 1.12, unit='HALL', mat='鎏铜嵌石木盘',
        note='正面留推演位，山川槽与移签均收在盘内')
    add(b, 'whip', '雌雄蛟龙金鞭仪仗架', -3.8, 6.7, 1.2, 4.5, 1.05, 3.36, unit='HALL',
        note='双蛟首、分槽、叉足一架。沿用旧仪仗形象，不指认原物现持')
    for s, n in NS:
        u = 'JIULU' if s < 0 else 'LIANFANG'
        label = '纠录典者' if s < 0 else '廉访典者'
        cy = s*24
        # 司房正门对前院边路，避免正殿北南台阶直顶门扇。
        facade(b, label+'前墙', -22, 14, 20*s, 0, 5.6, [door(-9, 4, label+'司房门'), door(9, 3, n+'厢副门'),
               window(-16, 3), window(-2, 3), window(4, 3)], t=.4, unit=u)
        facade(b, label+'后墙', -22, 14, 29*s, 0, 5.6, [window(x, 4) for x in (-16, -6, 6)], t=.4, unit=u)
        for x in (-22, 14):
            wall(b, label+'山墙', 24.5*s-4.5, 24.5*s+4.5, x, 0, 5.6, .4, True, u)
        roof(b, n+'厢'+label+'司房', -4, 24.5*s, 38, 11, 5.6, 10.5, u)
        add(b, 'desk', label+'公案', -13, cy, 0, 4.3, 1.32, .92, unit=u, yaw=0 if s < 0 else 180)
        add(b, 'seat', label+'主位', -13, cy+s*1.8, 0, 1.36, 1.02, 1.66, unit=u, yaw=0 if s < 0 else 180)
        add(b, 'desk', label+'复核长案', 0, cy-s, 0, 6, 1.35, .88, unit=u)
        for j in range(4):
            add(b, 'shelf', label+f'案卷柜 {j+1}', -18+j*9, cy+3.85*s, 0, 5.6, .55, 2.55,
                yaw=0 if s < 0 else 180, unit=u)
        u = 'GUARDN' if s < 0 else 'GUARDS'
        room = n+'雷兵值房'
        facade(b, room+'西墙', cy-5, cy+5, 29, 0, 5.2, [door(cy, 3.2, room+'出勤门')], True, .32, u)
        wall(b, room+'东墙', cy-5, cy+5, 37.8, 0, 5.2, .32, True, u)
        for k in (-1, 1):
            facade(b, room+'侧墙', 29, 37.8, cy+5*k, 0, 5.2, [window(33, 3.2)], t=.32, unit=u)
        roof(b, room+'单檐', 33.4, cy, 10.4, 12, 5.2, 9.2, u)
        add(b, 'rack', room+'戈架', 30.9, cy+3*s, 0, 2.6, .8, 2.45, unit=u)
        add(b, 'bench', room+'候令榻', 36.15, cy, 0, 5.6, 1.42, .64, yaw=90, unit=u)
        add(b, 'desk', room+'值案', 32.85, cy-2.8*s, 0, 3.4, 1, .85, unit=u)
        wall(b, '两进分界'+n+'肩墙', min(s*3, s*20), max(s*3, s*20), 13.9, 0, 1.2, .2, True, 'HALL',
             note='台帮贴砌，东西向通行只走台面及两侧夹道')
    for x in (20.8, 27.2):
        for y in (-29, -20, -13, -6, 6, 13, 20, 29):
            column(b, x, y, 0, 5.6, .44, .72, .18, '发兵廊柱', 'ORDER')
    roof(b, '急令发兵廊', 24, 0, 8, 61, 5.6, 8.9, 'ORDER')
    add(b, 'zone', '后院发兵中道', 24, 0, -.06, 5, 63, .06, unit='ORDER')
    add(b, 'bell', '后院催发铜铎', 32, 3, 0, 1.25, 1.25, 2.86, unit='ORDER')
    add(b, 'rack', '后院军令交接架', 32, -4, 0, 3.4, .86, 2.2, yaw=90, unit='ORDER')


def make_parts():
    PARTS.clear()
    COUNTS.clear()
    region_parts()
    terrain_parts()
    ling_parts()
    tong_parts()
    back_parts()
    ritual_parts()
    lei_parts()
    return allparts()


# ----- 校验。用错误码钉住反例的失效原因，python -O 也有效。 -----
def reject(title, code, action):
    try:
        action()
    except Invalid as err:
        require(err.code == code, 'WRONG_REJECTION', (title, code, err))
        TESTS[title] = code
    else:
        raise Invalid('FALSE_PASS', title)


def section(k):
    side = next(e for e in PORTS[k]['ends'] if e['sublevel'] == LEVEL)
    return [tuple(mm(o)+i for o, i in zip(W.levels[LEVEL]['origin_m'], v)) for v in side['section_local_mm']]


def check_control():
    ctl.check_ports(W)
    ctl.check_legacy_sources(W)
    ctl.hall(W)
    ctl.bridges(W)
    require(len(TILES) == 3 and all(v['sublevel'] == LEVEL and v['arch_style'] == 'PAL' for v in B.values()),
            'LAYERS', LEVEL)
    require({'B_TONG', 'B_LEI'} <= set(D['no_star']) and not any(B[b]['star_marker'] for b in ('TONG', 'LEI')),
            'NO_STAR', '通明殿和雷府不立星点')
    require(all(not (min(a[2], b[2]) > max(a[0], b[0]) and min(a[3], b[3]) > max(a[1], b[1]))
                for a, b in itertools.combinations(TILES, 2)), 'TILES', '分块重叠')
    for k in B:
        rect = W.rect('B_'+k)
        require(all(LEVEL in W.owners(p) for p in ctl.corners(rect)), 'ANCHOR', k)
    for k in PORTS:
        face = section(k)
        require(face[2][2]-face[0][2] == mm(PORTS[k]['clear_m']), 'HEIGHT', k)
    d = copy.deepcopy(D)
    d['cross_zone_interfaces']['I45']['ends'][1]['local_mm'][0] += 1
    reject('I45 第二端东移 1 mm', 'SEAM_MM', lambda: ctl.check_ports(ctl.World(d)))
    d = copy.deepcopy(D)
    d['cross_zone_interfaces']['H07']['ends'][0]['section_local_mm'][1][2] -= 1
    reject('H07 右底角降 1 mm', 'SEAM_SECTION', lambda: ctl.check_ports(ctl.World(d)))
    # 旧稿的点、弯道、列队矩形和门垛几何不可被脚本默认值悄悄替换。
    a = ctl.assignments(H['file'])
    start, legs = a['imperial_north'].args
    require(list(map(ast.literal_eval, start.elts[:2])) == H['entry_m'] and
            [ast.literal_eval(legs.elts[i].elts[0]) for i in (0, 3)] == [H['first_m'], H['between_m']] and
            ast.literal_eval(a['imperial_north'].keywords[0].value) == STEP and
            tuple(map(ast.literal_eval, a['ceremony_car'].args[0].elts[:2])) == PARK[:2] and
            all(tuple(map(ast.literal_eval, a[t].args)) == BANDS[k] for t, k in
                [('west_ceremony', '西坪'), ('east_ceremony', '东坪')]), 'A1', '旧路线或队列改变')


def check_catalog(rows):
    ctl.check_objects(W, rows)
    require(len(rows) >= 120 and {r['building'][2:] for r in rows} == B.keys(), 'COVERAGE', len(rows))
    for row in rows:
        b = row['building'][2:]
        sid = 4 if '_YEZHE-' in row['id'] else SHEET[b]
        require(row['sheet'] == f'TG-B-{sid:03d}' and row['id'].startswith('TG-B-'+b) and
                re.fullmatch(B[b]['fade_group']+r'_0[12]_[A-Z0-9_]+', row['fade_group']), 'GROUP', row['id'])
        require((row['camera_rule'] == 'RoofShadow') == row['fade_group'].endswith('_ROOF'),
                'FADE', row['id'])
        x, y, z = [mm(q, 10)/1000 for q in row['world_cm']]
        l, w, h = [q/1000 for q in row['size_mm']]
        if row['yaw_deg'] % 180:
            l, w = w, l
        for p in ctl.corners(box(x, y, l, w)):
            require(LEVEL in W.owners(p), 'PART_BOUNDS', row['id'])
            if b == 'LEI':
                require(ctl.within(p, W.rect('B_LEI')) and z+h <= origin(b)[2]+size(b)[2]+1e-7,
                        'LEI_BOUNDS', row['id'])
        require(-20 <= z and z+h <= 100, 'Z', row['id'])


def check_fittings():
    # 用偏保守的旋转后外接框复核，接触面相切允许，插入门洞、柱础或家具不允许。
    ignore = {'pave', 'zone', 'cap', 'roof', 'tent', 'platform', 'marker'}
    watch = FURNISH | {'leaf', 'door', 'sliding', 'step', 'liftbar'}
    hits = 0
    for b, items in PARTS.items():
        bounds = [(p, [quant(u) for u in (*p.rect, p.xyz[2], p.xyz[2]+p.height)]) for p in items if p.kind not in ignore]
        for (p, a), (q, c) in itertools.combinations(bounds, 2):
            if p.kind not in watch and q.kind not in watch:
                continue
            hits += 1
            require(any(min(a[j], c[j]) <= max(a[i], c[i]) for i, j in [(0, 2), (1, 3), (4, 5)]),
                    'COLLISION', (p.id, p.name, q.id, q.name))
    STATUS['pairs'] = hits
    for b in ('LING', 'MING', 'LEI'):
        require(all(5 <= p.xyz[2]+p.height-(1.2 if b == 'LEI' else 0) <= 6
                    for p in PARTS[b] if p.kind == 'column' and '金柱' in p.name), 'POST', b)
    require(len(EMPERORS) == 5 and [p.name for p in PARTS['LING'] if p.kind == 'seat'][1:] ==
            [name+'礼座' for name, *_ in EMPERORS] and sum(p.kind == 'marker' for p in PARTS['LING']) == 17, 'SEATS', '五帝及班位')
    require(len([p for p in PARTS['LANG'] if p.kind == 'roof']) == 15 and
            len([p for b in CAMPS for p in PARTS[b] if p.kind == 'tent' and '常陈' in p.name]) == 7 and
            sum(p.kind == 'stele' for p in PARTS['LEI']) == 24, 'COUNT', '营、庐、点卯碑')
    shelfs = [p for p in PARTS['ARCH'] if p.kind == 'shelf']
    STATUS['shelf'] = min(ctl.gap(p.rect, q.rect) for p, q in itertools.combinations(shelfs, 2))
    require(len(shelfs) == 16 and all(p.row['size_mm'][1] == 550 for p in shelfs) and STATUS['shelf'] >= 2.2, 'SHELF', '文书库')
    require(origin('DAIS')[2] == origin('LING')[2] == 3 and
            find('DAIS', '月台北接殿阶过板').at()[1] == W.rect('B_LING')[3] and
            find('DAIS', '月台北接殿阶过板').at()[3] == W.rect('B_DAIS')[1], 'JOINT', '月台接殿')
    step = find('DAIS', '东御阶')
    STATUS['street'] = PT('B_WHUA')[1]-W.roads['HUA']['width_m']/2-step.at()[3]
    require(STATUS['street'] >= 3 and step.height == 3, 'STREET', '御阶压横街')
    require(PT('B_OBS')[2]-find('OBS', '灵台东登石阶').height == W.path('PATROL')[-1][2] and
            W.path('PATROL')[-1][0] == find('OBS', '灵台东登石阶').at()[2] and
            W.path('MING')[0][1] == find('MING', '接朝天桥北路前庭六米踏道').at()[1], 'RITUAL', '明堂灵台阶脚')
    # 三种镜头角度入檐的最不利外伸距离。遮挡时触发屋面组，只测几何，不模拟 UE 运行时。
    STATUS['camera'] = [round((6-1.6)/math.tan(math.radians(a)), 3) for a in (35, 45, 60)]


def check_standings():
    # 齐地嵌石与器物底面在 Z 轴仅相切。须另查整块标石上方，不把能放进地坪当作能站人。
    def validate(p, shift=0):
        rect = translate(p.rect,shift,0)
        distances = [(ctl.gap(rect,q.rect),q.id) for q in PARTS[p.b]
                     if q.kind in FURNISH | {'step','column','plinth','wall','window','platform','rail','leaf'}
                     and q.xyz[2]+q.height>0 and q.xyz[2]<2.2]
        margin,control=min(distances,default=(float('inf'),None))
        require(margin>=.35,'STAND_CLEAR',(p.name,margin,control))
        return margin
    stones=[p for b in ('LING','COURT') for p in PARTS[b] if p.kind=='marker']
    STATUS['stones']=(len(stones),min(validate(p) for p in stones))
    old=find('LING','内五诸侯班位标石 02')
    reject('西班石回到 x −8 被西铜鹤占用','STAND_CLEAR',lambda:validate(old,1.5))
    roll=[p for p in PARTS['LEI'] if p.kind=='stele']
    for p in roll:
        x,y,_=p.xyz
        spot=(x,y-math.copysign(1.27,y))
        solids={q.id:q.rect for q in PARTS['LEI'] if q.kind in FURNISH | {'wall','platform','plinth','step'}}
        require(route_clearance([spot,spot],solids,.45)[0]>=.35 and abs(spot[1])-.45>=3,'PARADE',p.id)


def valid_sun(parts):
    for b in ('WYANG', 'EYANG'):
        seg = parts[b]
        require(len(seg) == 1 and seg[0].kind == 'wall' and seg[0].at() == W.rect('B_'+b)
                and seg[0].xyz[2] == 0 and seg[0].height == size(b)[2] and seg[0].row['camera_rule'] == 'VisionBlocker',
                'SUN_WALL', b)


def closed_corner(s, n, locked=True, shortened=0):
    # 从北角沿实墙，逐个追索到庑外纵墙。以门扇闭合时的实厚（非导航线）验无缝。
    gate = find('TONG', n+'庑可锁角门')
    chain = [find('TONG', n+t).rect for t in ('翼北端接缝', '翼角封边', '角门南颊')]
    if locked:
        chain += [gate.rect]
    chain += [find('TONG', n+t).rect for t in ('角门北颊', '庑短角墙', '庑回折墙')]
    if shortened:
        chain[4] = (*chain[4][:3], chain[4][3]-shortened)
    wing = 'WWU' if s < 0 else 'EWU'
    chain += [find(wing, n+'庑南端封墙').at('TONG')]
    require(all(ctl.gap(a, c) <= 1e-8 for a, c in pairs(chain)) and gate.row['camera_rule'] == 'VisionBlocker',
            'CORNER', n+'角墙断开')
    return chain


def route_clearance(path, obstacles, radius):
    return min((ctl.edge_box(a, c, r)-radius, tag) for a, c in pairs(path) for tag, r in obstacles.items())


def check_foot():
    valid_sun(PARTS)
    for s, n in SIDE:
        closed_corner(s, n)
        reject(n+'庑闭朝缺一扇角门', 'CORNER', lambda: closed_corner(s, n, False))
        reject(n+'庑北颊短 1 mm', 'CORNER', lambda: closed_corner(s, n, shortened=.001))
        fake = dict(PARTS)
        key='WYANG' if s<0 else 'EYANG'
        # 在墙中段真实扣除 3 m 通口，保留等高两颊，避免只测删掉整面墙。
        fake[key]=[]
        for y in (-4.75,4.75):
            cheek=copy.deepcopy(PARTS[key][0])
            cheek.row['size_mm'][1]=6500
            cheek.row['local_m'][1]=y
            cheek.row['world_cm'][1]=B[key]['world_cm'][1]+100*y
            fake[key].append(cheek)
        reject(n+'太阳门误开通口', 'SUN_WALL', lambda: valid_sun(fake))
        # 闭朝时不经中门、角门，改用两翼。验门开后侧向进入、再按授权穿过值房北便门。
        items = {p.id: p.rect for p in PARTS['TONG'] if p.kind in (FURNISH | {'wall', 'plinth'})}
        for title, path in [('送表', [(s*31.75, 32), (s*31.75, 4.5), (s*18.5, 4.5)]),
                            ('北奏', [(s*18.5, 4.5), (s*18, 1.8), (s*18, -1.8), (s*18.5, -3), (s*18.5, -20)])]:
            clear = route_clearance(path, items, .45)
            require(clear[0] >= .3, 'PASSAGE', (title, n, clear))
            STATUS[n+title] = clear[0]
        for name in [n+'前厅侧阶', n+'北六阶', n+'南六阶']:
            stair = find('TONG', name)
            require(stair.param[0] == 6 and stair.row['size_mm'][1:] == [2100, 900], 'STAIR', name)
    for b, path in [('LEI', LEI_RING), ('LING', [(-47, -29), (47, -29), (47, 29), (-47, 29), (-47, -29)])]:
        wallset = {p.id: p.rect for p in PARTS[b] if p.kind in {'wall', 'plinth', 'column', 'window', 'door', 'sliding'}}
        clear, name = route_clearance(path, wallset, 0)
        STATUS[b+'walk'] = 2*clear
        require(2*clear >= 2.8, 'GALLERY', (b, clear, name))
    # 固定沿程边界法，直段双向用整条胶囊验，包括每个折角圆端。
    path = DISPATCH[:2]
    solids = {p.id: p.rect for p in PARTS['LEI'] if p.kind in FURNISH | {'wall', 'plinth'}}
    STATUS['orders'] = route_clearance(path, solids, 1.5)[0]
    require(STATUS['orders'] >= .8 and find('LEI', '急令北门').wh[0] == 5, 'DISPATCH', STATUS['orders'])
    for b, path in [('LEI', [(-40, 0), (-9, 0), (-1, 0)]), ('LING', [(0, 35), (0, 0)])]:
        solid = {p.id: p.rect for p in PARTS[b] if p.kind in FURNISH | {'wall', 'plinth'}}
        gap, name = route_clearance(path, solid, 1.4)
        require(gap > 0, 'MAIN_AISLE', (b, gap, name))
        STATUS[b+'aisle'] = gap


def gate_opening(leafs, half, end):
    require(all(p.wh[0] == H['leaf_m'] and abs(abs(p.xyz[0])+p.wh[0]/2-half) < 1e-7 and
                abs(p.rect[1 if p.param[1] < 0 else 3]-end) < 1e-7 for p in leafs) and len(leafs) == 2, 'LEAF', end)
    return min(p.rect[0] for p in leafs if p.xyz[0] > 0)-max(p.rect[2] for p in leafs if p.xyz[0] < 0)


def check_hall():
    ob = H['obstacles_m']
    leafs = [p for p in PARTS['DUAN'] if p.kind == 'leaf']
    require(gate_opening(leafs, 4, -3.5) == 7.5 and all(p.height == 6.6 for p in leafs), 'DUAN_SIZE', '端门')
    for sign, n in NS:
        leafs = [p for p in PARTS['TONG'] if p.kind == 'leaf' and p.name.startswith(n)]
        require(gate_opening(leafs, 3.2, sign*5) == 5.9 and all(p.height == 6 for p in leafs), 'TONG_SIZE', n)
    screen = [p.at('TONG') for p in PARTS['SCREEN']]
    require(screen[0][0] == -16 and screen[-1][2] == 4 and all(a[2] == c[0] for a, c in pairs(screen)) and
            size('SCREEN') == [20, 2, 3.8] and screen[0][1]-find('TONG', '西南六阶').rect[3] == 23.4 and
            W.rect('B_DUAN')[1]-origin('TONG')[1]-screen[0][3] == 21.5, 'SCREEN', screen)
    north = W.out['hall_poses']
    south = [(x, y, a+pi) for x, y, a in reversed(north)]
    sweeps = W.out['hall']
    sweeps['六列南行'] = ctl.narrowest(south, FORMATION, ob, R, STEP)
    require(len(north) == 1863 and sweeps['六列南行'][0] > .5, 'FORMATION', sweeps['六列南行'])
    STATUS['parkGap'] = ctl.rect_distance(PARK, CAR, BANDS['西坪'])
    require(abs(STATUS['parkGap']-4.4) < 1e-7 and H['hall_clear_m']-V['height_m'] >= 1.19, 'STOP', '受礼位')
    # 旧稿只验静止位与原曲线。车轴 y=19.5 时原曲线已经向东转，另验直行停稳再离坪。
    def after(dx, flat=None):
        angle = math.acos(1-dx/(2*R))
        a = R*angle
        middle = H['entry_m'][1]-PARK[1]-H['first_m']-4*R*sin(angle) if flat is None else flat
        end = H['entry_m'][1]-PARK[1]-middle-4*R*sin(angle)
        require(min(middle, end) > 0, 'LEG', (dx, middle, end))
        return ctl.drive((*H['exit_m'], pi/2), [(PARK[1]-H['exit_m'][1], 0), (a, -R), (a, R), (middle, 0),
                                               (a, R), (a, -R), (end, 0)], STEP), middle
    course, gap = after(8.4)
    STATUS.update(after=course, middle=gap)
    require(ctl.delta(course[-1], H['entry_m']) < 1e-7 and min(ctl.delta(p, PARK) for p in course) < 1e-7, 'PATH', '受礼位')
    sweeps['停驾再起'] = ctl.narrowest(course, CAR, {**ob, **BANDS}, R, STEP)
    require(sweeps['停驾再起'][0] >= .8, 'PARK_SWEEP', sweeps['停驾再起'])
    # 延伸至横街，止于阶前，不以折返车头朝向替代另一次出驾。
    carline = [(0, -20), (0, -125)]
    court = {p.id: p.at('TONG') for b in ('WWU', 'EWU', 'COURT', 'DAIS') for p in PARTS[b]
             if p.kind in FURNISH | {'wall', 'plinth', 'step', 'slope'}}
    require(route_clearance(carline, court, hypot(5.5, 1.6))[0] > .5, 'DAIS_STOP', '殿前横街')
    # 扫掠还要对本期新柱础、内阶和陈设复算，固定门障碍保留旧稿的保守矩形。
    current = {p.id: p.at('TONG') for b in ('TONG', 'DUAN', 'SCREEN') for p in PARTS[b]
               if p.kind in FURNISH | {'wall', 'plinth', 'step', 'leaf', 'screen', 'platform'}}
    STATUS['fitted']={}
    for label,lane,dims in [('北行',north,CAR),('南行',south,CAR),('停驾再起',course,CAR),
                             ('六列',north,FORMATION),('六列南行',south,FORMATION)]:
        hit = ctl.narrowest(lane, dims, current, R, STEP)
        STATUS['fitted'][label]=hit
        require(hit[0] >= (.8 if dims == CAR else .5), 'FITTED_HALL', hit)

    def collision(key, path, obstacles, target):
        res = ctl.narrowest(path, CAR, obstacles, R, STEP)
        require(res[1] == 0 and target in res[3], 'NEGATIVE_SETUP', res)
        reject(key, 'CAR_HIT', lambda: require(res[0] >= V['margin_m'], 'CAR_HIT', res))
    a = R*math.acos(1-H['shift_m']/(2*R))
    delta_y=12-H['wall_gap_m']
    short = ctl.drive((0, H['entry_m'][1]+delta_y, -pi/2), [(H['first_m'], 0), (a, R), (a, -R), (H['between_m'], 0)], STEP)
    counter = {k: translate(r,0,delta_y) if '端门' in k else r for k, r in ob.items()}
    collision('端门至内屏压为 12 m', short, counter, '内屏')
    collision('中门缩为 3.60，开扇后 3.10 m', north, {'西扇': [-4.2, 5, -1.55, 9], '东扇': [1.55, 5, 4.2, 9]}, '扇')
    collision('从受礼位照搬旧弯道', after(H['shift_m'], H['between_m'])[0], ob, '端门东')
    collision('南中门关扇仍行车', north, {'闭扇': [-3.2, 8, 3.2, 8.25]}, '闭扇')
    reject('平穿门梁降到 4.70 m', 'HEADROOM',
           lambda: require(4.7-V['height_m'] >= V['headroom_m'], 'HEADROOM', '梁下'))


def soffit(y, crown=None):
    return (CT['intrados_crown_m'] if crown is None else crown)-CT['intrados_rise_m']*(2*y/CT['clear_span_m'])**2


def navigation(removed, traffic, flood, crown=None, moored=False):
    water = W.nodes['TJ']['flood_m'] if flood else W.z('TJ')
    lift = water+TJ['freeboard_m']
    span = TJ['module_length_m']
    # 按真实段边验船道，不把拆出三段的总长直接当成连续口宽。
    solids = [((i-5.5)*span, (i-4.5)*span) for i in range(1, TJ['pontoons']+1) if i not in removed]
    half = min(max(a, -b, 0) for a, b in solids)
    if traffic == '船':
        require(not moored and half >= NAV['lane_m']/2+NAV['bank_margin_m'], 'PONTOON_BLOCK', (half, moored))
    else:
        require(not removed, 'OPEN_ROAD', removed)
    require(100*abs(lift)/TJ['gangway_m'] <= TJ['service_grade_pct'], 'GANGWAY', lift)
    wl = W.nodes['CT']['flood_m'] if flood else W.z('CT')
    z = soffit(NAV['lane_m']/2, crown)
    room = z-wl
    require(room >= NAV['ship_lwh_m'][2]+NAV['top_margin_m'], 'SHIP_HIT', room)
    return 2*half, room, room-NAV['ship_lwh_m'][2], wl-W.nodes['CT']['bed_m']-NAV['draft_m']


def water_segments():
    for key in ('W1', 'W2'):
        for i, j in W.runs(key):
            if LEVEL in W.cover(PT(i), PT(j), key):
                yield key, i, j


def check_water():
    hydraulic = D['hydraulic_crossings']
    actual = list(water_segments())
    require([i for _, i, _ in actual] == 'H02 TURN PIER TJ JOIN CT H04 IN_BR H07 OUT_BEND OUT_BR LEDGE'.split(),
            'WATER_CHAIN', actual)
    for name, i, j in actual:
        require(W.z(i) > W.z(j) and W.nodes[i]['flood_m'] > W.nodes[j]['flood_m'] and
                min(W.z(k)-W.nodes[k]['bed_m'] for k in (i, j)) > 0, 'FLOW', (i, j))
    def junction(key, a, b):
        require((key, a, b) in actual, 'CROSS_WATER', (key, a, b))
    reject('H04 错接干流北埠', 'CROSS_WATER', lambda: junction('W2', 'H04', 'TURN'))
    for b, k in [('INBR', 'IN_BR'), ('OUTBR', 'OUT_BR')]:
        part = next(p for p in PARTS[b] if p.kind == 'bridge')
        t, low, _ = hydraulic['TIERS/'+k]
        air = W.z('B_'+b)+part.xyz[2]-W.nodes[k]['flood_m']
        require(t == part.height and air >= low and origin(b)[:2] == PT(k)[:2], 'INVERT', b)
        STATUS[b] = air
    for high in (False, True):
        STATUS['flood' if high else 'normal'] = navigation(TJ['removed'], '船', high)
        navigation([], '车', high)
    reject('天津合桥仍准通船', 'PONTOON_BLOCK', lambda: navigation([], '船', False))
    reject('天津误拆 3、4、5 段', 'PONTOON_BLOCK', lambda: navigation([3, 4, 5], '船', True))
    reject('中三段拆出但缆仍横航带', 'PONTOON_BLOCK', lambda: navigation(TJ['removed'], '船', True, moored=True))
    reject('天津拆段仍放车', 'OPEN_ROAD', lambda: navigation(TJ['removed'], '车', False))
    reject('朝天拱冠降至 +0.80 m，汛水碰船', 'SHIP_HIT', lambda: navigation(TJ['removed'], '船', True, .8))
    # 满船沿 W1 折弯及两桥：中心线上按圆包络取全方位最不利角点，桥下另进 8 m 直航带。
    n = NAV
    radius = hypot(*n['ship_lwh_m'][:2])/2
    route = [k for name, k, _ in actual if name == 'W1']+['H03']
    STATUS['bank'] = min(W.nodes[k]['width_m']/2-radius for k in route)
    STATUS['draft'] = min(W.z(k)-W.nodes[k]['bed_m']-n['draft_m'] for k in route)
    require(STATUS['bank'] >= n['bank_margin_m'] and STATUS['draft'] >= n['bottom_margin_m'], 'NAV', route)
    for b, axis in [('TJ', 'KING'), ('CT', 'COURT')]:
        bridge = D['bridges'][b]
        net = bridge['width_m']-2*bridge['edge_m']
        route = W.path(axis)
        # 折坡沿 X 恒定，车体正行/反行都由前后长端控制；轮廓全程不出两有效边。
        require(len({p[0] for p in route}) == 1 and ctl.grade(route) <= V['max_grade_pct'], 'ROAD_PROFILE', b)
        for reverse in (False, True):
            for dims in (CAR, FORMATION):
                orient = pi/2 if reverse else -pi/2
                corners = ctl.hull((0, 0, orient), dims)
                require(net/2-max(abs(q[0]) for q in corners) >= V['margin_m'], 'EDGE', b)
        require(bridge['sky_m']-V['height_m']-V['pitch_allowance_m'] >= V['headroom_m'], 'PITCH', b)


def check_lei(rect):
    clear = {key: min(ctl.edge_box(a, c, rect) for a, c in pairs(W.path(key)))-W.roads[key]['width_m']/2
             for key in ('HORSE', 'TIERS', 'PATROL', 'CAMP')}
    require(min(clear.values()) >= D['new_sites']['B_LEI']['keepout_m'], 'LEI_ROAD', clear)
    return clear


def check_north():
    world = W.rect('B_LEI')
    STATUS['reserve'] = check_lei(world)
    require(origin('LEI') == [837, -516, 0] and size('LEI') == [80, 64, 17] and
            PT('LEI_IN') == D['new_sites']['B_LEI']['reception_m'] == [world[0], origin('LEI')[1], 0] and
            ctl.delta(PT('LEI_IN'), PT('I45')) == 17 and ctl.delta(PT('LEI_IN'), PT('B_EYIN')) == 45 and
            find('LEI', '西府门验令双扇').at()[0] == world[0], 'LEI', world)
    # 从两座门的闭位相向表皮量净距，连门楼下的 5 m 一起验全段净空盒。
    left=find('EYIN','东太阴门双扇横闩')
    right=find('LEI','西府门验令双扇')
    def check_doors(inner_shift=0):
        m,n=left.at()[2]+inner_shift,right.at()[0]
        w,h=W.roads['THUNDER']['width_m'],W.roads['THUNDER']['clear_m']
        mid=origin('EYIN')[1]
        require(quant(n-m)==45000 and m==origin('EYIN')[0] and n==PT('LEI_IN')[0] and
                W.path('THUNDER')==[PT('LEI_IN'),PT('I45'),origin('EYIN')] and
                all((p.at()[1],p.at()[3],p.height)==(mid-w/2,mid+w/2,h) for p in (left,right)),
                'DOOR_DATUM',(m,n,mid,w,h))
        # x、y、z 为开区间，相切的门墩、梁底和两扇表皮不计入。
        limit=tuple(quant(q) for q in (m,mid-w/2,n,mid+w/2,0,h))
        for q in allparts():
            z=origin(q.b)[2]+q.xyz[2]
            bounds=tuple(quant(k) for k in (*q.at(),z,z+q.height))
            require(any(min(limit[j],bounds[j])<=max(limit[i],bounds[i])
                        for i,j in ((0,2),(1,3),(4,5))),'DOOR_BLOCK',q.id)
        return n-m,w,h
    STATUS['thunder']=check_doors()
    reject('东太阴门扇厚骑轴，侵入雷府门前 90 mm','DOOR_DATUM',lambda:check_doors(.09))
    reject('雷府北移 60 m 侵入轮牧东路', 'LEI_ROAD', lambda: check_lei(translate(world, 0, -60)))
    require(all([origin('LEI')[0]+x, origin('LEI')[1]+y] == PT(k)[:2] for (x, y), k in
                zip(DISPATCH[4:], [W.path('PATROL')[0], 'I42', 'I43', 'B_DRILL'])), 'NORTH_JOIN', '急令支路接点')
    for a, c in list(pairs(DISPATCH))[1:4]:
        line = [(x+origin('LEI')[0], y+origin('LEI')[1]) for x, y in (a, c)]
        for k in B:
            if k != 'LEI':
                require(ctl.edge_box(*line, W.rect('B_'+k)) >= 2.5, 'ORDER_ROAD', k)
    # 东来马沿北墙向西，经虎贲和三台折到 I02。R5 圆角内切整条折线。
    # 至原中心线的最远偏差是角平分点的 R(1-cos(turn/2))，半对角包住正、反向任意姿态。
    route = W.path('HORSE')[:4][::-1]+W.path('TIERS')[::-1][1:]+[PT('I02')]
    turns, arc = [], 5
    offsets = [0.]
    for a, b, c in zip(route, route[1:], route[2:]):
        u = math.atan2(b[1]-a[1], b[0]-a[0])
        v = math.atan2(c[1]-b[1], c[0]-b[0])
        angle = (v-u+pi) % (2*pi)-pi
        offsets.append(arc*math.tan(abs(angle)/2))
        turns.append((arc*(1-cos(angle/2)), b))
    offsets.append(0.)
    for i, (a, c) in enumerate(pairs(route)):
        require(ctl.delta(a, c) >= offsets[i]+offsets[i+1], 'FILLET', i)
    horse = (1.6, 1.6, .625)
    worst = max(turns, key=lambda x: x[0])
    STATUS['horse'] = (min(W.roads[k]['width_m']/2 for k in ('TIERS', 'HORSE', 'POST'))-hypot(1.6, .625)-worst[0], worst[1])
    require(STATUS['horse'][0] >= .5 and ctl.grade(route) <= 8, 'HERD', STATUS['horse'])
    # 北门支路宽 6 m。六列到达后候在南端；先放牧马，再封东西停线放军列（反向相同）。
    hs = box(*NORTH_STOPS['东路'], 3.2, 1.25)
    fs = box(*NORTH_STOPS['北门'], 4.2, 6)
    horse_band = (476, -648-.625, 780, -648+.625)
    column_band = (597.9, -764, 602.1, -620)
    STATUS['phase'] = (ctl.gap(fs, horse_band), ctl.gap(hs, column_band))
    require(min(STATUS['phase']) >= 1 and W.roads['CAMP']['width_m']/2-FORMATION[2] >= .8
            and W.path('BARK')[0] == W.path('HORSE')[0] == W.path('CAMP')[0] == W.path('TIERS')[-1],
            'NORTH_STOP', STATUS['phase'])
    reject('I42 牧马与军列同时穿心', 'CONFLICT',
           lambda: require(ctl.gap(horse_band, column_band) > 0, 'CONFLICT', '十字中心'))
    # 旗、架、值舍实际外轮廓到三台道路净边。
    for p in PARTS['HUBEN']:
        require(min(ctl.edge_box(a, c, p.at()) for a, c in pairs(W.path('TIERS'))) >= 4, 'HUBEN', p.id)


def verify(parts):
    STATUS.clear()
    TESTS.clear()
    rows = [p.row for p in parts]
    check_control()
    check_catalog(rows)
    check_fittings()
    check_standings()
    check_foot()
    check_kinetics()
    check_hall()
    check_water()
    check_water_edges()
    check_docking()
    check_approaches()
    check_north()
    check_terrain()
    bad = copy.deepcopy(rows[0])
    bad['world_cm'][2] += .1
    reject('单件世界高程错 1 mm', 'OBJECT_MM', lambda: ctl.check_objects(W, [bad]))
    bad = dict(rows[0], fade_group=B['LEI']['fade_group']+'_01_WALL')
    reject('上台物件挂入雷府组', 'OBJECT_REF', lambda: ctl.check_objects(W, [bad]))
    require(len(TESTS) >= 20, 'NEGATIVES', len(TESTS))


# ----- 共用制图。画布与 viewBox 均以纸上 mm 计，所有投影显式变换，不靠 CSS 缩放伪造比例。 -----
INK = '#153744'
MUTED = '#43616a'
JADE = '#17675f'
FIR = '#254f4e'
RUST = '#a43c2a'
GOLD = '#9b611c'
BLUE = '#22638a'
WATER = '#a8d8e5'
VIOLET = '#65487a'
PALE = '#e7efec'
GRID = '#b6c6c4'
BORDER = '#789790'
SAND = '#efe2c5'
PAPER = '#fffdf6'
WASH = '#f5f1e6'
LINE = '#56716d'
RED_WOOD = '#ae4b36'
TURQ = '#408b85'
LIGHT = '#fff9ea'
FONTS = 'Microsoft YaHei, Microsoft YaHei UI, SimHei, sans-serif'
XML_NS = '{http://www.w3.org/2000/svg}'


def esc(t):
    return html.escape(str(t), quote=True)


def pts(v):
    return ' '.join(f'{num(x)},{num(y)}' for x, y in v)


def width_hint(text, fs):
    widths = {'.': .33, ' ': .36, ',': .34, '1': .65, '|': .32, 'I': .4, 'i': .36, 'l': .36, 'M': 1., 'W': 1.15}
    return fs*sum(widths.get(c, 1.04 if ord(c) > 127 else .76) for c in str(text))


def hits_seg(a, b, rect, margin=0):
    lo, hi = 0., 1.
    for i in (0, 1):
        d, l, r = b[i]-a[i], rect[i]-margin, rect[i+2]+margin
        if abs(d) < 1e-9:
            if not l <= a[i] <= r:
                return False
        else:
            u, v = (l-a[i])/d, (r-a[i])/d
            lo = max(lo, min(u, v))
            hi = min(hi, max(u, v))
            if lo > hi:
                return False
    return True


def cells(rect, unit=32):
    return itertools.product(range(floor(rect[0]/unit), floor(rect[2]/unit)+1),
                             range(floor(rect[1]/unit), floor(rect[3]/unit)+1))


class Panel:
    """局部纸面图框。索引原生线段，先为待注地物找不压图的字位，再用 Edge 独立复量。"""
    def __init__(self, page, rect, tag, title='', subtitle='', theme=JADE):
        self.page = page
        self.x, self.y, self.w, self.h = rect
        self.tag = str(tag)
        self.data = []
        self.lines = defaultdict(list)
        self.texts = []
        self.labels = []
        self.zone = [self.x, self.y, self.x+self.w, self.y+self.h]
        page.panels.append(self)
        if title:
            self.rect(.4, .4, self.w-.8, self.h-.8, PAPER, BORDER, .56, 'frame')
            self.rect(.8, .8, self.w-1.6, 20, PALE, None)
            self.rect(.8, .8, 27, 20, theme, None)
            self.text(14.3, 10.5, tag, 6.1, LIGHT, 'middle', 700)
            self.text(34, 10.5, title, 6.6, INK, 'start', 700)
            if subtitle:
                self.text(self.w-7, 10.5, subtitle, 4.9, theme, 'end', 600)
            self.line(.5, 21, self.w-.5, 21, BORDER, .43, 'frame')

    def text(self, x, y, t, fs=5, colour=INK, anchor='middle', weight=400):
        t = str(t)
        width = width_hint(t, fs)
        a = x-{'middle': .5, 'end': 1, 'start': 0}[anchor]*width
        self.texts.append((a-.7, y-.85*fs-.5, a+width+.7, y+.85*fs+.5))
        self.data.append(f'<text x="{num(self.x+x)}" y="{num(self.y+y+.34*fs)}" font-size="{num(fs)}" '
                         f'font-weight="{weight}" fill="{colour}" text-anchor="{anchor}">{esc(t)}</text>')

    def label(self, x, y, t, fs=5, colour=INK, priority=1, near=0):
        self.labels.append((priority, x, y, str(t), fs, colour, near))

    def style(self, fill, colour, sw, role, dash, opacity):
        stroke = f'stroke="{colour}" stroke-width="{num(sw)}" data-check="{role}"' if colour else 'stroke="none"'
        if dash:
            stroke += f' stroke-dasharray="{dash}"'
        if opacity != 1:
            stroke += f' opacity="{num(opacity)}"'
        return f'fill="{fill or "none"}" {stroke}'

    def index(self, seq, sw):
        for a, b in pairs(seq):
            l, r = sorted((a[0], b[0]))
            t, u = sorted((a[1], b[1]))
            for key in cells((l-sw, t-sw, r+sw, u+sw)):
                self.lines[key].append((a, b, sw/2))

    def rect(self, x, y, w, h, fill=None, stroke=LINE, sw=.45, role='building', dash='', opacity=1):
        require(min(w, h) > 0, 'SVG_RECT', (self.tag, x, y, w, h))
        if stroke:
            self.index([(x, y), (x+w, y), (x+w, y+h), (x, y+h), (x, y)], sw)
        self.data.append(f'<rect x="{num(self.x+x)}" y="{num(self.y+y)}" width="{num(w)}" height="{num(h)}" '
                         f'{self.style(fill, stroke, sw, role, dash, opacity)}/>')

    def poly(self, seq, fill=None, stroke=LINE, sw=.45, role='building', dash='', opacity=1, close=True):
        points = list(seq)
        if stroke:
            self.index(points+points[:1] if close else points, sw)
        el = 'polygon' if close else 'polyline'
        self.data.append(f'<{el} points="{pts((self.x+x, self.y+y) for x, y in points)}" '
                         f'{self.style(fill, stroke, sw, role, dash, opacity)}/>')

    def path(self, seq, colour=LINE, sw=.45, role='building', dash='', opacity=1):
        self.poly(seq, None, colour, sw, role, dash, opacity, False)

    def line(self, x, y, a, b, colour=LINE, sw=.45, role='building', dash=''):
        self.path([(x, y), (a, b)], colour, sw, role, dash)

    def oval(self, x, y, r, d=None, fill=None, stroke=LINE, sw=.4, role='building'):
        d = r if d is None else d
        if stroke:
            self.index([(x+r*cos(i*pi/18), y+d*sin(i*pi/18)) for i in range(37)], sw+.008*max(r, d))
        self.data.append(f'<ellipse cx="{num(self.x+x)}" cy="{num(self.y+y)}" rx="{num(r)}" ry="{num(d)}" '
                         f'{self.style(fill, stroke, sw, role, "", 1)}/>')

    def arrow(self, a, b, color=JADE, sw=.64, head=4, both=False):
        self.path([a, b], color, sw, 'leader')
        for (x, y), (p, q) in ([(a, b), (b, a)] if both else [(a, b)]):
            ang = math.atan2(q-y, p-x)
            self.poly([(p, q)]+[(p-head*cos(ang+i*.38), q-head*sin(ang+i*.38)) for i in (-1, 1)], color, None)

    def dimx(self, x, a, y, value, ext=None, fs=4.3, ink=GOLD, below=False, offset=0):
        mid = (x+a)/2+offset
        self.line(x, y, a, y, ink, .34, 'dimension')
        for i in (x, a):
            self.line(i, y-2.4, i, y+2.4, ink, .31, 'dimension')
            self.line(i-1.7, y+1.7, i+1.7, y-1.7, ink, .63, 'dimension')
            if ext is not None:
                self.line(i, y, i, ext, ink, .26, 'dimension')
        self.text(mid, y+(1 if below else -1)*(fs*.85+1.1), value, fs, ink, weight=600)

    def dimy(self, x, y, a, value, ext=None, fs=4.3, ink=GOLD, left=False):
        self.line(x, y, x, a, ink, .34, 'dimension')
        for i in (y, a):
            self.line(x-2.2, i, x+2.2, i, ink, .32, 'dimension')
            self.line(x-1.7, i+1.7, x+1.7, i-1.7, ink, .62, 'dimension')
            if ext is not None:
                self.line(x, i, ext, i, ink, .26, 'dimension')
        self.text(x+(-3 if left else 3), (y+a)/2, value, fs, ink, 'end' if left else 'start', 600)

    def bar(self, x, y, scale, count=5, step=1):
        unit = 1000/scale*step
        for i in range(count):
            self.rect(x+i*unit, y, unit, 3.5, INK if i % 2 == 0 else LIGHT, INK, .3, 'scale')
        for i in (0, count):
            self.text(x+unit*i, y-4.5, str(i*step)+(' m' if i else ''), 4.3, INK, weight=600)
        self.text(x+unit*count/2, y+9, f'1∶{scale}', 4.5, JADE, weight=600)

    def note(self, x, y, rows, *, size=5.2, dy=10, colour=MUTED):
        for i, msg in enumerate(rows):
            if isinstance(msg, tuple):
                string, col = msg
                self.text(x, y+dy*i, string, size, col, 'start', 700)
            elif msg:
                self.text(x, y+dy*i, msg, size, colour, 'start')

    def table(self, x, y, widths, header, rows, height=11, fs=4.6, left=(), accent=(0,)):
        w = sum(widths)
        for i, row in enumerate([header]+list(rows)):
            require(len(row) == len(widths), 'TABLE', row)
            top = y+i*height
            self.rect(x, top, w, height, FIR if not i else WASH if i % 2 else PALE, None)
            offset = x
            for j, (value, width) in enumerate(zip(row, widths)):
                col = LIGHT if not i else RUST if j in accent else INK
                align = 'start' if j in left else 'middle'
                f = min(fs, fs*(width-4)/max(width_hint(str(value), fs), .01))
                require(f >= 3.18, 'TABLE_FONT', (self.tag, value, f, width))
                self.text(offset+(3 if align == 'start' else width/2), top+height/2, value, f, col, align,
                          700 if not i or j in accent else 400)
                offset += width

    def tag_part(self, p):
        self.data.append(f'<g data-part="{p.id}" data-shape="{p.kind}"><title>{p.id} · {esc(p.name)} · '
                         f'{joinxyz(p.row["size_mm"], " × ")} mm · {esc(p.row["note"])}</title>')

    def free(self, r):
        if not (r[0] > 3 and r[1] > 24 and r[2] < self.w-3 and r[3] < self.h-3):
            return False
        if any(a < r[2] and c > r[0] and b < r[3] and d > r[1] for a, b, c, d in self.texts):
            return False
        return not any(hits_seg(a, b, r, sw) for key in cells(r) for a, b, sw in self.lines[key])

    def place(self):
        for _, x, y, t, fs, col, near in sorted(self.labels, key=lambda q: q[0]):
            width = width_hint(t, fs)+2.3
            high = 1.65*fs+1.5
            best = None
            for i in range(70):
                rad = i*2.4+near
                for k in range(1 if not rad else 16):
                    ang = pi/2*(k % 4-1)+pi/8*(k//4)
                    u, v = x+rad*cos(ang), y+rad*sin(ang)
                    r = box(u, v, width, high)
                    if not self.free(r):
                        continue
                    lead = None
                    if rad >= 7:
                        t0 = max(abs(u-x)/(width/2+.65), abs(y-v)/(high/2+.65))
                        if t0 > 1.05:
                            end = u+(x-u)/t0, v+(y-v)/t0
                            if any(hits_seg((x, y), end, q, .6) for q in self.texts):
                                continue
                            lead = end
                    best = u, v, lead
                    break
                if best:
                    break
            require(best, 'PLACE', (self.tag, t, x, y))
            u, v, lead = best
            if lead:
                self.path([(x, y), lead], col, .34, 'leader')
                self.rect(x-.65, y-.65, 1.3, 1.3, col, None)
            self.text(u, v, t, fs, col, weight=700)
        self.labels.clear()

    def encode(self):
        self.place()
        return f'<g id="panel-{self.tag}" data-panel="{joinxyz(self.zone, " ")}">\n'+'\n'.join(self.data)+'\n</g>'


class Page:
    def __init__(self, number, width, height, scope):
        self.no, self.w, self.h = number, width, height
        self.code = f'TG-B-{number:03d}'
        self.panels = []
        self.title = SHEETS[number]
        p = Panel(self, (0, 0, width, height), 'title')
        p.rect(.4, .4, width-.8, height-.8, '#edece3', INK, .7, 'frame')
        p.rect(0, 0, width, 65, INK, None)
        p.rect(16, 11, 42, 42, RUST, None)
        p.text(37, 31, '太微', 13, LIGHT, weight=700)
        p.text(73, 23.4, self.title, 17, LIGHT, 'start', 700)
        p.text(74, 46.5, 'K8   /   钟山天庭     ·     地理构造     /     '+scope, 7.1, '#c8e5dd', 'start', 500)
        p.text(width-408, 21.6, 'L_TG_TaiWei    /    PAL    /    '+D['contract_version'], 8.6, '#ffdc9a', 'start', 600)
        p.text(width-408, 44, f'原幅 {width} × {height} mm   ·   平面北上   ·   +X 东   +Y 南   +Z 上', 5.9, LIGHT, 'start')
        p.rect(width-183, 10, 118, 44, '#204958', '#75a59e', .5, 'frame')
        p.text(width-124, 31.5, self.code, 15.8, LIGHT, weight=700)
        p.poly([(width-36, 8), (width-47, 42), (width-36, 36)], '#efbf68', None)
        p.poly([(width-36, 8), (width-25, 42), (width-36, 36)], LIGHT, None)
        p.text(width-36, 52, 'N  北', 6.5, LIGHT, weight=700)
        p.rect(0, height-25, width, 25, INK, None)
        p.text(17, height-12.5, '施工放样   /   构件尺寸 mm，标高与总图坐标 m。按原幅 100% 输出，缩印请读分图图尺。', 5.9, LIGHT, 'start', 600)
        p.text(width-20, height-12.5, f'{self.code}     ·     {DIGEST[:12]}     /     {number:02}   OF   05', 6.5, '#ddede7', 'end', 700)

    def panel(self, x, y, w, h, tag, title, sub='', theme=JADE):
        require(x >= 8 and y >= 70 and x+w <= self.w-8 and y+h <= self.h-30, 'PANEL', (tag, x+w, y+h))
        for prev in self.panels[1:]:
            require(ctl.gap(prev.zone, (x, y, x+w, y+h)) >= 4, 'PANEL_OVERLAP', (prev.tag, tag))
        return Panel(self, (x, y, w, h), tag, title, sub, theme)

    def svg(self):
        data = '\n'.join(p.encode() for p in self.panels)
        svg = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}mm" height="{self.h}mm" '
               f'viewBox="0 0 {self.w} {self.h}" font-family="{FONTS}" role="img" aria-labelledby="title desc" '
               'stroke-linecap="round" stroke-linejoin="round" lang="zh-CN">\n'
               f'<title id="title">{self.code} {self.title}</title>\n'
               '<desc id="desc">天宫施工放样。按各分图图尺量取，单件轮廓带清册编号与尺寸，悬停查阅。</desc>\n'
               f'<metadata>source {DIGEST} | {ZONE} | {LEVEL} | PAL</metadata>\n'+data+'\n</svg>\n')
        root = ET.fromstring(svg)
        ids = [e.get('id') for e in root.iter() if e.get('id')]
        require(len(ids) == len(set(ids)), 'XML', self.code)
        return svg


class View:
    """纸上原点与模型比例。平面朝南为 +y，立剖采用 z 向上。"""
    def __init__(self, p, x, y, scale=100, section=False, exaggerate=1):
        self.p, self.x, self.y, self.scale = p, x, y, scale
        self.u = 1000/scale
        self.v = self.u*(-1 if section else 1)*exaggerate

    def X(self, x):
        return self.x+x*self.u

    def Y(self, y):
        return self.y+y*self.v

    def xy(self, x, y):
        return self.X(x), self.Y(y)

    def line(self, a, b, *args, **kw):
        self.p.line(*self.xy(*a), *self.xy(*b), *args, **kw)

    def path(self, data, *args, **kw):
        self.p.path([self.xy(*q) for q in data], *args, **kw)

    def poly(self, data, *args, **kw):
        self.p.poly([self.xy(*q) for q in data], *args, **kw)

    def rect(self, coords, *args, **kw):
        a, b, c, d = coords
        x, y = self.xy(a, b)
        w, h = self.xy(c, d)
        self.p.rect(min(x, w), min(y, h), abs(x-w), abs(y-h), *args, **kw)

    def oval(self, x, y, rx, ry=None, *args, **kw):
        self.p.oval(*self.xy(x, y), rx*self.u, (rx if ry is None else ry)*abs(self.v), *args, **kw)

    def note(self, x, y, text, *args, **kw):
        self.p.label(*self.xy(x, y), text, *args, **kw)

    def arrow(self, a, b, *args, **kw):
        self.p.arrow(self.xy(*a), self.xy(*b), *args, **kw)


def axes(v, xs, ys, bounds, *, fs=4.25, projection=True, total=True, cut=None):
    """尺寸线不穿字。轴号标在北、西两侧，南、东侧可附剖视方向。"""
    p = v.p
    x, y, a, c = bounds
    left, top, right, bottom = v.X(x), v.Y(y), v.X(a), v.Y(c)
    for i, u in enumerate(xs, 1):
        X = v.X(u)
        if projection:
            p.line(X, top-6, X, bottom+4, '#98b3ae', .28, 'axis', '5 2 1 2')
        p.oval(X, top-12, 5.1, fill=PAPER, stroke=RUST, sw=.44, role='axis')
        p.text(X, top-12, i, 3.65, RUST, weight=600)
    for i, w in enumerate(ys):
        Y = v.Y(w)
        if projection:
            p.line(left-6, Y, right+4, Y, '#98b3ae', .28, 'axis', '5 2 1 2')
        p.oval(left-12, Y, 5.1, fill=PAPER, stroke=RUST, sw=.44, role='axis')
        p.text(left-12, Y, chr(65+i), 3.75, RUST, weight=600)
    for r, t in pairs(xs):
        span = v.X(t)-v.X(r)
        f = min(fs, (span-2)/3.6)
        require(f >= 3.3, 'AXIS_DENSE', (r, t))
        p.dimx(v.X(r), v.X(t), top-23, quant(t-r), top-18.5, f)
    for r, t in pairs(ys):
        p.dimy(left-24, v.Y(r), v.Y(t), quant(t-r), left-18, fs, left=True)
    if total:
        p.dimx(left, right, top-39, quant(a-x), top-31, fs+.55)
        p.dimy(right+(63 if v.p.tag in ('06','07') and v.p.page.no == 4 else 13), top, bottom, quant(c-y), right+6, fs+.55)
    if cut is not None:
        q, r = cut
        X, Y = v.X(q), v.Y(r)
        for ax, label in [(left-5, 'B'), (right+5, 'B')]:
            # 剖切符号用外侧短线与三角，剖线不盖住物件。
            sign = -1 if ax < left else 1
            p.line(ax, Y, ax+sign*8, Y, INK, 1.1, 'section')
            p.arrow((ax, Y+7), (ax, Y), INK, .7, 3.2)
            p.label(ax, Y-5, label, 4.6, INK, 0)
        for ay in (top-4, bottom+4):
            sign = -1 if ay < top else 1
            p.line(X, ay, X, ay+sign*8, INK, 1.1, 'section')
            p.arrow((X-7, ay), (X, ay), INK, .7, 3.2)
            p.label(X+5, ay, 'A', 4.6, INK, 0)


def detail_mesh(v, item, r, fine=True):
    """用物件自身长、进深建立旋转局部轮廓，避免竖架、横架的深度互换两次。"""
    x, y, a, c = r
    cx, cy = (x+a)/2, (y+c)/2
    l, w = (i/1000 for i in item.row['size_mm'][:2])
    k, yaw = item.kind, item.row['yaw_deg']*pi/180
    ca, sa = cos(yaw), sin(yaw)
    lw = max(.16, min(.55, min(l, w)*v.u*.039))
    fill = {'seat': '#edcb83', 'desk': '#d5a87c', 'banner': '#c86b49', 'screen': '#aac6bb',
            'shelf': '#d4b383', 'altar': '#f2dca4', 'stele': '#bdc9c2', 'marker': '#99bcac',
            'tea': '#dfa971', 'seal': '#cca969', 'whip': '#dba555', 'sand': '#dfc497'}.get(k, '#dbb072')
    edge = RUST if k in ('seat', 'banner', 'altar', 'drum') else '#66452e'
    if k == 'seat' and '礼座' in item.name:
        fill = {'黄': '#f2cb67', '青': '#91c9bb', '朱': '#d47661', '白': '#fffef8', '玄': '#78869a'}[item.row['material_group'][0]]

    def uv(u, z):
        return cx+l*u*ca-w*z*sa, cy+l*u*sa+w*z*ca

    def poly(data, f=fill, e=edge, sw=lw):
        v.poly([uv(*q) for q in data], f, e, sw, 'furniture')

    def path(data, e=edge, sw=lw):
        v.path([uv(*q) for q in data], e, sw, 'furniture')

    def line(i, j, a, b, col=edge, sw=lw):
        path([(i, j), (a, b)], col, sw)

    def circ(i, j, radius, f=fill, col=edge):
        v.oval(*uv(i, j), min(l, w)*radius, None, f, col, lw, 'furniture')

    def frame(left, top, right, bottom, f=fill, e=edge):
        poly([(left, top), (right, top), (right, bottom), (left, bottom)], f, e)

    def octagon(rx=.5, ry=.5, f=fill):
        poly([(-rx*.62, -ry), (rx*.62, -ry), (rx, -ry*.62), (rx, ry*.62),
              (rx*.62, ry), (-rx*.62, ry), (-rx, ry*.62), (-rx, -ry*.62)], f)

    if k in ('desk', 'tea', 'bench', 'seal'):
        poly([(-.5, -.5), (-.44, -.42), (.44, -.42), (.5, -.5), (.5, .5), (.44, .42), (-.44, .42), (-.5, .5)])
        frame(-.425, -.32, .425, .32, '#f6ddb3')
        if k == 'tea':
            circ(-.2, .04, .2, PAPER)
            circ(.18, -.11, .095, PAPER)
            circ(.28, .14, .08, PAPER)
        elif k == 'seal':
            frame(-.18, -.22, .18, .22, RED_WOOD)
            circ(.28, -.04, .115, STONE_FILL)
        elif k == 'desk':
            frame(-.29, -.23, -.04, .22, PAPER)
            line(-.24, -.14, -.24, .12, GOLD)
            frame(.22, -.14, .33, .2, FIR)
        else:
            for d in (-.33, .33):
                line(d, -.3, d, .3)
    elif k == 'seat':
        poly([(-.5, .47), (-.5, -.24), (-.32, -.44), (0, -.5), (.32, -.44), (.5, -.24), (.5, .47),
              (.39, .5), (.33, .34), (-.33, .34), (-.39, .5)])
        frame(-.32, -.2, .32, .29, '#ffedbc')
        path([(-.43, .3), (-.43, -.17), (-.25, -.33), (0, -.38), (.25, -.33), (.43, -.17), (.43, .3)])
        for d in (-.41, .41):
            circ(d, .29, .075, GOLD)
        poly([(-.11, 0), (0, -.13), (.11, 0), (0, .13)], GOLD, None)
    elif k in ('shelf', 'rack', 'screen'):
        frame(-.5, -.5, .5, .5, '#bb8763' if k == 'rack' else fill)
        frame(-.485, -.35, .485, .36, '#fff4d9' if k != 'screen' else FIR)
        count = 12 if l > 8 else 6 if l > 3 else 4
        for i in range(count+1):
            q = -.48+.96*i/count
            line(q, -.32, q, .34, edge)
        if k == 'rack':
            for i in range(count):
                circ(-.48+.96*(i+.5)/count, 0, .12, INK)
    elif k == 'sand':
        octagon()
        frame(-.43, -.39, .43, .39, '#ece2be')
        for j in range(3):
            path([(-.38, .19-j*.1), (-.25, -.08-j*.09), (-.11, .15-j*.08),
                  (.13, -.12-j*.08), (.23, .06-j*.09), (.36, -.05-j*.08)], JADE, lw*.8)
        for i in (-1, 0, 1):
            circ(i*.25, .22, .05, RUST)
    elif k == 'whip':
        frame(-.5, -.48, .5, .48, FIR)
        for j in (-1, 1):
            path([(-.42, j*.22), (.26, j*.22), (.34, .06*j), (.43, j*.25)], '#eeca77', lw*2.6)
            for i in range(9):
                line(-.25+.055*i, .11*j, -.25+.055*i, j*.34, GOLD)
    elif k == 'stele':
        octagon()
        frame(-.37, -.18, .37, .18, '#e2e6d4', FIR)
    elif k == 'marker':
        poly([(-.5, -.31), (-.38, -.5), (.38, -.5), (.5, -.31), (.5, .32), (.37, .5), (-.37, .5), (-.5, .32)], fill, JADE)
        if min(l, w)*v.u > 4:
            line(-.22, 0, .22, 0, JADE)
    elif k == 'altar':
        for i in (0, .06, .125):
            if item.param == 'round':
                circ(0, 0, .5-i, fill if not i else '#f7eed7')
            else:
                octagon(.5-i, .5-i, fill if i != .06 else '#c69142')
    elif k == 'banner':
        octagon()
        circ(0, 0, .32, '#ffd37d')
        circ(0, 0, .16, RUST)
        for i in (-1, 1):
            line(0, i*.15, 0, i*.47)
            line(i*.15, 0, i*.47, 0)
    elif k in ('ding', 'bell', 'drum'):
        if k == 'ding':
            for angle in (pi/2, pi*7/6, pi*11/6):
                circ(.36*cos(angle), .4*sin(angle), .1, FIR)
            for s in (-1, 1):
                frame(.32*s, -.12, .5*s, .12, '#f0c56c')
            circ(0, 0, .423, '#c58f45')
            circ(0, 0, .345, FIR)
            circ(0, 0, .258, '#dfb658')
        else:
            frame(-.5, -.5, -.36, .5)
            frame(.36, -.5, .5, .5)
            circ(0, 0, .43, RUST if k == 'drum' else JADE)
            circ(0, 0, .33, '#ffe9aa')
            for i in range(10):
                t = pi*i/5
                circ(.38*min(w/l, 1)*cos(t), .38*min(l/w, 1)*sin(t), .024, PAPER)
            if k == 'bell':
                line(-.48, 0, .48, 0, GOLD, 2*lw)
                circ(0, 0, .125, RUST)
    elif k == 'armillary':
        for q, f in [(.5, '#ede0b9'), (.46, '#b78f57'), (.405, '#f5edd4')]:
            circ(0, 0, q, f)
        for j in range(24):
            t = j*pi/12
            line(.42*cos(t), .42*sin(t), .485*cos(t), .485*sin(t), FIR)
        for theta in (0, pi/2, pi/4):
            path([(.4*cos(t)*cos(theta)-.11*sin(t)*sin(theta), .4*cos(t)*sin(theta)+.11*sin(t)*cos(theta))
                  for t in (k*pi/36 for k in range(73))], JADE, lw*1.4)
        circ(0, 0, .065, RUST)
    elif k == 'crane':
        circ(0, .1, .36, '#b9b493')
        poly([(-.4, .5), (-.46, .13), (-.29, -.15), (-.05, -.24), (.23, -.17), (.45, .02),
              (.5, .29), (.18, .16), (.04, .48), (-.13, .29)], '#87aa99', FIR)
        path([(0, .1), (.12, -.21), (-.13, -.28), (-.19, -.4), (-.04, -.43)], FIR, lw*2.6)
        poly([(-.12, -.46), (-.09, -.39), (.49, -.5)], '#cda252')
        circ(-.12, -.42, .078, RUST)
        for q in (-.36, -.25, -.14, -.03):
            line(q, .06, q-.05, .24, FIR)
    else:
        octagon()


STONE_FILL = '#dddaca'


def draw_part(v, item, parent=None, rect=None):
    p = v.p
    x, y, a, c = rect if rect is not None else item.at(parent)
    w, h = a-x, c-y
    cx, cy = (x+a)/2, (y+c)/2
    k, param = item.kind, item.param
    p.tag_part(item)
    if k == 'oblique':
        ox, oy, _ = origin(item.b)
        rx, ry, _ = origin(parent) if parent else (0,0,0)
        v.poly([(ox+i-rx, oy+j-ry) for i,j in param], FIR, INK, .42, 'wall')
    elif k in ('wall', 'cap', 'zone', 'pave', 'roof', 'rail', 'platform', 'slope', 'bridge', 'pontoon', 'tent'):
        fill, stroke, sw, role, dash = {
            'wall': (FIR, INK, .72, 'wall', ''), 'cap': (None, MUTED, .25, 'overhead', '2 1.4'),
            'pave': (WASH, '#ad9c7b', .5, 'floor', ''), 'platform': (SAND, GOLD, .56, 'floor', ''),
            'zone': ('#e4eee4', BORDER, .36, 'court', ''), 'roof': (None, JADE, .55, 'roof', '5 2 1 2'),
            'rail': ('#dce2dd', FIR, .39, 'rail', ''), 'slope': ('#e9c578', GOLD, .63, 'stairs', ''),
            'bridge': ('#f6e8c1', INK, .66, 'bridge', ''), 'pontoon': ('#f0d7ad', GOLD, .45, 'bridge', ''),
            'tent': (LIGHT, FIR, .92, 'building', '')}[k]
        v.rect((x, y, a, c), fill, stroke, sw, role, dash)
        if k == 'rail':
            n = max(1, round(max(w, h)/2))
            d = min(w, h)*.92
            for j in range(n):
                q = (j+.5)/n
                v.rect(box(x+q*w if w > h else cx, cy if w > h else y+h*q, d, d), BORDER, FIR, .18, 'rail')
        if k == 'slope':
            for t in (-.22, .22):
                v.path([(cx+(t+.07*sin(i*pi/4))*w, y+h*(.1+.8*i/24)) for i in range(25)], GOLD, .63)
            v.poly([(cx-.4, cy), (cx, y+.5), (cx+.4, cy), (cx, c-.5)], '#fff1c5', GOLD, .42)
        if k == 'tent':
            # 三面墙与敞口朝向按值守动线安排。
            if item.b in ('HUBEN', 'LEI'):
                v.path([(a, y), (x, y), (x, c), (a, c)], INK, 2.1, 'wall')
                for q in (.1, .9):
                    v.oval(a-.45, y+q*h, .28, None, RED_WOOD)
            else:
                v.path([(x, c), (x, y), (a, y), (a, c)], INK, 2.1, 'wall')
                for q in (.1, .35, .65, .9):
                    v.oval(x+w*q, c-.4, .3, None, RED_WOOD)
    elif k == 'liftbar':
        v.rect((x, y, a, c), RUST, INK, .33, 'door')
        for u in range(-4,5):
            v.line((cx+u,y),(cx+u,c),GOLD,.24,'door')
    elif k == 'step':
        n, up = param
        v.rect((x, y, a, c), '#f2e7ce', LINE, .53, 'stairs')
        horiz = up in 'EW'
        for i in range(1, n):
            q = i/n
            if horiz:
                v.line((x+q*w, y), (x+q*w, c), LINE, .32, 'stairs')
            else:
                v.line((x, y+q*h), (a, y+q*h), LINE, .32, 'stairs')
        dx, dy = {'N': (0, -1), 'S': (0, 1), 'W': (-1, 0), 'E': (1, 0)}[up]
        v.arrow((cx-dx*w*.36, cy-dy*h*.36), (cx+dx*w*.36, cy+dy*h*.36), RUST, .63, min(3.5, max(w, h)*v.u*.14))
    elif k == 'plinth':
        v.rect((x, y, a, c), '#ddd7c1', INK, .47, 'post')
        v.oval(cx, cy, w*.443, None, LIGHT, GOLD, .32, 'post')
    elif k == 'column':
        v.oval(cx, cy, w/2, None, RED_WOOD, INK, .44, 'post')
        if v.u*w > 6:
            v.oval(cx, cy, w*.29, None, None, '#ebbb76', .34, 'post')
    elif k in ('door', 'window', 'sliding', 'leaf', 'sill'):
        vertical = item.row['yaw_deg'] % 180 != 0
        length = h if vertical else w
        if k in ('leaf', 'sill'):
            v.rect((x, y, a, c), RUST if k == 'leaf' else None, RUST if k == 'leaf' else VIOLET, .5,
                   'door', '' if k == 'leaf' else '2 1')
            if k == 'leaf':
                side, direct = param
                origin_x = cx+side*w/2
                start = cy-direct*h/2
                arc = [(origin_x-side*h*cos(j*pi/48), start+direct*h*sin(j*pi/48)) for j in range(25)]
                v.path(arc, RUST, .43, 'door', '2 1')
                v.line((origin_x, start), arc[0], RUST, .37, 'door', '2 1')
        elif k == 'door':
            def loc(t, d):
                return (cx+d, cy+t) if vertical else (cx+t, cy+d)
            v.rect((x, y, a, c), None, RUST, .46, 'door', '2 1')
            for s in (-1, 1):
                base = s*length/2
                v.path([loc(base*(1-cos(i*pi/48)), param*length/2*sin(i*pi/48)) for i in range(25)],
                       RED_WOOD, .38, 'door', '2 1')
                v.line(loc(base, 0), loc(base, param*length/2), RUST, 1.27, 'door')
        else:
            v.rect((x, y, a, c), '#d4eeea' if k == 'window' else '#fae3ba', BLUE if k == 'window' else RUST, .4, 'door')
            count = 8 if k == 'window' else 2
            for i in range(1, count):
                f = i/count
                v.line((x, y+f*h) if vertical else (x+f*w, y), (a, y+f*h) if vertical else (x+f*w, c),
                       BLUE if k == 'window' else RUST, .33, 'door')
            if k == 'sliding':
                for s in (-1, 1):
                    d = s*length*.39
                    v.arrow((cx, cy), (cx if vertical else cx+d, cy+d if vertical else cy), RUST, .43, 1.9)
    else:
        detail_mesh(v, item, (x, y, a, c))
    p.data.append('</g>')


def layers(v, parents, ref, select=None):
    rank = {'pave': 0, 'zone': 1, 'platform': 2, 'tent': 3, 'wall': 4, 'cap': 5, 'step': 6, 'roof': 10,
            'plinth': 7, 'column': 8, 'altar': 6, 'door': 6, 'sill': 6}
    group = [q for b in parents.split() for q in PARTS[b] if not select or select(q)]
    for q in sorted(group, key=lambda t: rank.get(t.kind, 9)):
        draw_part(v, q, ref)


def item_labels(v, b, names, ref=None, fs=5.2):
    for pair in names:
        title, label, *etc = pair if isinstance(pair, tuple) else (pair, pair)
        obj = find(b, title)
        x, y, a, c = obj.at(ref or b)
        v.note((x+a)/2, (y+c)/2, label, fs, etc[0] if etc else RUST)


# ----- 立面、剖面与物件大样 -----
def eaves(v, radius, bottom, top, ridge_ratio=.56, cut=False, upper=True):
    """按檐口、脊标高与歇曲分段起翘。切面给椽栿，外视给顺水瓦垄。"""
    ridge = radius*ridge_ratio
    rise = top-bottom
    def roofline(t):
        return bottom+rise*(.035+.84*(1-t)**1.63+.082*t**8)
    def point(t, s):
        return (ridge+t*(radius-ridge))*s, roofline(t)
    edge = INK if cut else '#234846'
    # 屋面不以单三角形代替。两坡收山、脊兽、滴水和檐下层分开。
    outside = [point(i/32, -1) for i in range(32, -1, -1)]+[point(i/32, 1) for i in range(33)]
    if cut:
        inner = [(x, z-min(.42, rise*.08)) for x, z in reversed(outside)]
        v.poly(outside+inner, '#c18a62', edge, .8, 'section')
        for s in (-1, 1):
            for j in (3, 9, 15, 21, 27):
                x, z = point(j/32, s)
                v.oval(x, z-.42, .15, None, SAND, INK, .35, 'section')
        for t in (.27, .54, .78):
            end = ridge+t*(radius-ridge)
            z = roofline(t)-.5
            v.rect((-end, z-.25, end, z), '#bd6f47', edge, .46, 'section')
            for s in (-1, 1):
                x = s*end*.6
                v.line((x, bottom), (x, z), GOLD, 1.3, 'section')
    else:
        foot = [(i*radius/32, bottom+.07+rise*.06*(abs(i)/32)**6) for i in range(32, -33, -1)]
        v.poly(outside+foot, '#577f79' if upper else '#709089', edge, .7, 'building')
        intervals = max(12, round(radius*2.2))
        for i in range(-intervals, intervals+1):
            t = i/intervals
            v.path([(t*ridge, roofline(0)), (t*(ridge+.4*(radius-ridge)), bottom+rise*.35),
                    (t*radius*.88, bottom+rise*.13), (t*radius, bottom+.11+rise*.06*abs(t)**6)],
                   '#aac3b4', .32, 'tile')
        for i in range(-intervals, intervals+1):
            t = i/intervals
            v.oval(t*radius, bottom+.08+rise*.06*abs(t)**6, .13, .105, '#e2b365', edge, .24, 'tile')
        for s in (-1, 1):
            v.path([point(i/32, s) for i in range(33)], '#c49c5d', 1.12, 'tile')
    if upper:
        v.rect((-ridge, top-.135*rise, ridge, top-.07*rise), '#b98344', INK, .45, 'ridge')
        for s in (-1, 1):
            v.poly([(s*(ridge-.38), top-rise*.09), (s*ridge, top), (s*(ridge+.46), top-.13),
                    (s*(ridge+.25), top-rise*.12)], '#c4934a', INK, .4, 'ridge')


def bracket(v, x, z, span=1):
    for i, (dx, dy, height) in enumerate(((.41, 0, .2), (.74, .2, .18), (.55, .38, .17), (1.02, .55, .17))):
        v.rect((x-dx*span, z+dy, x+dx*span, z+dy+height), '#d9a058' if i % 2 else RED_WOOD, INK, .38, 'bracket')


def project_face(v, b, axis, plane, reference=0, centre=0, unit=''):
    """由平面已扣洞的墙、槛、窗、过梁和扇正投影。axis 为横坐标在平面中的下标。"""
    members = [q for q in PARTS[b] if q.kind in ('wall','cap','sliding','door','window')
               and q.row['yaw_deg'] % 180 == axis*90 and abs(q.xyz[1-axis]-plane) < .0001
               and unit in q.id]
    require(members, 'FRONT', (b, plane, unit))
    for q in members:
        span = q.wh[axis]
        x = q.xyz[axis]-centre
        a, c = x-span/2, x+span/2
        z = q.xyz[2]-reference
        top = z+q.height
        if q.kind == 'window':
            v.rect((a,z,c,top), '#d2e4d7', FIR, .62, 'window')
            count = max(3, round(span/.26))
            for i in range(1, count):
                t = a+span*i/count
                v.line((t,z), (t,top), FIR, .34, 'window')
            v.line((a,top-.42), (c,top-.42), FIR, .64, 'window')
        elif q.kind in ('door','sliding'):
            v.rect((a,z,c,top), '#80422f', INK, .6, 'door')
            v.line((x,z), (x,top), GOLD, .52, 'door')
            for i in (-4,-3,-2,-1,1,2,3,4):
                for j in range(1,7):
                    v.oval(x+span*i/10, z+j*q.height/7, .052, None, '#f4ca78', None)
        elif q.kind == 'cap':
            v.rect((a,z,c,top), '#c58455', FIR, .46, 'building')
            v.line((a,z+.12), (c,z+.12), FIR, .35, 'building')
        else:
            v.rect((a,z,c,top), '#eddfcc', LINE, .35, 'building')
            v.rect((a,z,c,z+min(.33,q.height)), STONE_FILL, LINE, .29, 'building')


def timber_view(v, radius, grid, beam, peak, *, base=0, cut=False, front=True, double=True, hall='',
                gate=5.4, high=None, foot=.28, plumb=True, dim=True, floor_z=0, face=None, base_radius=None):
    """剖视图按实际位置投影。Z 为本剖面标高，floor_z 是注记所用的世界标高偏置。"""
    p = v.p
    post = .68 if hall == 'LING' else .56
    lintel = high if high else beam-.6
    x0, x1 = grid[0], grid[-1]
    rbase = base_radius or radius
    if base:
        v.rect((-rbase, -base, rbase, 0), '#dcd8c5', INK, .84, 'section')
        if cut:
            n = int(2*rbase/.9)
            for j in range(n):
                x = -rbase+.9*j
                v.line((x, -base), (x+min(.9, base), 0), BORDER, .27, 'hatch')
        else:
            v.line((-rbase, -.26), (rbase, -.26), LINE, .44)
            if base > .6:
                v.line((-rbase, -base+.27), (rbase, -base+.27), LINE, .44)
    if not cut and face:
        project_face(v, *face)
    if not cut and not face:
        for a, b in pairs(grid):
            if (a <= 0 <= b and min(abs(a), abs(b)) < gate/2+1) or b-a < 2.5:
                continue
            lo, hi = a+.52, b-.52
            v.rect((lo, 0, hi, 1.08), SAND, GOLD, .36)
            v.rect((lo, 1.08, hi, min(beam-.66, 4.15)), '#e2ede4', FIR, .42)
            for j in range(1, 9):
                x = lo+j*(hi-lo)/9
                v.line((x, 1.08), (x, min(beam-.66, 4.15)), FIR, .32, 'window')
            v.rect((lo, min(beam-.66, 4.15), hi, beam), '#c78356', INK, .39)
    if not cut and gate > 0 and (not face or hall == 'TONG'):
        v.rect((-gate/2, 0, gate/2, lintel), '#80422f', INK, .8, 'door')
        for s, n in SIDE:
            for i in range(1, 5):
                x = s*gate*i/10
                for j in range(1, 7):
                    v.oval(x, j*lintel/7, .055, None, '#f4ca78', None, .2)
        v.line((0, 0), (0, lintel), GOLD, .7, 'door')
    for x in grid:
        z0 = .9 if hall == 'TONG' and front and abs(x) > 8 else .3 if hall == 'TONG' and front else 0
        top = 6.9 if hall == 'TONG' and front and abs(x) > 8 else (6 if hall == 'LING' and cut and abs(x) != max(grid) else beam)
        d = .88 if cut and hall == 'LING' and abs(x) in (12, 28) else post
        if cut and hall == 'LING':
            if abs(x) == (44 if front else 26):
                d = .76
            elif abs(x) in ((12, 28) if front else (18,)):
                d = .88
        if hall == 'TONG' and not front and not cut:
            z0, top = .9, 6.9
        if hall == 'LEI' and cut and abs(x) in (6.5, 7.8):
            d = .68
        if hall == 'TONG' and front and abs(x) == 4.2:
            x += math.copysign(.42, x)
        bw, foot = {('LING',.88):(1.4,.32), ('LING',.76):(1.2,.28), ('LING',.68):(1.12,.28),
                    ('TONG',.56):(.8,.2), ('LEI',.68):(1.04,.24), ('LEI',.56):(.8,.21)}.get((hall,d),(d*1.48,foot))
        v.rect((x-bw/2, z0, x+bw/2, z0+foot), STONE_FILL, INK, .5, 'post')
        v.poly([(x-d/2, z0+foot), (x+d/2, z0+foot), (x+.46*d, top), (x-.46*d, top)], RED_WOOD, INK,
               .74 if cut else .46, 'post')
        v.line((x-.19*d, z0+foot), (x-.19*d, top), '#efb676', .38, 'post')
        bracket(v, x, top, min(1, radius/16))
    inner = radius*.72 if double else 0
    if hall == 'TONG' and front:
        for s in (-1, 1):
            v.rect((9*s, 0, 28*s, .9), SAND, INK, .7, 'section')
            v.rect((4.2*s, 0, 9*s, .3), STONE_FILL, INK, .7, 'section')
            v.rect((9*s, 6.9, 27.1*s, 7.25), '#ab5c3f', INK, .5)
            v.rect((3.2*s, 0, 4.2*s, 6), FIR, INK, .54)
            v.rect((2.95*s, 0, 3.2*s, 6), RUST, INK, .34)
        v.rect((-9, 6, 9, 6.35), '#a1553f', INK, .52)
    elif cut and hall == 'LING':
        for s in (-1, 1):
            v.rect((s*abs(x1), beam, s*(abs(x1)-6), beam+.32), '#b87c4a', INK, .52, 'section')
            v.rect((s*(abs(x1)-6), 6, s*(12 if front else 10), 6.4), '#b87c4a', INK, .52, 'section')
    elif cut:
        for s in (-1, 1):
            v.rect((s*radius*.32, beam, s*x1, beam+.38), '#ad6445', INK, .48, 'section')
    else:
        v.rect((x0, beam+.05, x1, beam+.45), '#ad6445', INK, .48, 'building')
    if double:
        mid = 9.2 if hall == 'TONG' else beam+(peak-beam)*.42
        low = beam+(1.68 if hall == 'TONG' else .78)
        if cut:
            for s in (-1, 1):
                v.poly([(s*radius, low+.16), (s*(radius*.87), low+.32), (s*inner*.79, mid-.6),
                        (s*inner*.79, mid-1.02), (s*radius*.87, low-.06), (s*radius, low-.13)],
                       SAND, INK, .66, 'section')
                v.rect((s*inner*.78-.28, beam+.32, s*inner*.78+.28, mid+.36), RED_WOOD, INK, .64, 'section')
                bracket(v, s*inner*.78, mid-.32)
        else:
            eaves(v, radius, low, mid-.24, .52 if front else .22, False, False)
            v.rect((-inner*.85, mid-.95, inner*.85, mid+.46), RED_WOOD, INK, .6)
            for i in range(-4, 5):
                bracket(v, i*inner*.194, mid-.48, .82)
        eaves(v, inner, mid+.24, peak, .6 if front else .072, cut)
    else:
        eaves(v, radius, beam+.82, peak, .56 if front else .08, cut)
    if cut:
        if hall == 'LING' or hall == 'TONG' and front:
            h0, h1, span = (5.4, 5.8, 44 if front else 26) if hall == 'LING' else (6.7, 5.8, 9)
            v.path([(-radius-.45,h0), (-span,h0), (-span,h1), (span,h1), (span,h0), (radius+.45,h0)],
                   VIOLET, .57, 'cut', '4 2')
        else:
            v.line((-radius-.8, beam-.2), (radius+.8, beam-.2), VIOLET, .57, 'cut', '4 2')
    extra = 1.2 if dim else .5
    v.line((-radius-extra, -base), (radius+extra, -base), INK, .92, 'section')
    if dim:
        p.dimx(v.X(-radius), v.X(radius), v.Y(-base)+13, quant(radius*2), v.Y(-base)+2, 4.8)
        p.dimy(v.X(-radius)-12, v.Y(peak), v.Y(0), quant(peak), v.X(-radius)-3, 4.5, left=True)
        raise_z = .9 if hall == 'TONG' and not front and not cut else 0
        p.dimy(v.X(radius)+15, v.Y(beam+raise_z), v.Y(raise_z), quant(beam), v.X(radius)+2, 4.5)
        if raise_z:
            p.dimy(v.X(radius)+15, v.Y(raise_z), v.Y(0), quant(raise_z), v.X(radius)+2, 4.5)
        if base > .6:
            p.dimy(v.X(radius)+15, v.Y(0), v.Y(-base), quant(base), v.X(radius)+2, 4.4)
        p.text(v.x, v.Y(peak)-7.2, f'脊顶 Z +{peak+floor_z:.3f}', 5.2, RUST, weight=700)
        if plumb:
            p.text(v.x, v.Y(-base)+22, '西     →     东' if front else '北     →     南', 4.55, MUTED)


def elevation_item(v, item, cx=0, z=0, use_depth=False, dimensions=True):
    """单件立样，X 取实宽或侧投影，底面 Z 为零线。"""
    p = v.p
    l, w = item.wh
    d, h = (w if use_depth else l), item.height
    k = item.kind
    def xy(i, j):
        return cx+d*i, z+h*j

    def rect(a, b, c, q, fill, sw=.45):
        v.rect((*xy(a, b), *xy(c, q)), fill, INK, sw, 'detail')

    def poly(t, fill):
        v.poly([xy(*u) for u in t], fill, INK, .56, 'detail')

    def line(a, b, c, e, col=INK, real=.52):
        v.line(xy(a, b), xy(c, e), col, real, 'detail')

    def oval(a, b, c, e, f=LIGHT, color=INK):
        v.oval(*xy(a, b), c*d, e*h, f, color, .48, 'detail')

    def path(data, color=INK, thick=.6):
        v.path([xy(*u) for u in data], color, thick, 'detail')

    if k == 'seat':
        poly([(-.38, .34), (-.43, .9), (-.28, .86), (-.19, .95), (0, 1), (.19, .95), (.28, .86),
              (.43, .9), (.38, .34)], '#b45839')
        rect(-.31, .38, .31, .83, '#e6b85c')
        for s in (-1, 1):
            path([(0, .59), (.16*s, .76), (.27*s, .6), (.16*s, .46), (.09*s, .55), (.14*s, .62)], GOLD, .9)
            rect(.33*s, .04, .44*s, .53, RED_WOOD)
            oval(.387*s, .56, .08, .066, '#f3cf73')
        rect(-.48, .19, .48, .33, '#b67e37')
        rect(-.49, .32, .49, .38, '#f4de94')
        rect(-.5, 0, .5, .1, '#ba874e')
        oval(0, .71, .067, .09, RUST)
    elif k == 'crane':
        oval(0, .047, .5, .047, '#ad915b')
        for t in (-.12, .1):
            path([(t-.065, .09), (t+.06, .11), (t, .345), (t+.1, .54)], FIR, max(.7, v.u*.056))
        poly([(-.49, .65), (-.17, .52), (.21, .51), (.32, .64), (.04, .69), (-.48, .76), (-.26, .65)], '#819f8a')
        for j in range(4):
            path([(-.38, .665+j*.017), (-.18, .61+j*.013), (.06, .62+j*.017)], GOLD)
        path([(.23, .58), (.3, .72), (.12, .79), (.09, .87), (.18, .95)], FIR, max(.85, v.u*.11))
        oval(.2, .961, .09, .039, '#b85640')
        poly([(.27, .944), (.5, .886), (.26, .97)], '#e9ba60')
    elif k == 'ding':
        for s in (-1, 1):
            poly([(s*.29, 0), (s*.22, 0), (s*.1, .38), (s*.21, .4)], '#9f854c')
            rect(s*.33, .58, s*.5, .8, '#d2a25d')
            rect(s*.39, .64, s*.46, .75, LIGHT)
        poly([(-.4, .68), (-.33, .37), (0, .27), (.33, .37), (.4, .68)], '#7e9c82')
        for y in (.44, .53, .62):
            line(-.32, y, .32, y, GOLD, 1.1)
        poly([(-.41, .7), (-.17, .83), (0, .87), (.17, .83), (.41, .7)], '#cfaa60')
        oval(0, .926, .07, .074, '#c09242')
    elif k in ('bell', 'drum', 'rack', 'whip'):
        for s in (-1, 1):
            rect(.39*s, 0, .46*s, .91, RED_WOOD)
            rect(.34*s, 0, .5*s, .08, GOLD)
        rect(-.5, .87, .5, .96, '#b06f40')
        if k == 'bell':
            oval(0, .867, .09, .133, SAND)
            poly([(-.34, .19), (-.27, .26), (-.215, .68), (-.11, .77), (.11, .77), (.215, .68),
                  (.27, .26), (.34, .19), (0, .15)], '#7f986b')
            for i in (.23, .29, .52, .66):
                line(-.215, i, .215, i, GOLD, 1.1)
        elif k == 'drum':
            oval(0, .52, .39, .32, RUST)
            oval(0, .52, .34, .276, '#f3deae')
            for j in range(16):
                oval(.365*cos(j*pi/8), .52+.3*sin(j*pi/8), .013, .011, '#e5ac62')
            for s in (-1, 1):
                line(.22*s, .92, .32*s, 1, GOLD, 1.2)
        else:
            rect(-.45, .13, .45, .21, GOLD)
            for t in ((-.16, .16) if k == 'whip' else (-.3, -.15, 0, .15, .3)):
                path([(t, .12), (t, .79), (t+.065, .93), (t-.01, 1), (t-.07, .92)], GOLD, max(1, v.u*.068))
                for i in range(9):
                    line(t-.024, .28+.057*i, t+.024, .28+.057*i, INK, .5)
    elif k == 'armillary':
        rect(-.5, 0, .5, .06, STONE_FILL)
        for s in (-1, 1):
            rect(s*.33, .06, s*.41, .55, '#b58442')
        for r in (.44, .415, .37):
            oval(0, .56, r, r, None, FIR)
        for angle in (0, .46, 1.57):
            path([(.41*cos(t)*cos(angle)-.11*sin(t)*sin(angle), .56+.41*cos(t)*sin(angle)+.11*sin(t)*cos(angle))
                  for t in (j*pi/48 for j in range(97))], GOLD, 1.1)
        oval(0, .56, .045, .045, RUST)
    elif k == 'shelf':
        rect(-.5, 0, .5, 1, '#b48051')
        for i in range(12):
            for j in range(4):
                x = -.487+i*.081
                y = .06+j*.23
                rect(x, y, x+.073, y+.204, '#f9e6bb', .25)
                line(x+.022, y+.085, x+.05, y+.085, RUST, .52)
    elif k == 'stele':
        rect(-.5, 0, .5, .13, STONE_FILL)
        rect(-.42, .13, .42, .24, BORDER)
        poly([(-.33, .24), (-.33, .89), (0, 1), (.33, .89), (.33, .24)], '#adc1bb')
        for i in (-.16, 0, .16):
            line(i, .37, i, .79, GOLD, 1.3)
    elif k == 'banner':
        rect(-.5, 0, .5, .08, STONE_FILL)
        rect(-.06, .08, .06, .96, GOLD)
        poly([(-.47, .9), (.47, .9), (.47, .22), (0, .32), (-.47, .22)], RUST)
        line(-.5, .93, .5, .93, INK, 1)
        oval(0, .968, .12, .032, '#f4cc68')
        poly([(0, .82), (.32, .61), (0, .43), (-.32, .61)], '#f2bf5e')
    elif k == 'altar':
        rect(-.5, 0, .5, .28, STONE_FILL)
        rect(-.4, .28, .4, .76, SAND)
        rect(-.46, .76, .46, 1, STONE_FILL)
    else:
        for s in (-1, 1):
            rect(s*.35, 0, s*.41, .85, '#a15f3d')
        rect(-.45, .65, .45, .86, RED_WOOD)
        rect(-.5, .84, .5, 1, '#daaa67')
        if k == 'sand':
            path([(-.44, .94), (-.21, .86), (.07, 1), (.32, .88), (.47, .98)], JADE, 1.4)
    if dimensions:
        p.dimx(v.X(cx-d/2), v.X(cx+d/2), v.Y(z)+9, quant(d), v.Y(z)+1.6, 4.25)
        p.dimy(v.X(cx+d/2)+7, v.Y(z+h), v.Y(z), quant(h), v.X(cx+d/2)+1.6, 4.25)


def specimen(p, area, item, scale=25, label=None):
    x, y, w, h = area
    require(max(item.row['size_mm'][0]/scale+55-w, item.height*1000/scale+66-h) < .01, 'SAMPLE_SIZE', (item.name, area, scale))
    p.rect(x, y, w, h, WASH, GRID, .4, 'frame')
    p.text(x+6, y+10, label or item.name, 5.5, INK, 'start', 700)
    p.text(x+6, y+21, item.id+'    /    1∶'+str(scale), 4.3, RUST, 'start', 600)
    v = View(p, x+w/2-6, y+h-28, scale, True)
    elevation_item(v, item, use_depth=bool(item.row['yaw_deg'] % 180))
    p.text(x+w/2, y+h-8, joinxyz(item.row['size_mm'], ' × ')+'  mm', 4.45, MUTED, weight=600)


def sheet_ling():
    page = Page(2, 2090, 1970, '02   主朝区   /   平面、正立面、纵横剖面及构件详样')
    p = page.panel(14, 77, 1196, 1141, '01', '凌霄殿揭顶平面与月台御阶', '1∶100   /   B_LING   ·   B_DAIS   /   台面 Z +3.000')
    v = View(p, 600, 433)
    layers(v, 'LING DAIS', 'LING', lambda t: t.kind in ('pave', 'platform'))
    axes(v, LX, LY, (-53, -35, 53, 35), cut=(0, 0))
    layers(v, 'LING DAIS', 'LING', lambda t: t.kind not in ('pave', 'platform'))
    v.rect((-12, -10, 12, 10), None, VIOLET, .6, 'cut', '5 2')
    v.path([(-47, -29), (47, -29), (47, 29), (-47, 29), (-47, -29)], TURQ, .54, 'passage', '9 2 2 2')
    v.note(-38, -28.15, '北廊   净高 5600', 5.7, JADE)
    v.note(46.7, 8, '东廊', 5.4, JADE)
    v.note(-47, 8, '西廊', 5.4, JADE)
    v.note(20, 28, '南廊 · 回转通带 4800', 5.7, JADE)
    v.note(0, 7, '内槽挑空  24000 × 20000', 6.1, VIOLET)
    v.note(0, 21, '御道', 7.4, GOLD)
    v.note(0, 32, '南中门   8000 × 5400', 5.2, RUST)
    v.note(0, -26, '北门接后殿', 5, RUST)
    v.note(-30, -15, '西序', 6.5, MUTED)
    v.note(20, -15.2, '九卿  /  九席', 6.6, RUST)
    v.note(20, 15.2, '三公  /  三席', 6.6, RUST)
    v.note(-15.8, 1, '内五诸侯  /  五席', 6.1, RUST)
    v.note(-15.8, 3.3, '标石 1650 × 960', 5, GOLD)
    v.note(36.3, -19, '600 厚槛墙', 4.9, MUTED)
    for name, x, y, colour in EMPERORS:
        v.note(x, y-1.97, name, 5.3, INK, 0)
    for x in (-32, 32):
        v.note(x, 3, '礼仪幡幢', 5, RUST)
    for s, n in SIDE:
        v.note(8*s, 17.3, n+'宝鼎', 5.1, GOLD)
        v.note(7*s, -1.84, n+'铜鹤', 5.1, GOLD)
    v.note(0, -7.3, '玉帝御座', 5.2, RUST, 0, 26)
    v.note(0, -4.55, '台案', 4.4, RUST)
    v.note(0, 36, '同高接板 24000 × 2000', 5, JADE)
    v.note(0, 48, '凌霄月台   +3.000', 9, INK)
    v.note(0, 51, '东西 90000    /    进深 24000', 6, GOLD)
    v.note(-6, 64.6, '西御阶 · 8000', 6, RUST)
    v.note(6, 64.6, '东御阶 · 8000', 6, RUST)
    v.note(0, 69.5, '中央丹陛 4000   ·   两翼各 20 × 150 / 350   ·   起步 Z ±0.000', 5.7, RUST)
    p.dimy(v.X(45)+15, v.Y(37), v.Y(61), '24000', v.X(45)+3)
    p.dimy(v.X(45)+15, v.Y(61), v.Y(68), '7000')
    p.dimx(v.X(-45), v.X(45), v.Y(40.2), '90000', v.Y(37)+2)
    p.bar(95, 1088, 100)
    p.note(888, 1077, [('南至中华门横街   /   004 官署组', JADE),
                       '御阶足 Y −332，街北边 Y −328，净台前 4 m。', '车止横街，行人分东西两阶。'], size=5.2, dy=11)

    p = page.panel(1220, 77, 856, 407, '02', 'A—A  轴心纵剖 · 北礼座至南门', '1∶100   /   北 → 南')
    v = View(p, 422, 300, 100, True)
    timber_view(v, 35, [-32, -26, -18, -10, 10, 18, 26, 32], 5.6, 24, base=3, cut=True, front=False,
                hall='LING', floor_z=3)
    for z in [-22, -17, -12]:
        it = next(i for i in PARTS['LING'] if i.kind == 'seat' and i.xyz[1] == z and i.xyz[0] == 0)
        elevation_item(v, it, z, 0, True, False)
    v.rect((-9.2, 0, -3.2, .6), SAND, INK, .57, 'section')
    for name in ('凌霄玉帝御座', '玉帝御前台案'):
        it = find('LING', name)
        elevation_item(v, it, it.xyz[1], .6, True, False)
    v.note(-15, 4.4, '五方礼座', 4.9, RUST)
    v.note(-6, 5, '常朝御座', 4.9, RUST)
    v.note(0, 10.6, '挑空 · 无楼板', 5.8, VIOLET)
    p.bar(44, 380, 100)
    p.note(170, 373, [('剖切取轴心，后排柱枋投影示意。紫虚线为切顶分组边界。', VIOLET),
                     '外廊梁底 Z +8.600，内槽梁底 Z +9.000。重檐上层不铺可走楼面。'], dy=11)

    p = page.panel(1220, 494, 856, 400, '03', '御座、铜鹤与宝鼎立样', '1∶20   /   原幅量取，数值为 L × W × H')
    for i, (name, w, x) in enumerate([('凌霄玉帝御座', 299, 10), ('东阶衔云铜鹤', 240, 317), ('东列三足宝鼎', 281, 565)]):
        specimen(p, (x, 32, w, 273), find('LING', name), 20)
    p.table(10, 317, [155, 182, 182, 317], ['单件', '地面以上 mm', '底面世界高程 m', '搭接与使用'], [
        ['御座须弥台', '10000 × 6000 × 600', '+3.000', '南向四级登座。御座与台案均立在顶面。'],
        ['御前台案', '5200 × 1360 × 980', '+3.600', '案沿与御座间留 970 mm。'],
        ['五帝礼座', '3200 × 2200 × 2450', '+3.000', '黄居中，苍东、赤南、白西、黑北。'],
        ['内五诸侯', '1650 × 960 × 80', '+2.920', '西侧齐地标石。东序九卿在三公正北。'],
    ], height=14, fs=5.2, left=(0, 3))

    p = page.panel(1220, 904, 856, 314, '04', '廊柱、封顶与幡幢', '1∶20   /   01 北廊节点')
    specimen(p, (604, 33, 241, 269), find('LING', '东序礼仪幡幢 1'), 30, '东序礼仪幡幢')
    v = View(p, 97, 255, 20, True)
    v.rect((-1.36, -.2, 1.36, 0), STONE_FILL, INK, .72, 'section')
    for i, w in enumerate((.7, .63, .56, .5)):
        v.rect((-w, i*.08, w, (i+1)*.08), SAND if i % 2 else STONE_FILL, INK, .37, 'detail')
    v.rect((-.44, .32, .44, 2.95), RED_WOOD, INK, .73, 'detail')
    for y in (1.45, 1.55):
        v.path([(-.56, y), (-.12, y+.09), (.1, y-.09), (.56, y)], INK, 1.2, 'detail')
    p.dimx(v.X(-.7), v.X(.7), 278, '1400', 265)
    p.dimx(v.X(-.44), v.X(.44), 93, 'Ø880', 103)
    p.dimy(145, v.Y(.32), v.Y(0), '320', 134)
    p.text(97, 48, '金柱及覆莲础', 6, RUST, weight=700)
    p.text(97, 62, '中段折断', 4.6, MUTED)
    # 局部剖节点
    v = View(p, 242, 254, 20, True)
    v.rect((-.3, 0, .3, 1.92), FIR, INK, .7, 'section')
    v.rect((-.3, 1.92, .3, 2), GOLD, INK, .4, 'section')
    v.rect((-.75, 2, .75, 2.24), RED_WOOD, INK, .56, 'section')
    bracket(v, 0, 2.24)
    v.path([(-1.06, 3.37), (1.04, 3.04)], JADE, 2.7, 'section')
    v.line((-1, 1.8), (1.15, 1.8), VIOLET, .7, 'cut', '4 1')
    p.dimx(v.X(-.3), v.X(.3), 273, '600', 255)
    p.note(323, 60, [('01  /  内槽金柱', RUST), '柱身 Ø880，自础顶至梁下 5680。', '白麻石覆莲础 1400 × 1400 × 320。',
                     ('02  /  墙头实封 Top Cap', RUST), '墙厚 600，顶部 80 实封计入墙高。', '朱垩墙留实，切顶后不暴露单面。', '',
                     ('03  /  FG_TG_B_LING_01_ROOF', VIOLET), '檐、瓦当、悬饰随组淡出，保投影。', '内槽切顶相对台明 +5.800。', '外廊另取 +5.400，退出延时 0.15 s。', '',
                     ('04  /  近景', JADE), '柱可局部透视，月台、御阶与楼地面', '持续挡镜头、弹道和通行。'], dy=15, size=5.7)

    p = page.panel(14, 1228, 1196, 348, '05', '凌霄殿南正立面', '1∶100   /   朱柱  ·  栌斗  ·  重檐  ·  庑殿脊')
    v = View(p, 600, 280, 100, True)
    timber_view(v, 53, LX, 5.6, 24, base=3, hall='LING', gate=8, high=5.4, floor_z=3, face=('LING',0,26))
    for s in (-1, 1):
        for i in range(20):
            v.line((s*2, -i*.15), (s*10, -i*.15), INK, .46, 'stairs')
    p.bar(92, 334.5, 100)

    p = page.panel(14, 1586, 1196, 348, '06', 'B—B  横剖 · 内槽梁架与外廊', '1∶100   /   内槽净高 6000   ·   外廊 5600')
    v = View(p, 600, 280, 100, True)
    timber_view(v, 53, [-50, -44, -28, -12, 12, 28, 44, 50], 5.6, 24, base=3, cut=True, hall='LING', floor_z=3)
    p.dimy(v.X(6), v.Y(6), v.Y(0), '6000', fs=4.8)
    v.note(-1, 9.5, '明间上空  /  屋架保影', 5.7, VIOLET)
    v.note(-32, 4.5, '内五诸侯侧', 5.4, RUST)
    v.note(29, 4.5, '三公九卿侧', 5.4, RUST)
    p.bar(92, 334.5, 100)

    p = page.panel(1220, 1228, 856, 351, '07', '月台纵剖与御阶踏步节点', '左 1∶100  /  右 1∶10')
    v = View(p, 56, 184, 100, True)
    v.rect((0, 0, 24, 3), STONE_FILL, INK, .83, 'section')
    v.rect((-2, 2.52, 0, 3), SAND, INK, .7, 'section')
    stairs_profile(v, 24, 3, 20, .15, .35, 1)
    v.line((-3, 0), (42, 0), INK, .85, 'section')
    v.rect((35, -.18, 41, 0), SAND, GOLD, .55, 'road')
    p.dimx(v.X(0), v.X(24), 124, '24000', 149)
    p.dimx(v.X(24), v.X(31), 124, '7000', 149)
    p.dimx(v.X(31), v.X(35), 124, '4000', 149)
    p.dimx(v.X(35), v.X(41), 124, '6000', 149)
    p.dimy(v.X(42)+8, v.Y(3), v.Y(0), '3000')
    p.note(32, 62, [('月台 Z +3.000    →    御阶    →    缓冲台前    →    中华门横街', JADE),
                    '过板北端接主殿，殿身与月台共用 +3.000 m 基面。'], dy=13, size=5.6)
    p.note(30, 214, [('落位基点', RUST), 'B_LING    (600, −400, +3) m      /      B_DAIS    (600, −351, +3) m',
                    '阶前保留 4000 mm，再接宽 6000 mm 横街。', '中间云龙丹陛取斜面，车驾不上阶。'], dy=15, size=5.3)
    p.bar(60, 315, 100)
    q = View(p, 580, 217, 10, True)
    stairs_profile(q, 0, .75, 5, .15, .35)
    p.dimx(q.X(0), q.X(.35), 124, '350', 139)
    p.dimy(q.X(1.75)+11, q.Y(.15), q.Y(0), '150')
    p.text(667, 73, '五级局部放样  ·  共二十级', 6, RUST, weight=700)
    p.bar(586, 300, 10, 2)

    p = page.panel(1220, 1589, 856, 345, '08', '施工控制与查件索引', '柱础与主体分别编号   /   以底面中心落位')
    p.table(12, 35, [138, 168, 141, 385], ['构件', '数量 / 形式', '控制尺寸 mm', '安装或留空条件'], [
        ['开间', '十三间', '100000', '外檐轴 1—14，明间宽 12000。台基两端各余 3000。'],
        ['进深', '九进深', '64000', 'A—J，台基南北各余 3000。'],
        ['檐柱', 'Ø680', '础 1120 方', '露明柱梁下净高 5600，内围墙与廊柱分开。'],
        ['内槽金柱', 'Ø880', '础 1400 方', '内槽净高 6000，中央挑空无二层地板。'],
        ['中门', '南内开 / 北移扇', '8000 × 5400', '北门移扇避黑帝座，南门内开。门闭时保持视线封锁。'],
        ['格窗', '槛高 1100', '3600 × 2700', '墙厚 600，净窗高 2700，窗头标高 3800。'],
        ['礼座', '五方十字', '中心距 7000 / 5000', '黄帝座 (0, −17)，御座在五帝礼座正南。'],
        ['班位', '3  /  9  /  5', '嵌深 80', '三公、九卿在东，内五诸侯在西。地坪不设凸坎。'],
        ['月台', '石栏高 1100', '90000 × 24000', '北中开 24000 接板，南中 20000 接丹陛与御阶。'],
    ], height=21, fs=6.2, left=(0, 3))
    p.note(20, 269, [('定位索引    001 总平面   /   003 殿外朝庭   /   004 后殿与常陈', JADE),
                      '青色点划线示檐投影与回廊行迹，紫虚线示切顶。实心深色为墙垛，赭色为柱与门。', '单件轮廓可悬停查看编号、三围和安装说明。整数轴号从西至东，字母轴从北至南。'], size=6, dy=20)
    return page


def stairs_profile(v, start, z, n, rise, tread, direction=1):
    line = [(start, z)]
    for i in range(n):
        line.extend([(start+direction*(i+1)*tread, z-i*rise), (start+direction*(i+1)*tread, z-(i+1)*rise)])
    v.poly(line+[(start, z-n*rise)], SAND, INK, .68, 'section')
    for i in range(n):
        v.line((start+direction*i*tread, z-i*rise), (start+direction*i*tread, z-n*rise), BORDER, .27, 'hatch')


# ----- Edge 零遮挡验收。全量检查原生 SVG，不删节点、不移动文字、不改图层。 -----
QA_JS = r"""
window.addEventListener('load', async () => {
 await document.fonts.ready;
 const svg=document.querySelector('svg'), vb=svg.viewBox.baseVal;
 const sets={clips:[],overlaps:[],lines:[],empty:[],geometry:[]}, roles={};
 const view=[0,0,vb.width,vb.height], grid=new Map(), labels=[];
 const inside=(r,b,e=0)=>r[0]>=b[0]-e&&r[1]>=b[1]-e&&r[2]<=b[2]+e&&r[3]<=b[3]+e;
 const box=e=>{const r=e.getBBox();return [r.x,r.y,r.x+r.width,r.y+r.height]};
 const panel=e=>e.closest('g[data-panel]');
 const boundary=e=>panel(e).dataset.panel.split(' ').map(Number);
 const overlap=(a,b)=>a[0]<b[2]&&a[2]>b[0]&&a[1]<b[3]&&a[3]>b[1];
 const hit=(a,b,r,s)=>{
   let t=0,u=1;
   for(let i=0;i<2;i++){
     const d=b[i]-a[i], L=r[i]-s, R=r[i+2]+s;
     if(!d){if(a[i]<L||a[i]>R)return false;continue;}
     const j=(L-a[i])/d,k=(R-a[i])/d;
     t=Math.max(t,Math.min(j,k));u=Math.min(u,Math.max(j,k));
     if(t>u)return false;
   }return true;
 };
 const nearby=(r,doit)=>{
   for(let x=Math.floor(r[0]/32);x<=Math.floor(r[2]/32);x++)
     for(let y=Math.floor(r[1]/32);y<=Math.floor(r[3]/32);y++)doit(x*100000+y);
 };
 let segments=0;
 for(const el of svg.querySelectorAll('rect,polyline,polygon,ellipse,circle,line,path,use,image')){
   const b=box(el), g=panel(el), cs=getComputedStyle(el), kind=el.localName;
   if(!inside(b,view,.01)||!inside(b,boundary(el),.01))
      sets.geometry.push([g.id,kind,b,el.closest('[data-part]')?.dataset.part]);
   if(cs.stroke==='none')continue;
   const role=el.dataset.check||'other';
   let points=[], sw=parseFloat(cs.strokeWidth)/2;
   if(kind==='rect'){
     const [x,y,r,t]=b;
     points=[[x,y],[r,y],[r,t],[x,t],[x,y]];
   }else if(kind==='ellipse'||kind==='circle'){
     const [x,y,r,t]=b, rx=(r-x)/2, ry=(t-y)/2;
     const N=Math.max(24,Math.ceil(Math.PI*Math.sqrt(Math.max(rx,ry)/.04)));
     for(let i=0;i<=N;i++)points.push([(x+r)/2+rx*Math.cos(i*2*Math.PI/N),(y+t)/2+ry*Math.sin(i*2*Math.PI/N)]);
     sw+=Math.max(rx,ry)*(1-Math.cos(Math.PI/N));
   }else if(kind==='polygon'||kind==='polyline'){
     points=Array.from(el.points,q=>[q.x,q.y]);if(kind==='polygon')points.push(points[0]);
   }else{sets.geometry.push(['unknown geometry',kind]);continue;}
   for(let i=1;i<points.length;i++){
     const a=points[i-1], b=points[i];
     const row=[a,b,sw,role];
     nearby([Math.min(a[0],b[0])-sw, Math.min(a[1],b[1])-sw, Math.max(a[0],b[0])+sw,Math.max(a[1],b[1])+sw], k=>{
       if(!grid.has(k))grid.set(k,[]);grid.get(k).push(row);
     });
     segments++;roles[role]=(roles[role]||0)+1;
   }
 }
 for(const el of svg.querySelectorAll('text')){
   const r=box(el), t=el.textContent, g=panel(el), c=getComputedStyle(el);
   if(!inside(r,boundary(el))||!inside(r,view))sets.clips.push([g.id,t,r]);
   if(!el.getComputedTextLength()||!t.trim()||el.getBoundingClientRect().height<1||c.visibility!=='visible'||
      parseFloat(c.opacity)===0||c.display==='none')sets.empty.push(t);
   for(const [name,b] of labels)if(overlap(r,b))sets.overlaps.push([g.id,t,name]);
   const visited=new Set();
   nearby(r,k=>{for(const entry of (grid.get(k)||[])){
      if(visited.has(entry))continue;visited.add(entry);
      let [a,b,sw,role]=entry;
      if(hit(a,b,r,sw))sets.lines.push([g.id,t,r,role,a,b]);
   }});
   labels.push([t,r]);
 }
 const data={ua:navigator.userAgent,fonts:document.fonts.status,texts:labels.length,segments,roles,diagnostics:{}};
 for(const [k,v] of Object.entries(sets)){data[k]=v.length;if(v.length)data.diagnostics[k]=v.slice(0,40);}
 const result=document.createElement('pre');result.id='qa';result.textContent=JSON.stringify(data);
 document.body.replaceChildren(result);
});
"""


def measure(path, title, markup, width, height):
    page = path/(title+'.html')
    page.write_text('<!doctype html><html lang="zh-CN"><meta charset="utf-8"><style>body{margin:0}</style><body>'+
                    markup+'</body></html>', encoding='utf-8')
    dom = ctl.run_edge(path, page, f'--window-size={width},{height}', '--allow-file-access-from-files',
                       '--virtual-time-budget=6000', '--dump-dom')
    hit = re.search(r'<pre id="qa">(.*?)</pre>', dom, re.S)
    require(hit, 'EDGE_DOM', (title, dom[-480:]))
    data = json.loads(html.unescape(hit[1]))
    require('Edg/' in data['ua'] and data['fonts'] == 'loaded', 'EDGE_ENGINE', data)
    return data


def edge_sheet(svg, screenshot=True, strict=True):
    root = ET.fromstring(svg)
    name = root.find(XML_NS+'title').text[:8]
    w, h = [ceil(float(t)*96/25.4) for t in root.get('viewBox').split()[2:]]
    with tempfile.TemporaryDirectory(prefix='K8-TG-B-') as directory:
        path = Path(directory)
        png = path/(name+'.png')
        if screenshot:
            original = path/(name+'.svg')
            original.write_bytes(svg.encode('utf-8'))
            ctl.run_edge(path, original, f'--window-size={w},{h}', '--screenshot='+str(png))
            raw_png = png.read_bytes()
            require(raw_png[:8] == b'\x89PNG\r\n\x1a\n' and struct.unpack('>II', raw_png[16:24]) == (w, h)
                    and len(raw_png) > 100000, 'EDGE_PNG', (name, w, h))
        data = measure(path, name+'-measure', svg+'<script>'+QA_JS+'</script>', w, h)
        require(data['texts'] == len(list(root.iter(XML_NS+'text'))) and data['segments'] > 0, 'EDGE_COUNT', name)
    require(not png.exists() and not path.exists(), 'EDGE_TEMP', name)
    if strict:
        require(not data['diagnostics'], 'EDGE_QA', (name, data['diagnostics']))
    return dict(data, width=w, height=h)


# ----- 03  车体包络按各采样姿态四边与等距扫描线求交，连成外缘。 -----
def swept_edge(poses, dims, pitch=.05):
    spans = {}
    for pose in poses:
        q = ctl.hull(pose, dims)
        for (x, y), (a, b) in pairs(q+q[:1]):
            if abs(y-b) < 1e-9:
                continue
            for i in range(ceil(min(y, b)/pitch), floor(max(y, b)/pitch)+1):
                hit = x+(a-x)*(i*pitch-y)/(b-y)
                lo, hi = spans.get(i, (hit, hit))
                spans[i] = min(lo, hit), max(hi, hit)
    keys = sorted(spans)
    return [(spans[i][0], i*pitch) for i in keys]+[(spans[i][1], i*pitch) for i in reversed(keys)]


def vehicle_box(v, pose, dims, colour, fill):
    v.poly(ctl.hull(pose, dims), fill, colour, .84, 'sweep', opacity=.82)
    x, y, a = pose
    c, s = cos(a), sin(a)
    def local(i, j):
        return x+i*c-j*s, y+i*s+j*c
    if dims == CAR:
        v.line(local(0, -1.6), local(0, 1.6), colour, .54, 'sweep')
        v.rect(box(x, y, .22, .22), colour, None)
        v.arrow(local(.15, 0), local(4.8, 0), colour, .67, 3.6)
    else:
        for i in range(6):
            v.line(local(-2.7, -1.75+.7*i), local(2.7, -1.75+.7*i), colour, .44, 'sweep')


def swept_plot(v):
    hall = W.out['hall']
    n = W.out['hall_poses']
    s = [(x, y, a+pi) for x, y, a in reversed(n)]
    for path, dims, fill, col in [(n, FORMATION, '#ecd596', GOLD), (n, CAR, '#66c2b6', JADE),
                                   (s, CAR, '#f4a375', RUST), (STATUS['after'], CAR, '#bea9d2', VIOLET)]:
        v.poly(swept_edge(path, dims), fill, col, .44, 'sweep', opacity=.4)
    v.path([p[:2] for p in n[::4]]+[n[-1][:2]], JADE, .54, 'sweep', '3 1')
    v.path([p[:2] for p in STATUS['after'][::4]]+[STATUS['after'][-1][:2]], VIOLET, .6, 'sweep', '4 1')
    for title, colour, fill in [('北行', JADE, '#b5e8dc'), ('南行', RUST, '#f7cba9'), ('六列', GOLD, '#f5dea1')]:
        res = hall[title]
        vehicle_box(v, res[4], FORMATION if title == '六列' else CAR, colour, fill)
        v.note(res[4][0], res[4][1], f'{title}  ≥ {res[0]:.3f} m', 5.4, colour, 0, 27)
    vehicle_box(v, PARK, CAR, VIOLET, '#eddafb')
    v.note(0, 22.8, '受礼轴  y +19.500', 5.25, VIOLET, 1, 22)
    v.note(8.4, 38.3, '停驾再起  S′', 5.6, VIOLET, 1, 25)


def tong_detail(page):
    p = page.panel(14, 77, 1360, 630, '01', '通明殿七间穿堂 · 揭顶平面与六道外阶', '1∶50   /   B_TONG   (600, −200, 0) m   /   门扇开位')
    v = View(p, 680, 324, 50)
    selected = lambda q: q.b == 'TONG' and q.rect[1] >= -11.1 and q.rect[3] <= 11.1
    layers(v, 'TONG', 'TONG', lambda q: selected(q) and q.kind in ('pave', 'platform', 'zone'))
    axes(v, TX, TY, (-28, -10, 28, 10), fs=5.25, cut=(0, 4.5))
    layers(v, 'TONG', 'TONG', lambda q: selected(q) and q.kind not in ('pave', 'platform', 'zone'))
    for s, n in SIDE:
        v.note(18*s, -7.5, '天师'+n+'值房 · +0.900', 6.45, JADE)
        v.note(18.5*s, -11.55, n+'北便门下六阶至朝庭', 5.35, RUST)
        v.note(18.5*s, 11.75, n+'南阶  6 × 150 / 350', 5.25, RUST)
        v.note(32*s, 4.5, ('右' if s < 0 else '左')+'掖纵路', 5.5, JADE)
        v.note(27*s, 3.3, '侧门 2600', 4.85, RUST)
        v.note(s*6.6, -.15, '次间 +0.300', 5.25, GOLD)
        v.note(s*6.6, -7.18, '兵器架', 5.1, RUST)
        v.note(s*7.85, -4.6, '符铃', 5, RUST)
    for x, title in [(-23, '张道陵'), (-13, '许逊'), (13, '丘弘济'), (23, '葛玄')]:
        v.note(x, -3.22, title+'公案', 5.85, RUST, 0)
    item_labels(v, 'TONG', ['传宣钟', '传宣鼓', '直符收表长案', ('直符验印台', '验印台'), '急卷柜',
                            ('外客候宣轩茶几 1', '茶几'), ('回廊候旨长榻', '候旨回廊')], fs=5.2)
    v.note(-18.5, 6.5, '直符收表厅', 6.7, INK)
    v.note(18.5, 6.5, '外客候宣轩', 6.7, INK)
    v.note(0, 0, '中明间 8400', 6.55, JADE)
    v.note(0, 1.25, '平穿 ±0.000', 5.95, JADE)
    v.note(0, -10, '北中门 6400 → 5900', 5.55, RUST)
    v.note(0, 10, '南中门 6400 → 5900', 5.55, RUST)
    v.note(0, 8.8, '可拆木槛', 4.8, VIOLET)
    for y in (-4.5, 4.5):
        p.dimx(v.X(-2.95), v.X(2.95), v.Y(y), '5900', fs=4.9)
    p.bar(49, 594, 50)
    p.note(198, 585, [('①—⑧ 为面阔轴，A—C 为进深轴。便门偏轴 500，抱框柱分列两侧。', JADE),
                      '殿身 54000 × 18000，台明 56000 × 20000。两侧踏道各宽 4000，南北各宽 8000。'], size=5.65, dy=14)
    p.note(863, 585, [('紫虚框  /  可拆木槛闭朝落位', VIOLET),
                      '中门开扇各占 250，贴垛不压中道。北便门留在角门内。'], size=5.65, dy=14)


def ceremonial_plan(page):
    p = page.panel(1384, 77, 1182, 1092, '02', '端门至殿外朝庭 · 开扇与双向连续扫掠', '1∶100   /   局部 y 从通明殿向南为正')
    v = View(p, 582, 292)
    v.rect((-46.5, -22, 46.5, -10), PALE, None)
    v.rect((-28, 11.1, 28, 34.5), '#fcf1d2', GOLD, .51, 'court')
    for s, n in SIDE:
        v.rect((29*s, -13.8, 34.5*s, 58), '#eddcbc', LINE, .35, 'road')
        v.rect((s*46.5, -22, s*52, -20), STONE_FILL, FIR, .58, 'wall')
    v.rect((-4, 11.1, 4, 58), LIGHT, GOLD, .36, 'road', '4 1')
    v.rect((-34.5, 51, 34.5, 57), '#f8eaca', GOLD, .42, 'road', '5 2')
    for i, (label, bounds) in enumerate(BANDS.items()):
        v.rect(bounds, '#ddeddd', JADE, .56, 'court')
        for j in range(4):
            for k in range(3 if i else 6):
                x = bounds[0]+1.8+k*3.18
                v.rect(box(x, 17.2+3.6*j, .84, .58), TURQ, JADE, .33, 'court')
        v.note((bounds[0]+bounds[2])/2, 22.55, '东坪陪礼' if i else '西坪主队列', 6, JADE, 0)
    layers(v, 'TONG SCREEN DUAN WLAW ELAW', 'TONG', lambda t: t.at('TONG')[0] >= -53 and t.at('TONG')[2] <= 53)
    for s, n in SIDE:
        v.rect((28*s, 58, 52*s, 61), FIR, INK, .62, 'wall')
        v.note(s*28, -12, n+'庑角门 2600', 5.6, RUST)
        v.note(s*32, 19.3, ('左' if s > 0 else '右')+'掖纵路', 5.9, GOLD)
        v.note(s*22, 59.5, ('左' if s > 0 else '右')+'执法楼', 5.2, INK)
        v.note(s*13.6, 60, '偏门 3200', 4.9, RUST)
        v.note(18*s, 2.5, n+'翼 +0.900', 5.45, INK)
    swept_plot(v)
    v.note(-8, 35.5, '内屏四扇 · 高 3800', 5.1, INK)
    v.note(19, 36, '屏东大道 16000', 5.35, GOLD)
    v.note(-21, 36, '步廊 12000', 5.25, MUTED)
    v.note(-17, 53.7, '横行先清场', 5.7, RUST)
    v.note(0, 64.2, '端门 8000 → 7500', 6.5, RUST)
    v.note(0, 66, 'I48  ·  车轴接点', 5.4, JADE)
    v.note(0, -20, '殿外朝庭  ±0.000', 5.8, JADE)
    p.dimy(v.X(-40), v.Y(11.1), v.Y(34.5), '23400', v.X(-35.5), 5.4, left=True)
    p.dimy(v.X(-40), v.Y(34.5), v.Y(36.5), '2000', v.X(-35.5), 5, left=True)
    p.dimy(v.X(-40), v.Y(36.5), v.Y(58), '21500', v.X(-35.5), 5.4, left=True)
    p.dimx(v.X(-16), v.X(4), v.Y(40.4), '20000', v.Y(37), 5)
    p.dimx(v.X(-28), v.X(28), v.Y(12.9), '56000', v.Y(11.5), 5.2, offset=-143)
    p.dimx(v.X(4), v.X(28), v.Y(44.8), '24000', v.Y(41), 5.2)
    p.dimx(v.X(-4), v.X(4), v.Y(67.8), '8000', fs=4.8, below=True)
    p.bar(52, 1034, 100, 5, 2)
    for i, (label, col) in enumerate([('北行入朝', JADE), ('南行出驾', RUST), ('六列仪仗', GOLD), ('受礼再起', VIOLET)]):
        x = 246+i*210
        p.line(x, 1021, x+33, 1021, col, 2.5, 'key')
        p.text(x+43, 1021, label, 6, col, 'start', 700)
    p.note(245, 1046, ['色带为车体与六列外包络，实框为最不利姿态。车高 4800，龙车轴前 5500、轴后 3500。',
                        'R12，步长 ≤ 50 mm。青、朱两条原线均不停。紫线在受礼点停稳再起，最后直行 8800 接端门。'], size=5.65, dy=15)


def tong_court(page):
    p = page.panel(1384, 1179, 1182, 1054, '08', '殿外朝庭、两庑、掖门与横街', '1∶250   /   南垣至凌霄月台   ·   详见 002、004')
    v = View(p, 588, 627, 250)
    v.rect((-130, -128, 130, -122), SAND, GOLD, .48, 'road')
    v.rect((-4, -122, 4, 68), '#f2ddad', GOLD, .44, 'road')
    for s, n in SIDE:
        v.rect((s*65.5, -20, s*70.5, 82), '#f4e6c1', GOLD, .37, 'road')
        v.path([(68*s, 48), (31.75*s, 48), (31.75*s, -12), (25*s, -12), (25*s, -16)],
               GOLD, 2.1, 'road')
        v.path([(s*53, -79), (s*71, -79)], GOLD, 2, 'road')
        v.note(74*s, 58, ('右掖门' if s < 0 else '左掖门'), 5.6, RUST)
    layers(v, 'COURT WWU EWU TONG SCREEN DUAN WLAW ELAW WYE EYE', 'TONG')
    layers(v, 'DAIS', 'TONG', lambda q: q.kind in ('step', 'slope'))
    for s, n in SIDE:
        v.note(54*s, -72, n+'庑', 6.2, INK)
        v.note(26*s, -55, n+'班外列', 6, JADE)
        v.note(s*76, -79, n+'官署廊门', 5.6, RUST)
        v.note(s*75, 22, ('仪仗场方向' if s < 0 else '议事厅方向'), 5.7, MUTED)
        v.note(s*68, 79, '候朝院' if s < 0 else '来使馆', 5.8, RUST)
        v.note(s*37, -14, '折回角墙', 5.7, JADE)
        v.note(s*17, 60, '右执法' if s < 0 else '左执法', 5.3, RUST)
        v.note(s*99, -125, n+'接中华门', 5.7, GOLD)
    v.note(0, -135, '御阶接凌霄月台 +3.000', 6.3, GOLD)
    v.note(0, -125, '殿前横街 6000', 5.65, RUST)
    v.note(0, -74, '露天朝庭   78000 × 96000', 6.25, JADE)
    v.note(53, -114, '谒者亭  →  004', 5.4, RUST)
    v.path([(53,-111.5),(53,-106),(42,-106),(42,-109),(10,-109)],JADE,.62,'passage','4 2')
    v.note(10,-109,'谒者赞引班石',5.35,RUST,0,11)
    v.note(0, 0, '通明殿', 5.7, JADE)
    v.note(0, 35.5, '内屏', 5.4, INK)
    v.note(0, 62, '端门', 5.8, RUST)
    v.note(0, 74, 'I48 南接朝天桥', 5.9, GOLD)
    p.dimy(v.X(-89), v.Y(-118), v.Y(-22), '96000', v.X(-83), 5.3, left=True)
    p.dimx(v.X(-39), v.X(39), v.Y(-117), '78000', fs=5.2, below=True)
    p.note(42, 295, [('闭朝', RUST), '中门、两角门落锁。', '值房内门与联门分权。', '侧门递表，北便门入朝。'], size=5.6, dy=16)
    p.note(960, 295, [('大朝', JADE), '横道放行东班绕屏。', '清道再开门撤槛。', '角门分流两庑。'], size=5.6, dy=16)
    p.bar(48, 988, 250, 5, 5)
    p.note(248, 981, [('南垣连续，偏门和掖门按洞口留空。庑南端从 |x|46.5 折至 |x|28，与通明殿北角实接。', JADE),
                      '东庑北端谒者核帖，太白接引由左掖纵路至东前厅。右执法楼为闻仲临朝处，本府另见 005。'], size=5.55, dy=17)


def sheet_tong():
    page = Page(3, 2580, 2710, '03   宫门与朝庭   /   A1 硬尺、门禁、轴网与车驾')
    tong_detail(page)
    ceremonial_plan(page)
    tong_court(page)
    for tag, y, cut, title in [('03', 717, False, '通明殿南正立面'), ('04', 1099, True, 'B—B  东西横剖 · 翼台、中厅与御道')]:
        p = page.panel(14, y, 1360, 372, tag, title, '1∶50   /   梁下净高 6000   /   脊顶 +13.500')
        v = View(p, 680, 319, 50, True)
        timber_view(v, 28, [-26.5, -20.35, -16.65, -9, -4.2, 4.2, 9, 16.65, 20.35, 26.5],
                    6, 13.5, cut=cut, hall='TONG', gate=6.4, high=6, foot=.2, face=('TONG',0,9))
        for s, n in SIDE:
            if not cut:
                for i in range(1, 7):
                    v.line((s*14.5, .15*i), (s*22.5, .15*i), MUTED, .58, 'stairs')
            else:
                stairs_profile(v, s*27, .9, 6, .15, .35, s)
                elevation_item(v, find('TONG', '传宣钟' if s < 0 else '传宣鼓'), 6.6*s, .3, False, False)
                v.note(s*14, 3, n+'翼 +0.900', 5.7, JADE)
                v.note(s*6.6, 1.4, '+0.300', 5.1, RUST)
        if cut:
            v.rect((-1.6, 0, 1.6, 4.8), '#e8c083', RUST, .64, 'sweep')
            p.dimy(v.X(1.9), v.Y(6), v.Y(4.8), '1200', fs=4.6)
            v.note(0, 2, '龙车', 5.5, RUST)
            v.note(0, .8, '±0.000', 4.8, JADE)
        p.bar(47, 354, 50)
    p = page.panel(14, 1481, 652, 374, '05', '通明殿东侧立面', '1∶50   /   南北进深 18000')
    v = View(p, 321, 320, 50, True)
    timber_view(v, 11.5, [-8.4, 0, 8.4], 6, 13.5, front=False, base=0, gate=0, high=4,
                plumb=False, hall='TONG', face=('TONG',1,27))
    v.rect((-10, 0, 10, .9), STONE_FILL, INK, .58, 'section')
    v.rect((3.2, .9, 5.8, 4.7), RED_WOOD, INK, .6, 'door')
    for j in range(6):
        v.line((2.5, .15*j), (6.5, .15*j), INK, .53, 'stairs')
    v.note(4.5, 3, '侧门', 5.6, LIGHT)
    p.text(319, 353, '檐口投影 23000   /   旧剖面外伸，台基深 20000', 5.35, MUTED)
    p.bar(32, 347, 50)

    p = page.panel(676, 1481, 698, 374, '06', '传奏与执殿物件大样', '1∶20、1∶40')
    for j, name in enumerate(['直符收表长案', '传宣钟', '传宣鼓']):
        specimen(p, (10+j*228, 34, 220, 253), find('TONG', name), 40 if j == 0 else 20)
    p.note(19, 305, [('执殿轮值，北半置架铃，钟鼓在南。两侧翼台均有四级内木阶接次间。', JADE),
                     '张道陵与许逊在西，葛玄与丘弘济在东。四值公案各 3450 × 1140 × 880。', '闭朝前厅仅供递表候宣，未经许可不能经值房进入朝庭。'], size=5.45, dy=19)

    p = page.panel(14, 1865, 1360, 368, '07', 'A—A  南北纵剖 · 中道平穿，端门至内屏实距', '1∶100   /   北 → 南   /   轴心正切内屏，车驾绕其东')
    v = View(p, 212, 234, 100, True)
    timber_view(v, 11.5, [-9, 9], 6, 13.5, front=False, cut=True, hall='TONG', dim=False)
    v.line((-15, 0), (67, 0), INK, .83, 'section')
    v.rect((-3.5, 0, 5.5, 4.8), '#f1cb99', RUST, .86, 'sweep')
    v.rect((34.5, 0, 36.5, 3.8), FIR, INK, .73, 'wall')
    v.rect((58, 0, 61, 6.6), SAND, INK, .65, 'door')
    v.rect((58, 6.6, 61, 8.8), RED_WOOD, INK, .6, 'section')
    gate = View(p, v.X(59.5), v.y, 100, True)
    eaves(gate, 4, 8.8, 12, .26, True, False)
    eaves(gate, 3.4, 11.6, 16, .12, True)
    for a, c, tag in [(-9, 9, '18000'), (11.1, 34.5, '23400'), (34.5, 36.5, '2000'), (36.5, 58, '21500'), (58, 61, '3000')]:
        p.dimx(v.X(a), v.X(c), 252, tag, 237, 4.7)
    for x, h in [(10.9, 6), (38, 3.8), (65, 6.6)]:
        p.dimy(v.X(x), v.Y(h), v.Y(0), quant(h), fs=4.75)
    v.note(0, 15, '通明殿脊 +13.500', 5.6, RUST)
    v.note(1, 3, '9000 × 4800', 5, RUST)
    v.note(35.5, 5, '内屏', 5.5, JADE)
    v.note(59.5, 17.6, '端门 +16.000', 5.3, RUST)
    p.bar(66, 306, 100)
    p.note(178, 292, [('实线平穿 0%    /    抬阶仅限双翼。取车高 4800 mm，通明殿顶余 1200，端门顶余 1800。', JADE),
                      '内屏南缘 y=36.5，端门内缘 y=58。门扇开启后另伸至 y=56。四扇内屏总长 20 m，西偏 6 m。'], size=5.2, dy=16)
    rows = []
    for key in ('北行', '南行', '六列', '六列南行', '停驾再起', '西坪', '东坪'):
        g, d, idx, target, pose = W.out['hall'][key]
        rows.append([key, f'{d:.3f}', f'{d-g:.3f}', f'{g:.3f}', target.replace('通明殿', '')])
    p.table(964, 49, [62, 61, 56, 63, 143], ['动作', '实测 m', '扣差', '下界 m', '最窄障碍'], rows, height=25, fs=5.4, left=(0, 4))
    p.note(969, 278, [('门禁反证', RUST), '压距至 12 m 碰屏，洞口缩为 3.6 m 刮扇。', '保留原停位再照搬旧弯会撞端门东扇。', 'S′ 侧移 8.4，双弧间直段 1.223 m。'], dy=17)
    gate_details(page)
    return page


# ----- 05  西向两进府院 -----
def lei_map(p):
    v = View(p, 45, 51, 750)
    x0, y0 = 568, -812
    def pt(a):
        return a[0]-x0, a[1]-y0
    def road(points, w, col):
        q = [pt(a) for a in points]
        v.path(q, col, w*v.u, 'road')
        v.path(q, INK, .36, 'road', '4 2')
    for b in ('LEI', 'EYIN', 'NG', 'DRILL', 'DIP3', 'DIP2'):
        r = translate(W.rect('B_'+b), -x0, -y0)
        if r[0]*v.u+v.x < 6:
            continue
        v.rect(r, SAND if b == 'LEI' else PALE, LINE, .62)
        v.note(*pt(origin(b)), B[b]['name'], 5, RUST if b == 'LEI' else INK)
    v.path([pt((x, y)) for x, y in [(543, -620), (722, -620), (752, -580), (752, -523)]], FIR, 2.1, 'wall')
    road(W.path('HORSE')[:4], 8, '#ddbb73')
    road(W.path('CAMP'), 6, '#90bda4')
    road(W.path('BARK'), 8, '#deb273')
    road(W.path('PATROL')[:2], 6, '#c5d9cf')
    road(W.path('THUNDER'), 6, '#d9bf7c')
    x, y, _ = origin('LEI')
    v.path([pt((x+i, y+j)) for i, j in DISPATCH], RUST, 1.65, 'road', '5 2')
    for k in ('I42', 'I43', 'I45', 'I17'):
        i, j = pt(PT(k))
        v.rect(box(i, j, 4, 4), INK, None)
        v.note(i, j, k, 5.4, BLUE, 0, 8)
    v.note(*pt([750, -648]), '轮牧东路 8 m', 5.35, GOLD)
    v.note(*pt([815, -558]), '急令廊北出后折西', 5.25, RUST)
    v.note(*pt([780, -592]), '东巡道', 5, JADE)
    p.bar(44, 533, 750, 3, 25)
    p.note(196, 511, [('朱虚线  赴校场    /    赭带  轮牧', RUST),
                      '出北门先折西，不穿交马坪。', 'I42 按 001 候行线交替放行。'], size=5.2, dy=13)


def sheet_lei():
    page = Page(5, 2310, 2620, '05   太微东垣外北段   /   西府门、演雷坪、正殿与急令通道')
    p = page.panel(14, 77, 1740, 1444, '01', '九天应元府 · 两进院揭顶施工平面', '1∶50   /   B_LEI   (837, −516, 0) m   /   无星点   /   院界 80000 × 64000')
    v = View(p, 871, 735, 50)
    layers(v, 'LEI', 'LEI', lambda p: p.kind in ('pave', 'zone', 'platform'))
    axes(v, LEI_X, LEI_Y, (-40, -32, 40, 32), fs=4.95, cut=(1.6, -1.5))
    layers(v, 'LEI', 'LEI', lambda p: p.kind not in ('pave', 'zone', 'platform'))
    for s,_ in SIDE:
        p.line(v.X(40*s)+42*s, v.Y(0), v.X(40*s)+57*s, v.Y(0), INK,1.12,'section')
        p.arrow((v.X(40*s)+48*s,v.Y(0)+10),(v.X(40*s)+48*s,v.Y(0)),INK,.73,3.5)
        p.label(v.X(40*s)+48*s, v.Y(0)-6, 'C',5.2,INK)
    v.path(LEI_RING, JADE, .72, 'passage', '8 2 2 2')
    v.rect((-6.5, -7.8, 6.5, 7.8), None, VIOLET, .65, 'cut', '6 2')
    v.path([(24, 23), (24, -32)], RUST, 1.04, 'passage', '8 3')
    for y in (-28, -9, 10):
        v.arrow((24, y+4), (24, y), RUST, 1.13, 4.8)
    for s, title in NS:
        v.note(-25, s*10, ('北列  01—12' if s < 0 else '南列  13—24'), 6.1, RUST)
        v.note(-35, s*10, '雷门使者验令岗亭' if s < 0 else '门下待令亭', 5.55, INK)
        v.note(-34, s*20, title+'阵雷鼓架', 5.65, RUST)
        v.note(33.4, s*24, title+'雷兵值房', 5.65, INK)
        v.note(-5, s*21, title+'厢  /  '+('纠录典者司房' if s < 0 else '廉访典者司房'), 7.2, RUST, 0)
        v.note(-13, s*24, '公案', 5.6, GOLD)
        v.note(0, s*27.85, '案卷柜  深 550', 5.4, GOLD)
        v.note(0, s*16.4, '八级 150 / 350', 5.2, RUST)
        v.note(6, s*12.6, title+'廊', 5.6, JADE)
        for j in range(12):
            x, y = -30+2.2*(j % 6), s*(8+4*(j//6))
            v.note(x, y+s*.83, f'{j+1+(12 if s > 0 else 0):02}', 4.3, RUST)
    for s, title in SIDE:
        v.note(s*11.7, -6, title+'廊', 5.55, JADE)
    v.note(-39, .8, '西府门', 6.4, RUST)
    v.note(-36.2, 2.2, '6000 × 6500', 5.35, GOLD)
    v.note(-24, -3.6, '前院 · 演雷坪', 8.1, JADE)
    v.note(-24, 3.9, '二十四天君点卯列位碑', 6.1, INK)
    v.note(0, 3.3, '九天应元正殿', 7.5, RUST)
    v.note(0, 4.55, '高台 +1.200  /  中央挑空', 5.45, INK)
    v.note(-4.1, -5.2, '雷阵沙盘', 5.6, JADE)
    v.note(-3.8, 6.7, '雌雄蛟龙金鞭仪仗架', 5.2, GOLD)
    v.note(5.2, 0, '闻仲法坛', 5.5, GOLD)
    v.note(5, -4.9, '坛面 +1.800', 5.1, RUST)
    v.note(24, -31, '北门净 5000', 5.75, RUST)
    v.note(23.7, -18, '急令发兵廊', 6.3, RUST)
    v.note(32.3, .4, '东后院', 7.35, INK)
    v.note(31.7, -4, '军令交接架', 5.25, RUST)
    v.note(32, 3, '催发铜铎', 5.25, RUST)
    v.note(-34, 28.4, '院坪 ±0.000', 5.65, JADE)
    for y in (-1.32, 1.32):
        v.arrow((-38, y), (-18.2, y), GOLD, .7, 4.2)
    p.bar(63, 1405, 50)
    p.note(245, 1399, [('外院验令 → 演雷坪 → 西陛 → 正殿    /    司房独门取卷，急令从后院廊北出。', JADE),
                       '全院为本作选址，点卯碑仅作列位，无天文星点。二十四天君与三十六雷将不合编。'], dy=16, size=6)
    p.note(1170, 1399, [('分组  /  GATE、PARADE、HALL、JIULU、LIANFANG、ORDER', VIOLET),
                        '檐下每段独立切顶，门闭与卷柜后保持视线遮挡。'], dy=16, size=5.9)

    p = page.panel(1764, 77, 532, 558, '02', '北巡道与急令出勤', '1∶750   /   001 北门分流')
    lei_map(p)
    p = page.panel(1764, 645, 532, 397, '03', '西门交接与标高', '1∶100   /   西 → 东')
    v = View(p, 41, 116)
    v.rect((0, -3, 45, 3), SAND, GOLD, .52, 'road')
    # 标出门楼墩实皮，沿口截取两端，闭门两相向表面用实厚画。
    for s,_ in NS:
        v.rect((-3,3*s,5,7*s),FIR,INK,.46,'wall')
        v.rect((45,3*s,45.6,7*s),FIR,INK,.46,'wall')
        v.rect((45.6,3*s,48.2,5*s),FIR,INK,.46,'wall')
    v.rect((-.18,-3,0,3),RUST,INK,.32,'door')
    v.rect((45,-3,45.16,3),RUST,INK,.32,'door')
    v.rect((25, -7, 31, 7), PALE, JADE, .52, 'road')
    for i in (0, 28, 45):
        v.line((i, -4.4), (i, 4.4), RUST, .63, 'seam')
    p.dimx(v.X(0), v.X(28), 39, '28000', 65)
    p.dimx(v.X(28), v.X(45), 39, '17000', 65)
    p.dimx(v.X(0), v.X(5), 199, '门下 5000', 187, 4.8)
    p.dimx(v.X(5), v.X(45), 199, '露天 40000', 187, 4.8)
    p.dimx(v.X(0), v.X(45), 219, '两扇外脸净距 45000', 200, 5)
    v.note(5, 0, '东太阴门 X752', 5.35, RUST)
    v.note(28, 0, 'I45', 5.1, RUST, 1, 11)
    v.note(39.2, 0, '西府门 X797', 5.35, RUST)
    p.note(18, 242, [('门扇外脸净距 45.000 m    /    同轴 Y −516.000    /    Z ±0.000', JADE),
                      '东太阴门扇厚 180 朝西收。门下 5000 及露天 40000 均保净口 6000 × 6500。',
                      '西门外脸至 I45 为 17 m，至东巡道有效边 14 m。两太阳门保持实墙。',
                      '北侧内廊净道宽 5000，急令步队宽 3000。由北口赴校场，不借朝庭。',
                      '西门访客仍可沿 I45 转南至端门外横路。'], dy=19, size=5.55)
    p.bar(45, 363, 100, 5, 2)
    p = page.panel(1764, 1052, 532, 469, '04', '门廊与工况控制', '世界标高 m')
    p.table(12, 37, [112, 117, 110, 169], ['所在', '地坪 / 梁底', '净高', '做法'], [
        ['西府门', '0 / 6.50', '6500', '门扇平移入南北槽'],
        ['前院两亭', '0 / 5.20', '5200', '收令与候令分亭'],
        ['正殿', '1.20 / 6.80', '5600', '高台四面回廊'],
        ['北厢', '0 / 5.60', '5600', '纠录典者独卷柜'],
        ['南厢', '0 / 5.60', '5600', '廉访典者独卷柜'],
        ['后院值房', '0 / 5.20', '5200', '两值房西门向廊'],
        ['急令发兵廊', '0 / 5.60', '5600', '北门净高 5000'],
    ], 23, 5.55, left=(0, 3))
    p.note(17, 246, [('主殿关键尺寸', RUST), '台明 28000 × 30000，殿身 20000 × 22000，墙厚 500。',
                     '台阶 8 × 150 / 350，法坛另起四级。金柱 Ø680，础 1040 方。',
                     '外廊柱 Ø560，础 800 方。连续环道可放净宽 2900。',
                     '西殿门 5400 × 4800，东门为移扇，避法坛后角。', '',
                     ('触发区域', VIOLET), '正殿 FG_TG_B_LEI_01_HALL_ROOF 切顶保影。',
                     '司房与后廊各用独立编号，不随法坛开门提前显露。', '檐下 5600，切顶 5400，墙头留实心 Top Cap。'], size=5.65, dy=21)

    for j, (x, tag, title, side, section) in enumerate([
            (14, '05', '应元正殿西正立面', False, False), (790, '06', 'B—B  西东纵剖 · 法坛与台陛', True, True),
            (1554, '07', 'A—A  南北横剖 · 回廊与挑空', False, True)]):
        width = 766 if j == 0 else 754 if j == 1 else 742
        p = page.panel(x, 1531, width, 451, tag, title, '1∶50   /   台面 Z +1.200')
        v = View(p, width/2, 373, 50, True)
        grid = [-13.55, -10, -6.5, 6.5, 10, 13.55] if side else [-14.6, -11, -7.8, -4, 4, 7.8, 11, 14.6]
        if j == 0:
            grid = [-14.6, -8, -4, 4, 8, 14.6]
        timber_view(v, 15.5 if side else 16.5, grid, 5.6, 15.8, base=1.2, cut=section, front=not side,
                    gate=5.4, high=4.8, foot=.21, floor_z=1.2, plumb=False, hall='LEI',
                    face=('LEI',1,-10,1.2), base_radius=14 if side else 15)
        if j == 1:
            v.rect((1.8, 0, 7.8, .6), SAND, INK, .86, 'section')
            stairs_profile(v, 1.8, .6, 4, .15, .35, -1)
            for name in ('闻仲法座', '闻仲雷令案'):
                it = find('LEI', name)
                elevation_item(v, it, it.xyz[0], .6, False, False)
            for s in (-1, 1):
                stairs_profile(v, 14*s, 0, 8, .15, .35, s)
            v.note(4.5, 4.1, '闻仲法坛', 5.25, RUST)
        if j == 2:
            v.note(0, 8.4, '中央挑空', 5.7, VIOLET)
        if j == 0:
            for k in range(8):
                v.line((-3.2, -.15*k), (3.2, -.15*k), INK, .5, 'stairs')
        p.bar(34, 432, 50, 3)
        p.text(width/2, 431, ['面西受令  ·  左北右南', '西 → 东   /   坛面 +1.800', '北 → 南   /   主廊内槽独立切顶'][j], 5.6, JADE, weight=700)
    p = page.panel(14, 1992, 2282, 231, '08', '雷府专用器具与两进轴序', '单件放样   /   顶标为物件自高')
    for i, (name, scale) in enumerate([('闻仲法坛', 40), ('九天应元雷阵沙盘', 30), ('雌雄蛟龙金鞭仪仗架', 30),
                                       ('二十四天君点卯列位碑 01', 20), ('北阵演雷鼓架', 30), ('纠录典者公案', 25)]):
        specimen(p, (10+i*251, 31, 243, 190), find('LEI', name), scale)
    p.note(1545, 60, [('两进轴序与出勤条件', RUST), '西门外脸 −40 → 西阶脚 −16.8 → 正殿中心 0 → 东阶脚 +16.8 → 后廊 +24。',
                       '迎令中路与南北列碑分开。碑间只作点卯站位，主要通路绕碑列两端。',
                       '北门外 10 m 折西，至 X780 接巡道。轮牧东路最近净隔 48.915 m。',
                       '金鞭为仪仗旧形，法座麒麟纹不另立坐骑。', '全部专件挂 B_LEI，按栋号独立分组。'], size=6.2, dy=26)
    lei_long_section(page)
    return page


# ----- 04  明堂与灵台、殿后七营和办事诸署 -----
def floorplan(p, b, x, y, scale=100, *, grid=None, cut=None, select=None, background=None):
    v = View(p, x, y, scale)
    l, w, _ = size(b)
    low = {'pave', 'zone', 'platform'}
    if background:
        background(v)
    layers(v, b, b, lambda t: t.kind in low and (select is None or select(t)))
    if grid is None:
        grid = HALL_GRID[b]
    if grid:
        axes(v, *grid, box(0, 0, l, w), cut=cut)
    layers(v, b, b, lambda t: t.kind not in low and (select is None or select(t)))
    return v


def ritual_sheet(page):
    p = page.panel(14, 77, 1022, 774, '01', '明堂 · 四面五室与宗祀前庭', '1∶80   /   B_MING   ·   Z +1.000')
    v = floorplan(p, 'MING', 511, 361, 80, cut=(0, 1.45),select=lambda q:'_LINK-' not in q.id)
    v.note(0, -11, '北室 · 冬令', 6.6, JADE, 0)
    v.note(0, 11, '南室 · 夏令', 6.6, JADE, 0)
    v.note(-16, 0, '西室 · 秋令', 6.65, JADE)
    v.note(16, 0, '东室 · 春令', 6.65, JADE)
    v.note(0, -4.8, '中室 · 宗祀礼坛 +1.600', 5.85, RUST)
    v.note(0, 18, '前庭  /  南接朝天桥北路', 6.2, GOLD)
    v.note(0, 25, '八级 125 / 750', 5.5, RUST)
    v.note(28.6, 0, '东门', 5.5, RUST)
    v.note(-28.6, 0, '西门', 5.5, RUST)
    for label in ['太常卿正祀典籍案', '正祀典籍格', '东室祭馔分供案']:
        item_labels(v, 'MING', [label], fs=5.55)
    for n in '东西南北':
        item_labels(v, 'MING', [(n+'室月令颁布案', '月令案', GOLD)], fs=4.85)
    p.note(65, 674, [('五室共廊，四门同高', JADE), '宗祀坛四级，西室核正祀、东室进祭馔。', '五方五帝应时临礼，太常卿主持筹备。'], size=5.4, dy=14)
    p.note(682, 674, [('主轴 382, −146    /    前庭朝南', RUST), '东支接右掖门，西转灵台东阶。', '明堂供案与太白议事厅分置。'], size=5.3, dy=14)
    p.bar(90, 748, 80, 5)
    p.text(505, 746, '院界 68000 × 44000  /  南端接 MING 起点 (382, −124, +1)   ·   阶脚见 21', 5.35, MUTED)
    p = page.panel(1046, 77, 698, 774, '02', '灵台 · 西临出水岩岸', '1∶80   /   B_OBS   ·   Z +5.000')
    v = View(p, 404, 338, 80)
    # W2 的东岸在 X=285，台边在 291，保留六米缓冲。图示东半幅、水位与河心。
    v.rect((-30.4, -18.8, -24, 18.8), WATER, BLUE, .5, 'water')
    v.arrow((-29, -14), (-29, 13), BLUE, .9, 5)
    v.poly([(-24, -18.8), (-19, -18), (-17.4, -10), (-19, 2), (-17, 12), (-19, 18.8), (-24, 18.8)],
           '#d3dcd0', None, .56, 'rock')
    for y in range(-16, 17, 4):
        v.path([(-23.8, y), (-23.3, y+.7), (-22.9, y-.4), (-22.3, y+.2)], LINE, .4, 'rock')
    v = floorplan(p, 'OBS', 404, 338, 80, grid=([-18, -11.5, -3.5, 2, 11, 18], [-16, -13, -5, 3, 11, 16]), cut=(0, 0))
    v.note(-27, -16, 'W2', 5.5, BLUE)
    v.note(-27, 14.6, '向南', 5.4, BLUE)
    v.note(-15, 0, '西俯', 5.6, JADE)
    v.note(-7.5, 5.65, '观天浑仪 · 圆台', 5.7, RUST)
    v.note(-7.5, -5.25, '转动净径 5600', 5.05, GOLD)
    v.note(8, -7, '气运记录室', 5.35, RUST)
    v.note(6, -10.5, '记录案', 4.65, GOLD)
    v.note(14.5, -9, '气运录柜', 4.6, GOLD)
    v.note(-6, 10, '圭表', 5.35, JADE)
    v.note(14.5, 2.6, '向西上二十级', 5.15, RUST)
    v.note(6, 14.3, '南、北、西三面低石栏   H 920', 5.5, JADE)
    p.note(23, 581, [('水岸断面   /   LEDGE  (280, −146, −2.14) m', BLUE),
                     '渠底 −4.50，汛水 −1.88，水宽 10 m，东岸至台面西边 6 m。',
                     '北为内湖来水，南往 JOIN。低栏以西断崖不通，东口外不设第四面栏。',
                     ('台地高差   /   PATROL 终点 (327, −146, +2) m', RUST),
                     '东口宽 6000，20 × 150 / 350 升至 +5。圆台东口四级再上 +0.60。',
                     '司天正由东阶上台，记录室朝南。观测位与记录案之间留平面通路。'], size=5.65, dy=24)
    p.bar(50, 744, 80, 4)
    p.text(356, 742, '岩岸背面限制镜头，台阶与低栏保碰撞。', 5.5, MUTED)

    p = page.panel(1754, 77, 1352, 376, '03', '明堂南立面与 A—A 纵剖', '1∶100   /   颁令、宗祀同用中室')
    for i, (x, r, grid) in enumerate([(388, 34, HALL_GRID['MING'][0]), (1050, 22, [-20, -15, -7, 7, 15, 20])]):
        s = View(p, x, 271, 100, True)
        timber_view(s, r, grid, 5.6, 19, base=1, cut=bool(i), front=not i, gate=5.6, high=4.8,
                    floor_z=1, face=('MING',0,15))
        if i:
            elevation_item(s, find('MING', '明堂中央宗祀礼坛'), 0, 0, True, False)
            elevation_item(s, find('MING', '宗祀铜鼎'), 0, .6, True, False)
            s.note(0, 4.2, '中室礼坛', 5.35, RUST)
    p.bar(49, 346, 100)
    p.note(195, 335, [('深檐围廊。梁底 +6.600，切顶 +6.400，屋脊 +20.000。窗下实槛高 1100。', JADE),
                      '内隔墙 360，外墙 480，四向联门不得以展架封堵。前庭南踏道至 TURN_M，总升 1 m。'], dy=16, size=5.45)

    p = page.panel(1754, 463, 1352, 388, '04', '灵台 B—B 岩岸横剖与浑仪立样', '1∶80  /  1∶25   ·   水位取世界 Z')
    v = View(p, 483, 234, 80, True)
    v.poly([(-34, -4.5), (-24, -4.5), (-21, -.8), (-19.6, .2), (-18, 4.4), (11, 4.4),
            (18, 2), (26, 2), (26, -6.1), (-34, -6.1)], '#cbd5c5', FIR, .78, 'section')
    v.rect((-34, -4.5, -24, -2.14), WATER, BLUE, .4, 'water')
    v.line((-34, -1.88), (-24, -1.88), BLUE, .48, 'water', '4 2')
    v.rect((-18, 4.4, 11, 5), STONE_FILL, INK, .67, 'section')
    v.rect((-18, 5, -17.56, 5.92), STONE_FILL, INK, .45, 'rail')
    stairs_profile(v, 11, 5, 20, .15, .35)
    v.line((11, 2), (26, 2), INK, .8, 'section')
    for q in ('浑仪圆台', '灵台观天浑仪'):
        it = find('OBS', q)
        elevation_item(v, it, -7.5, 5+it.xyz[2], False, False)
    v.note(-29, -.46, '−2.140 / 汛 −1.880', 5.25, BLUE)
    v.note(-16, 7, '石栏 +5.920', 5.05, RUST)
    v.note(5, 6.3, '台面 +5.000', 5.6, RUST)
    v.note(21.5, 3.4, '阶脚 +2.000', 5.35, JADE)
    v.note(-7.5, 12.8, '浑仪顶 +11.400', 5.6, GOLD)
    p.dimx(v.X(-24), v.X(-18), 333, '6000', 314)
    p.dimx(v.X(-18), v.X(18), 333, '36000', 314)
    p.dimx(v.X(11), v.X(18), 259, '7000', 244)
    p.dimy(v.X(26)+15, v.Y(5), v.Y(2), '3000')
    p.bar(62, 361, 80)
    specimen(p, (943, 36, 386, 335), find('OBS', '灵台观天浑仪'), 25)


def rear_sheet(page):
    p = page.panel(14, 861, 813, 825, '05', '后殿 · 北接常陈，南通凌霄', '1∶100   /   Z +3.000')
    v = View(p, 408, 342)
    layers(v, 'REAR', 'REAR', lambda t: t.kind == 'pave')
    axes(v, *HALL_GRID['REAR'], (-33, -26, 33, 19), total=False)
    p.dimx(v.X(-33), v.X(33), 43, '66000', 51)
    p.dimy(v.X(33)+13, v.Y(-19), v.Y(19), '38000', v.X(33)+6)
    layers(v, 'REAR', 'REAR', lambda t: t.kind != 'pave')
    for s, n in SIDE:
        v.note(s*19, 2.4, n+'暖阁', 5.8, JADE)
        v.note(s*20, 8, '封牍柜', 5.05, GOLD)
    v.note(-5, -4.6, '玉帝阅奏案', 5.6, RUST)
    v.note(0, 4.8, '后殿', 6.7, RUST)
    v.note(-9, -23.6, '北阶升 3 m', 5.65, RUST)
    v.note(0, 29, '夹道', 5.65, JADE)
    v.note(0, 36.2, '净宽 8000', 5.1, JADE)
    p.note(37, 592, [('后殿北坡脚', RUST), '常陈南巡线 Y −516，北阶脚 Y −506。', '20 × 150 / 350，顶面接 +3.000。', '通北门不穿两营院内。'], dy=19, size=5.55)
    p.note(508, 593, [('后殿南夹道', JADE), 'Y −461 至 −435，长 26 m。', '与凌霄同高，接其北移门。', '玉帝退朝不经文书库。'], dy=19, size=5.4)
    p.bar(51, 785, 100)
    p.text(408, 799, '南接 002   /   凌霄殿北沿', 5.5, JADE, weight=700)

    p = page.panel(837, 861, 666, 825, '06', '文书库 · 东口收卷', '1∶100   /   Z +2.000')
    v = floorplan(p, 'ARCH', 313, 314)
    v.note(0, 0, '穿库中巷', 5.3, JADE)
    for s, n in SIDE:
        v.note(10*s, 2, n+'检卷案', 5.35, GOLD)
        v.note(8*s, -10, n+'架', 5.25, RUST)
    v.note(24.3, -4, '16 级', 5.2, RUST)
    p.bar(34, 576, 100)
    p.note(156, 562, [('档架 16 件   /   两端留巷，架深含背板。', JADE),
                      '最近两列净隔 2250，主通道留在中轴，东阶接郎卫巡道。'], size=5.45, dy=15)
    specimen(p, (13, 605, 379, 205), find('ARCH', '文书库西架 1列1段'), 40, '实深 550  ·  十二格档架立面')
    p.note(409, 630, [('东口', RUST), '16 × 125 / 320，宽 5000。', '郎署侍卫轮守库外。', '', ('归档', JADE),
                      '例行考课归文昌。', '直符急递归通明殿。', '卷匣从检卷案分两排上架。'], size=5.2, dy=20)

    p = page.panel(1513, 861, 896, 825, '07', '郎署十五庐 · 五列三进', '1∶100   /   B_LANG   ·   Z +2.000')
    v = floorplan(p, 'LANG', 419, 389, grid=(HUT_X, HUT_Y),select=lambda q:'_LINK-' not in q.id)
    for i, (x, y) in enumerate(itertools.product(HUT_X, HUT_Y), 1):
        v.note(x, y+1, f'{i:02} 庐', 5, RUST, 0)
    v.note(0, -26.6, '北接郎将望楼  /  见 22', 5.65, JADE)
    v.note(0, 9.5, '横巷 7000', 5.5, JADE)
    v.note(0, -9.5, '值榻在西  ·  戈架与巡符案在东', 5.6, JADE)
    v.note(36.8, -4, '东阶', 5.35, RUST)
    p.bar(50, 772, 100)
    p.note(205, 723, [('编序自西北向南，三庐一列。每庐屋面 10000 × 12000，净门 2800。', JADE),
                      '北岗去望楼，东岗下东阶到北巡线。夜值与库外轮守走北巷。', '东西列间屋檐净隔 3000，南北巷 7000。各庐瓦顶与戈架分组。'], size=5.75, dy=22)

    p = page.panel(2419, 861, 687, 825, '08', '郎将望楼 · 上下层与楼梯井', '1∶80')
    for j, x in enumerate((177, 507)):
        v = View(p, x, 189, 80)
        layers(v, 'WATCH', 'WATCH', lambda t: (j == 0 and t.xyz[2] < 5.6) or
               (j == 1 and (t.xyz[2] >= 5.6 or t.name == '东返跑')))
        v.note(2, -2.2 if j else 2, '警鼓' if j else '巡符案', 5.25, RUST)
        if j:
            v.note(-6.6, -2, '井', 5.45, VIOLET)
        p.dimx(x-112.5, x+112.5, 74, '18000', 95)
        p.dimy(x+123, 101.5, 276.5, '14000')
        p.text(x, 302, '二层  +8.000' if j else '首层  +2.000', 5.75, JADE, weight=700)
    v = View(p, 328, 596, 80, True)
    timber_view(v, 9, [-7.6, -3.5, 3.5, 7.6], 11.6, 19, cut=True, double=True, floor_z=2, plumb=False)
    v.rect((-3, 5.6, 8, 6), STONE_FILL, INK, .6, 'section')
    p.dimy(v.X(-9)-43, v.Y(5.6), v.Y(0), '5600', left=True)
    p.dimy(v.X(-9)-43, v.Y(11.6), v.Y(6), '5600', left=True)
    v.note(-6, 7, '梯井', 5.2, VIOLET)
    v.note(2, 7.3, '上层', 5.4, JADE)
    p.note(31, 650, [('西跑向北 20 级 → 北折平台 +5.000 → 东返向南 20 级。', RUST),
                     '踢高 150，踏深 340，跑宽 2100。上层楼板厚 400，西侧不封梯井。',
                     '屋脊 +21.000。上行 65% 再切层，下行低于 35% 恢复下层。',
                     '楼下值守不联切警鼓。隐藏楼层停拾取，弹道碰撞保留。'], size=5.6, dy=22)
    p.bar(54, 783, 80)


def camps_sheet(page):
    for side, (b, cells0) in enumerate(CAMPS.items()):
        p = page.panel(14+956*side, 1696, 946, 808, f'{9+side:02}', B[b]['name']+' · '+('四营' if not side else '三营与宿卫独院'),
                       '1∶100   /   北门外出勤见 001')
        v = floorplan(p, b, 475, 408, grid=([-37.5, -20, -2.5, 2.5, 20, 37.5], [-27, -15, -3, 1, 13, 25]))
        for j, (x, y) in enumerate([(-20, -15), (20, -15), (-20, 13), (20, 13)], side*4+1):
            v.note(x, y+6, f'常陈第{j}营' if j <= 7 else '宿卫独院', 6.9, RUST, 0)
            v.note(x, y-7.5, '军簿案', 5.25, GOLD)
            for s in (-1, 1):
                v.note(x+s*9, y-4, '值榻', 4.65, MUTED)
                v.note(x+s*12, y+5, '戈架', 4.75, MUTED)
        v.note(0, -1, '横巷 4000', 5.4, JADE)
        v.note(0, 26.75, '南接常陈巡线', 5.45, JADE)
        p.bar(40, 774, 100)
        p.note(185, 756, [('军簿与兵架分居北房、前院。中缝 5000，外线转北门至校场。', JADE),
                          '每院 35000 × 24000，正房 28000 × 11000，梁下 5200。'+
                          ('东南独院属宿卫。' if side else '虎贲另驻三台道。')], size=5.5, dy=16)
    p = page.panel(1926, 1696, 742, 808, '11', '仪仗场 · 西官署南', '1∶100   /   B_GUARD')
    v = floorplan(p, 'GUARD', 373, 408, grid=([-24, -15, 0, 15, 24], [-22, -11, 0, 11, 22]))
    v.note(0, 3, '仪仗演列', 7, JADE)
    v.note(0, -26, '点列鼓', 5.4, RUST)
    for s, n in SIDE:
        v.note(24*s, -5.5, n+'列架', 5.25, RUST)
        v.note(s*15, -5.5, '仪幢', 5.35, GOLD)
    p.bar(47, 774, 100)
    p.note(181, 756, [('两列幢距 30000，架靠外。场心留空。', JADE), '南接右掖，东转西庑。不得打通西太阳门封墙。'], size=5.45, dy=16)
    p = page.panel(2678, 1696, 428, 808, '12', '东庑北端 · 太微谒者亭', '1∶80')
    v = View(p, 213, 200, 80)
    v.rect((-6.5, -5, 6.5, 7), PALE, None)
    axes(v, [-3.4, 3.4], [-3.25, 3.25], (-4, -4, 4, 4))
    for part in PARTS['EWU']:
        if '_YEZHE-' in part.id:
            draw_part(v, part, rect=translate(part.rect, 0, 44))
    v.note(0, 2, '核帖案', 5.3, RUST)
    v.note(2.64, 0, '匣架', 4.9, RUST)
    p.text(210, 319, '亭在廊下，东庑为父基点，亭心 Z ±0.000', 5.35, MUTED)
    p.bar(75, 363, 80)
    p.line(16, 395, 410, 395, GRID, .4, 'frame')
    v = View(p, 211, 553, 80, True)
    for x in (-3.4, 3.4):
        v.rect((x-.22, 0, x+.22, 5.2), RED_WOOD, INK, .46, 'post')
    v.rect((-4, 5.2, 4, 5.6), FIR, INK, .68, 'section')
    v.rect((-6.5, 5.6, 6.5, 5.94), GOLD, INK, .42, 'section')
    eaves(v, 6.5, 5.94, 10, .16, False)
    elevation_item(v, find('EWU', '太微谒者核帖案'), 0, 0, False, False)
    p.dimy(v.X(6.5)+12, v.Y(5.2), v.Y(0), '5200')
    p.dimx(v.X(-6.5), v.X(6.5), 571, '13000', 558)
    p.note(25, 627, [('左执法楼东北 · 赞引处', RUST), '亭柱 Ø440，柱距 6800 × 6500。',
                      '亭帽至 +5.600，接庑架下皮。', '东留名帖匣架，朝班由西面向庭。', '北端亭心 (653, −313, 0) m。',
                      '东庑南端角门见 003。'], size=5.55, dy=26)


def office_sheet(page):
    for i, b in enumerate(('WOFF', 'EOFF', 'COUNCIL')):
        p = page.panel(14+784*i, 2514, 774, 814, str(13+i), B[b]['name']+' · '+
                       ['纠察与临朝', '外事接引', '对席议事'][i], f'1∶100   /   B_{b}   ·   Z ±0.000')
        v = floorplan(p, b, 387, 375 if i < 2 else 309,select=lambda q:'_LINK-' not in q.id)
        if i < 2:
            v.note(0, -6, '闻仲临朝纠察' if not i else '太白金星外事', 6.35, RUST)
            v.note(0, 6, '折屏', 5.35, GOLD)
            for s, n in SIDE:
                v.note(s*17, -8, n+'厢录事', 5.35, JADE)
                v.note(s*22, 12, '格柜', 5.35, GOLD)
            v.note(26*(1 if i == 0 else -1), 0, '接庑', 5.5, RUST)
            p.note(44, 696, [('外廊与两庑廊门相接，过街石见 23。主轴折屏两侧留通道。', JADE),
                              '南接仪仗场。雷府本署与右执法楼分别放样。' if i == 0 else
                              '南接议事厅，再南转左掖纵路到来使馆。', '主厅梁下 5600，四门上口分设过梁。'], dy=19, size=5.65)
        else:
            v.note(-5.4, 0, '西列', 5.7, JADE)
            v.note(5.4, 0, '东列', 5.7, JADE)
            v.note(0, 0, '议事中路', 5.7, RUST)
            v.note(17, -6.4, '山河屏', 5.45, GOLD)
            q = View(p, 388, 677, 100, True)
            timber_view(q, 31, [-28, -23, -16, -8, 8, 16, 23, 28], 5.6, 13, cut=True, double=False, dim=False)
            p.dimy(725, q.Y(5.6), q.Y(0), '5600')
            p.note(35, 714, [('长案 12000 × 2000，主客对席，案间 8800。', JADE),
                              '北往东官署，南往左掖门。外客候宣另用通明殿东轩。'], size=5.55, dy=17)
        p.bar(52, 784, 100)
    for j, b in enumerate(('WAIT', 'GUEST')):
        p = page.panel(2366, 2514+j*412, 740, 402, str(16+j), B[b]['name']+' · '+('右掖门外' if not j else '左掖门外'),
                       '1∶100   /   B_'+b)
        v = floorplan(p, b, 369, 214)
        v.note(0, -8.5, '向'+('右掖门' if not j else '左掖门'), 5.2, RUST)
        for s, n in SIDE:
            v.note(s*17, 3, '候朝榻' if not j else '外使榻', 5.35, GOLD)
            v.note(s*6, -2, n+'案', 5, RUST)
            v.note(s*17, -2, '长凳' if not j else '茶几', 5.1, JADE)
        p.bar(45, 375, 100)
        p.text(405, 372, ('百官由北出院，向东就右掖门。' if not j else '来使由北出馆，向西就左掖门。')+
               '两侧分间，各有寄物柜。', 5.45, MUTED)

    p = page.panel(14, 3338, 1137, 372, '18', '后殿南正立面与文书库横剖', '1∶100   /   台地落差 1000')
    for x, b, r, z in [(342, 'REAR', 33, 3), (906, 'ARCH', 22, 2)]:
        v = View(p, x, 235, 100, True)
        timber_view(v, r, [u for u in HALL_GRID[b][0] if u], 5.6, size(b)[2], base=z, cut=b == 'ARCH',
                    double=b == 'REAR', gate=5.6, high=4.8, dim=False, face=('REAR',0,11))
        if b == 'ARCH':
            for a in (-14, -11.2, -7.6, -4, 4, 7.6, 11.2, 14):
                v.rect((a-.275, 0, a+.275, 2.68), SAND, INK, .4, 'detail')
        p.dimx(v.X(-r), v.X(r), 282, quant(r*2), 269)
        p.text(x, 61, f'{B[b]["name"]}   /   梁底 +{z+5.6:.3f}    ·    脊顶 +{z+size(b)[2]:.3f}', 5.8, JADE, weight=700)
    p.bar(43, 336, 100)
    p.note(214, 321, [('库内档架高度 2680，梁下余 2920。端部留 1360，主横巷在两段架间。', JADE),
                      '文书库由东阶落地，后殿经北阶落地。两台各自接到巡路。'], size=5.5, dy=17)
    p = page.panel(1161, 3338, 1177, 372, '19', '营房、值庐与官署立样', '1∶100')
    for x, r, grid, b, beam in [(192, 15.5, [-14, -8, -4, 4, 8, 14], 'CAMPW', 5.2),
                                (438, 5, [-4.5, -2.4, 2.4, 4.5], 'LANG', 5.2),
                                (829, 31.5, [i for i in HALL_GRID['EOFF'][0] if i], 'EOFF', 5.6)]:
        v = View(p, x, 202, 100, True)
        timber_view(v, r, grid, beam, size(b)[2], double=False, gate=2.8 if b == 'LANG' else 5.6,
                    high=3.5 if b == 'LANG' else 4.8, dim=False, face={'EOFF':('EOFF',0,20),
                        'LANG':('LANG',0,5,0,0,'_H08-')}.get(b))
        p.dimx(v.X(-r), v.X(r), 220, quant(r*2), 205)
        p.text(x, 49, {'CAMPW':'营正房', 'LANG':'一庐正面', 'EOFF':'东官署南正面'}[b], 5.65, JADE, weight=700)
    p.bar(40, 334, 100)
    p.note(169, 269, [('营房开前廊，庐门净 2800。官署两厢与主厅按隔扇分开。', JADE),
                      '营列 09、10，郎署 07，东西官署 13、14。梁下至少 5200。', '檐口与瓦当随栋切顶，屋面隐藏后保留实心墙头和阴影。'], size=5.6, dy=23)
    p = page.panel(2348, 3338, 758, 372, '20', '标高与使用索引', '详查单件表   /   以 Z 为基面')
    ids = ['MING','OBS','REAR','ARCH','LANG','WATCH','CAMPW','CAMPE','WOFF','EOFF','COUNCIL','WAIT','GUEST']
    rows = [(B[b]['name'], 'B_'+b, joinxyz(origin(b)), joinxyz(size(b)), '、'.join(B[b]['people']) or '见分图') for b in ids]
    p.table(12, 33, [115, 115, 164, 132, 208], ['建筑', '父点', '底面中心 m', '外廓 m', '主要使用者'], rows, 21.3, 5.7, left=(0, 1, 4))
    p.text(379, 351, '东庑亭使用 B_EWU 父点、YEZHE 子组。东南别院只归宿卫，常陈共七营。', 5.7, RUST, weight=600)


def rear_links(page):
    # 仅在连接详图展开建筑界外的接件，全部沿用原物件编号与局部坐标。
    p=page.panel(14,3720,950,370,'21','明堂阶脚与横街南补铺','1∶100   /   TURN_M    ·    北上')
    v=View(p,331,147,100)
    v.rect((-30,-3,30,3),PALE,LINE,.51,'road')
    v.rect((-3,3,3,11),PALE,LINE,.5,'road')
    v.rect((-27,-8,27,-6),SAND,INK,.6,'floor')
    t=find('MING','阶前横街南补铺')
    stair=find('MING','接朝天桥北路前庭六米踏道')
    for q in (t,stair):
        draw_part(v,q,'MING',translate(q.rect,0,-28))
    path=STATUS['forecourt'][0]
    for a,c in pairs(path):
        ribbon(v,a,c,6,'#c7e3d8',JADE,False)
    for a in path[1:-1]:
        v.oval(*a,3,None,'#c7e3d8',None)
    for a,c in pairs(path):
        v.arrow(a,c,JADE,.72,4.3,True)
    v.line((-29,0),(29,0),MUTED,.41,'grid','4 2')
    v.oval(0,0,.21,None,RUST,RUST)
    p.dimx(v.X(-4),v.X(4),48,'8000',65,5.1)
    p.dimx(v.X(-24),v.X(24),277,'南补铺 48000',220,5.15)
    p.dimy(v.X(26),v.Y(3),v.Y(7),'4000',v.X(24),4.9)
    for y in (-6,0):
        v.line((4.2,y),(12.25,y),GOLD,.32,'dimension')
        v.line((11.8,y+.2),(12.2,y-.2),GOLD,.62,'dimension')
    v.line((12,-6),(12,0),GOLD,.42,'dimension')
    v.note(13.8,-4.4,'6000',5.1,GOLD)
    v.note(-15,-4.5,'明堂南沿  +1.000',5.45,GOLD)
    v.note(12,-1.7,'右掖门方向',5.4,JADE)
    v.note(-14,-1.7,'西往灵台',5.4,JADE)
    v.note(0,8.8,'朝天桥北引',5.05,RUST)
    p.bar(52,327,100,5,2)
    p.note(199,311,[('青带净宽 6000，沿原横街两端收回。',JADE),
                   '实线为铺面边，灰虚线为原街轴。新面与纵路相交处仅铺一次。'],dy=18,size=5.55)
    p.note(675,59,[('从右掖往灵台',JADE),'横街沿 Y −118 到明堂。','原轴下的北半幅有阶，不作横行带。',
             '在 X358 至 406 向南补铺 4 m。','穿过阶脚处取 Y −114.5，','阶沿和铺面南沿各余 500。',('颁令、宗祀入堂',RUST),
             '从 TURN_M 转北，阶宽 8000。','踏步 8 × 125 / 750，水平长 6000。','南口 Z 0，北口 Z +1.000。','明堂地坪与两侧接缝见 01。'],size=5.6,dy=25)

    p=page.panel(974,3720,831,370,'22','郎署北巷至望楼 · 同高过道','1∶100   /   07 接 08')
    v=View(p,189,131,100)
    v.rect((-14,18,11,22),SAND,LINE,.54,'court')
    layers(v,'WATCH','WATCH',lambda q:q.xyz[2]<5.6)
    layers(v,'LANG','WATCH',lambda q:'_LINK-' in q.id)
    v.path([(-1,20),(-5.5,20),(-5.5,4.35),(-6.75,4.35)],RUST,.63,'sweep')
    v.arrow((-6.75,4.35),(-6.75,-3.95),RUST,.65,3.8)
    v.arrow((-4.25,-3.95),(-4.25,3.9),VIOLET,.63,3.7)
    v.line((-6.75,-3.95),(-4.25,-3.95),RUST,.6,'sweep')
    v.note(1,-3,'望楼首层',5.3,JADE)
    v.note(5,20,'郎署北巷',5.35,JADE)
    v.note(-3.1,12.5,'+2.000',5.05,JADE)
    p.dimx(v.X(-9),v.X(9),44,'18000',59,5)
    p.dimy(v.X(5),v.Y(7),v.Y(18),'11000',v.X(-.8),5)
    p.dimx(v.X(-7),v.X(-1),285,'6000',308,4.8)
    p.dimx(v.X(-6.7),v.X(-1.3),264,'5400',fs=4.75)
    p.dimy(v.X(-11),v.Y(-7),v.Y(7),'14000',v.X(-9),4.9,left=True)
    p.note(338,53,[('同高交接   /   不跨下方零坪',JADE),'北巷 Y −473 接首层南沿 Y −484，均为 +2.000。','两栏各 300，直段净宽 5400，东侧接十五庐北巷。','西跑入口错开南檐柱，北折台 +5.000，东跑抵 +8.000。'],size=5.65,dy=20)
    sec=View(p,550,255,100,True)
    sec.rect((-7,0,7,2),STONE_FILL,INK,.52,'section')
    sec.rect((7,0,18,2),SAND,INK,.52,'section')
    sec.rect((18,0,22,2),STONE_FILL,INK,.52,'section')
    sec.rect((7,2,18,3.1),None,FIR,.46,'rail')
    for i in range(1,6):
        sec.line((7+1.8*i,2),(7+1.8*i,3.1),FIR,.4,'rail')
    stairs_profile(sec,-2.9,5,20,.15,.34)
    sec.rect((-5.86,4.6,-2.9,5),STONE_FILL,INK,.48,'section')
    sec.rect((3.9,7.6,6,8),STONE_FILL,INK,.48,'section')
    sec.note(-4,6.1,'北折台 +5',5.2,GOLD)
    sec.note(4,9.3,'上层南接板 +8',5.2,VIOLET)
    p.dimx(sec.X(7),sec.X(18),276,'11000',258)
    p.bar(359,322,100,5,2)
    p.note(508,315,[('西跑纵剖   /   左北右南',JADE),'两跑各 20 级，踏 340、升 150。楼梯井保留。'],size=5.2,dy=17)

    p=page.panel(1815,3720,1291,370,'23','官署穿庑至朝庭 · 两处横接','1∶100   /   北上   /   Y −279.000   ·   Z ±0.000')
    for b,wing,sg,dy in [('WOFF','WWU',1,116),('EOFF','EWU',-1,284)]:
        v=View(p,60 if sg==1 else 719,dy,100)
        for x,a,colour in [(-2,31.5,SAND),(38.5,51.5,PALE),(59,65,SAND)]:
            v.rect((sg*x,-5.45,sg*a,5.45),colour,LINE,.55,'floor')
        layers(v,b,b,lambda q:'_LINK-' in q.id)
        for x,gap,w in [(12,3.6,.32),(24,4,.48),(38.7,4.4,.4)]:
            for side in (-1,1):
                v.rect((sg*x-w/2,side*5.45,sg*x+w/2,side*gap/2),FIR,INK,.54,'wall')
            v.note(sg*x,0,str(quant(gap)),4.96,RUST,1,12)
        layers(v,b+' '+wing,b,lambda q:q.kind in ('column','plinth','desk','shelf') and
               -.5<=sg*(q.at(b)[0]+q.at(b)[2])/2<=60 and q.at(b)[1]>=-5.45 and q.at(b)[3]<=5.45)
        v.rect((sg*1,-.45,sg*64,.45),'#c8ddd5',JADE,.38,'sweep')
        v.arrow((sg*1,0),(sg*64,0),JADE,.6,3.7,True)
        for x,a,label in [(31.5,38.5,'7000'),(38.5,51.5,'13000'),(51.5,59,'7500')]:
            p.dimx(v.X(sg*x),v.X(sg*a),dy-67,label,dy-56,4.8)
        v.note(sg*5,-3.2,B[b]['name'],5.35,JADE)
        v.note(sg*45,3.15,'西庑' if sg==1 else '东庑',5.3,JADE)
        v.note(sg*62,-3.2,'朝庭',5.2,GOLD)
    p.note(767,56,[('外廊先过 7000，再穿庑进庭',JADE),
           '西官署向东，东官署向西。两线相向，进入朝庭后各归本班。',
           '红字标厢门、山墙门、庑外墙廊门的净宽。移扇开足后通行。',
           '两段过街石宽 4400。庑内沿至朝庭边各 7500，齐地接入。'],size=5.75,dy=21)
    p.table(767,151,[101,113,115,131],['出发地','署外沿 X','庑外沿 X','朝庭沿 X'],
            [['西官署','533.5','540.5','561'],['东官署','666.5','659.5','639']],22,5.55)
    p.note(767,249,[('开庑通行   /   单人直行与回返共用包络',JADE),
             '青带宽 900，按两边柱础、门垛和近身柜复核。封庑时关门止行。',
             '本图只展开横接范围。两署完整平面见 13、14，庑南端见 003。'],size=5.6,dy=20)
    p.bar(779,333,100,5,2)


def sheet_rear():
    page = Page(4, 3120, 4126, '04   后殿与礼制   /   明堂、灵台、七营、十五庐及内外官署')
    ritual_sheet(page)
    rear_sheet(page)
    camps_sheet(page)
    office_sheet(page)
    rear_links(page)
    return page


def lei_long_section(page):
    p = page.panel(14, 2233, 509, 351, '09', '应元正殿南侧立面', '1∶80   /   西 → 东')
    v = View(p, 254.5, 260, 80, True)
    timber_view(v, 15.5, [-13.55,-8,-4,4,8,13.55], 5.6, 15.8, base=1.2, front=False, hall='LEI',
                gate=4, high=4.4, foot=.21, plumb=False, floor_z=1.2, face=('LEI',0,11,1.2), base_radius=14)
    for i in range(8):
        v.line((-2.2,-.15*i), (2.2,-.15*i), INK, .49, 'stairs')
    p.bar(30, 323, 80)
    p.text(298, 321, '南门 4000 × 4400   /   台宽 28000   /   檐口 31000', 5.5, JADE, weight=600)
    p = page.panel(533, 2233, 929, 351, '10', 'C—C  西府门至东后院通剖', '1∶100   /   Y −516.000 m   /   迎令轴心')
    v = View(p, 464, 236, 100, True)
    v.rect((-40,-.35,40,0), STONE_FILL, INK, .76, 'section')
    v.rect((39.4,0,40,5.2), FIR, INK, .65, 'section')
    # 正切门洞保留空白，虚线表示开启前的闭门位置。
    v.rect((-40,0,-39.84,6.5), None, RUST, .48, 'door', '3 1')
    v.rect((-40,6.5,-33,6.88), RED_WOOD, INK, .5, 'section')
    a = View(p, v.X(-36.5), v.y, 100, True)
    eaves(a, 3.5, 7.16, 9.65, .28, True, False)
    eaves(a, 2.96, 9.65, 12.6, .12, True)
    v.line((-36.5,6.6), (-36.5,9.8), RED_WOOD, 1.62, 'section')
    for x in (-39, -34):
        bracket(v, x, 6.54, .66)
    v.rect((-32,-.08,-17,0), SAND, GOLD, .52, 'section')
    h = View(p, v.x, v.Y(1.2), 100, True)
    timber_view(h, 15.5, [-13.55,-10,-6.5,6.5,10,13.55], 5.6, 15.8, base=1.2, cut=True, front=False, hall='LEI',
                dim=False, base_radius=14)
    for s in (-1,1):
        stairs_profile(h, s*14, 0, 8, .15, .35, s)
    h.rect((1.8,0,7.8,.6), SAND, INK, .6, 'section')
    stairs_profile(h, 1.8, .6, 4, .15, .35, -1)
    for name in ('闻仲法座','闻仲雷令案'):
        q = find('LEI',name)
        elevation_item(h, q, q.xyz[0], .6, False, False)
    a = View(p, v.X(24), v.y, 100, True)
    timber_view(a, 4, [-3.2,3.2], 5.6, 8.9, cut=True, front=False, double=False, dim=False)
    v.rect((21.5,-.06,26.5,0), SAND, GOLD, .6, 'section')
    for x, z, name in [(-36.5,14.3,'西府门 +12.600'),(-25,5,'演雷坪'),(0,18.45,'正殿 +17.000'),
                       (24,10.5,'发兵廊 +8.900'),(34,3,'后院'),(39,7,'东垣')]:
        v.note(x,z,name,5.65,RUST)
    chain = [-40, -16.8, -14, 14, 16.8, 21.5, 26.5, 40]
    for l,r in pairs(chain):
        p.dimx(v.X(l),v.X(r),257,quant(r-l),242,4.6)
    p.dimx(v.X(-40),v.X(40),277,80000,261,5.2)
    p.bar(54, 321, 100)
    p.note(185,310,[('全段 80 m   /   朱虚线为西门闭位。北出与前院验令互不占用，后院在 X861 转入急令廊。',JADE),
                    '西阶八级升台 1200，法坛四级另升 600。东阶回到后院零坪。剖面投影远侧柱，门洞不落柱。'],size=5.45,dy=16)
    p = page.panel(1472, 2233, 824, 351, '11', '北厢南立面与发兵廊出勤口', '左 1∶80   /   右 1∶50')
    v = View(p, 271, 219, 80, True)
    project_face(v, 'LEI', 0, -20, centre=-4)
    v.rect((-18,5.6,18,6.02), RED_WOOD, INK, .47, 'section')
    for x in (-17,-12,-8,-2,5,10,16):
        bracket(v,x,5.6,.8)
    eaves(v,19,6.41,10.5)
    v.line((-20,0),(20,0),INK,.72,'section')
    p.dimx(v.X(-19),v.X(19),236,38000,223)
    p.dimy(515,v.Y(5.6),v.Y(0),5600)
    v.note(0,12.25,'纠录典者司房  /  脊顶 +10.500',5.8,RUST)
    u = View(p, 674, 244, 50, True)
    eaves(u, 4, 6.4, 8.9, .09)
    for s in (-1,1):
        u.rect((s*2.5,0,s*5.25,5.2),STONE_FILL,INK,.53,'wall')
        u.rect((s*2.98,.18,s*3.42,5.6),RED_WOOD,INK,.48,'post')
        u.rect((s*2.84,0,s*3.56,.18),SAND,INK,.43,'post')
        bracket(u,s*3.2,5.6,.64)
    u.rect((-2.5,5,2.5,5.2),FIR,INK,.56,'door')
    u.rect((-3.5,5.6,3.5,5.94),RED_WOOD,INK,.57,'section')
    p.dimx(u.X(-2.5), u.X(2.5), 261,5000,246)
    p.dimy(797,u.Y(5),u.Y(0),5000,left=False)
    u.note(0,10,'北门开位',5.5,RUST)
    u.note(0,1.7,'X861',5.6,JADE)
    p.bar(47,315,80)
    p.note(165,296,[('南厢廉访典者司房沿中轴镜置。',JADE),'主门宽 4000，副门宽 3000，槛墙高 1100。','案卷柜均靠后墙摆放，深 550。'],size=5.45,dy=16)
    p.note(556,301,[('后廊柱中 6400，础间 5680。',JADE),'出勤口收至 5000，控制步队 3000。'],size=5.5,dy=18)


# ----- 01  区内地形收边。山梁只增步道，不改总控路网，也不另设交接点。 -----
RIDGE = {
    'DIP1': [(562,-784.5,8),(530,-784.5,8),(530,-795.5,8),(530,-802.5,11),(530,-804.5,11)],
    'DIP2': [(565,-736,8),(565,-681,8),(542,-681,8),(542,-685.38,8),(542,-690.5,10),(542,-692.5,10)],
    'DIP3': [(640,-736,8),(640,-681,8),(663,-681,8),(663,-685.38,8),(663,-690.5,10),(663,-692.5,10)],
    'DIP4': [(638,-784.5,8),(672,-784.5,8),(672,-786.5,8),(672,-793.5,11),(672,-795.5,11),(672,-797.5,11)],
    'DIP5': [(672,-795.5,11),(690,-795.5,11),(695.12,-795.5,13),(738,-795.5,13),(738,-804.5,13)],
    'DIP6': [(738,-795.5,13),(765,-795.5,13),(765,-754,13),(770,-754,13),(775.12,-754,15),(801,-754,15),(801,-760.5,15)],
    'DIP7': [(801,-754,15),(820,-754,15),(827,-754,18),(866,-754,18),(866,-765.5,18)],
}
OUTER = 'NG WYIN EYIN WHUA EHUA WYANG EYANG'
DIPPERS = ' '.join(RIDGE)
RIDGE_WIDTH = 4


def terrain_parts():
    flat = [(i,k) for path in RIDGE.values() for i,k in pairs(path) if i[2] == k[2]]
    cross = {p for a,c in flat if a[1] == c[1] for p in (a,c)}
    corners = {p for a,c in flat if a[0] == c[0] for p in (a,c)} & cross
    capped = set()
    for key, path in RIDGE.items():
        ox,oy,oz = origin(key)
        for j, ((x,y,z),(u,v,t)) in enumerate(pairs(path),1):
            w,d = abs(u-x),abs(v-y)
            require(bool(w) != bool(d), 'RIDGE_AXIS', (key,j))
            a,c = (x+u)/2-ox,(y+v)/2-oy
            if t != z:
                n = 20 if t-z == 3 else 16
                stairs(key, B[key]['name']+'接山梁石阶',a,c,z-oz,RIDGE_WIDTH,n,(t-z)/n,(w+d)/n,
                       'E' if w else 'N','PATH')
            else:
                # 折点由沿 X 的铺条包角，沿 Y 的直条退到其外口。上下台前留整段平头。
                if w:
                    left,right = sorted(((x,y,z),(u,v,t)))
                    # 平头方石只归第一个接到该拐角的横向条段；后到的条段从外边接入。
                    lo = left[0]-(0 if left not in corners else -2 if left in capped else 2)
                    hi = right[0]+(0 if right not in corners else -2 if right in capped else 2)
                    capped.update((left,right))
                    a,w = (lo+hi)/2-ox,hi-lo
                else:
                    dy = math.copysign(1,v-y)
                    lo = y+dy*(2 if (x,y,z) in cross else 0)
                    hi = v-dy*(2 if (u,v,t) in cross else 0)
                    if abs(lo-hi) < .001:
                        continue
                    c,d = (lo+hi)/2-oy,abs(hi-lo)
                add(key,'pave',B[key]['name']+f'梁道铺石 {j}',a,c,z-.18-oz,w or RIDGE_WIDTH,d or RIDGE_WIDTH,.18,
                    unit='PATH',note='石作齐坪，临台一侧顺接台面，水平段 Z '+num(z)+' m')
    add('NG','pave','北门入垣直道',0,59.5,-.18,6,109,.18,unit='INSIDE',
        note='由门内皮 Y −615 至后殿北阶脚 Y −506，与常陈南巡线平交')
    for s, n in SIDE:
        a,b = ('WYIN','WHUA') if s < 0 else ('EYIN','EHUA')
        wall('NG',n+'北垣',min(14*s,122*s),max(14*s,122*s),0,0,7,2.5,unit='CURTAIN')
        # 两个斜角均按 3∶4 放样。水平投影厚 2500，法向实厚 2000，清册记有向轮廓的外包盒。
        for parent, x, y, dx, dy, tag in [('NG', s*122,0,s*30,40,'北'),(b,0,152.5,-s*24,32,'南')]:
            points = [(x-1.25,y),(x+1.25,y),(x+dx+1.25,y+dy),(x+dx-1.25,y+dy)]
            add(parent,'oblique',n+tag+'转角斜垣',x+dx/2,y+dy/2,0,abs(dx)+2.5,dy,7,unit='CURTAIN',
                mat='朱垩夯土',rule='VisionBlocker',group='01_CURTAIN_WALL',param=points,
                note=f'以父点为准，垣轴由 ({x}, {y}) 至 ({x+dx}, {y+dy}) m，两侧各偏 X 1250 mm，斜砌实厚 2000，禁用整盒')
        for parent,y0,y1,tag in [(a,-580,-523,'北端'),(a,-509,-332,'中段'),(b,-318,-239,'太阳门北'),(b,-223,-172.5,'南端')]:
            off = origin(parent)[1]
            wall(parent,n+'垣'+tag,y0-off,y1-off,0,0,7,2.5,True,'CURTAIN')


def check_terrain():
    steps = []
    links = [p for k in RIDGE for p in PARTS[k] if '_PATH-' in p.id]
    for i,(b,road) in enumerate(RIDGE.items(),1):
        x,y,z = origin(b)
        require(road[-1] == (x,y+size(b)[1]/2,z), 'RIDGE_DOOR', b)
        if i <= 4:
            require(ctl.within(road[0][:2],W.rect('B_DRILL')) and road[0][2] == origin('DRILL')[2], 'RIDGE_START', b)
        else:
            require(road[0] in RIDGE['DIP'+str(i-1)], 'RIDGE_SPLIT', b)
        for start,end in pairs(road):
            rise = end[2]-start[2]
            if rise:
                step = find(b,B[b]['name']+'接山梁石阶')
                n, up = step.param
                require(step.height == rise and quant(origin(b)[2]+step.xyz[2]) == quant(start[2]) and
                        quant(ctl.delta(start,end)) == step.row['size_mm'][1] and
                        quant(rise/n) in (125,150) and quant(ctl.delta(start,end)/n) in (320,350)
                        and up == ('N' if start[1] > end[1] else 'E'), 'RIDGE_STEP', b)
                steps.append((b,n,rise,ctl.delta(start,end)))
                continue
            # 直线两侧各偏 1.8 m，求所有同高铺石在轴上的一维并集，必须无缝覆盖。
            axis = 0 if start[0] != end[0] else 1
            lo,hi = sorted([start[axis],end[axis]])
            spans = [p.at() for p in links if p.kind == 'pave'
                     and quant(origin(p.b)[2]+p.xyz[2]+p.height) == quant(start[2])]
            for a,c in sorted((r[axis], r[axis+2]) for r in spans if r[1-axis]+1.8 <= start[1-axis] <= r[3-axis]-1.8):
                if a <= lo+.00001:
                    lo = max(lo,c)
            require(lo >= hi-.00001, 'RIDGE_JOINT', (b,start,end,lo,hi))
        for p in links:
            x0,y0,x1,y1 = p.at()
            l,t,r,d = W.rect('B_'+b)
            require(min(x1,r)-max(x0,l) < .00001 or min(y1,d)-max(y0,t) < .00001, 'RIDGE_FLOOR', (p.id,b))
        for p in PARTS['DRILL']:
            if p.kind != 'zone':
                require(min(ctl.edge_box(a,c,p.at()) for a,c in pairs(road)) >= 2, 'RIDGE_DRILL', (b,p.id))
    for a,b in itertools.combinations(links,2):
        x,y,u,v = a.at()
        i,j,k,l = b.at()
        require(min(u,k)-max(x,i) < .00001 or min(v,l)-max(y,j) < .00001, 'RIDGE_OVERLAP', (a.id,b.id))
    STATUS['ridge'] = steps
    for s,n in SIDE:
        # 从斜垣南端至下一斜垣北端，除两座合法门洞外，按中心线核完整墙体。
        slots = []
        for k in (('WYIN','WHUA','WYANG') if s < 0 else ('EYIN','EHUA','EYANG')):
            slots.extend((p.at()[1],p.at()[3]) for p in PARTS[k] if p.kind == 'wall')
        end,gaps = -580,[]
        for y,c in sorted(slots):
            if y > end:
                gaps.append((end,y))
            end = c
        require(end == -172.5 and gaps == [(-519,-513),(-328,-322)],'CURTAIN',(n,gaps,end))


ALL_IDS = list(SHEET)
ORDERED_PORTS = sorted(PORTS,key=lambda x:(x[0]=='H',x[1:]))
TILE_FILL = ('#f1ebd9','#f4efe3','#eff3e9')
ROAD_COLOUR = {'TIERS':'#d3ac64','KING':'#d3ac64','COURT':'#d3ac64','POST':'#d3ac64','HORSE':'#d3ac64',
               'CAMP':'#8bb99e','BARK':'#8bb99e','THUNDER':'#dc9a7a','KITCHEN':'#e1b29c'}


def road_spans():
    for key in W.roads:
        for a,c in pairs(W.path(key)):
            if LEVEL in W.cover(a,c,key):
                yield key,a,c


def ends(a,c,width):
    dx,dy = c[0]-a[0],c[1]-a[1]
    f = width/(2*hypot(dx,dy))
    return [(a[0]+s*dy*f,a[1]-s*dx*f) for s in (1,-1)]


def ribbon(v,a,c,width,shade,edge=LINE,axis=True):
    sides = ends(a,c,width)+ends(c,a,width)
    v.poly(sides,shade,None)
    for i,j in ((0,3),(1,2)):
        v.line(sides[i],sides[j],edge,.31,'road')
    if axis:
        v.line(a[:2],c[:2],MUTED,.27,'road','3 2')


def waterways(v):
    # 分流与回汇处的 9 / 10 m 支槽保持本槽宽，不把 JOIN 干流宽倒灌给灵台岩岸。
    water = list(water_segments())
    for key,i,j in water:
        a,c = PT(i),PT(j)
        def cross(t):
            if t in PORTS:
                return [tuple(k/1000 for k in q[:2]) for q in section(t)[:2]]
            if key == 'W2' and t == 'JOIN':
                return [(a[0]-5,c[1]),(a[0]+5,c[1])]
            left = next((m for g,m,n in water if key == g and n == t),i)
            right = next((n for g,m,n in water if key == g and m == t),j)
            tangents = [(PT(right)[h]-PT(t)[h],PT(t)[h]-PT(left)[h]) for h in (0,1)]
            d = [sum(coef[h]/max(1,hypot(tangents[0][h],tangents[1][h])) for h in (0,1)) for coef in tangents]
            u = (PT(t)[0]+d[0],PT(t)[1]+d[1])
            return ends(PT(t),u,W.nodes[t]['width_m'])
        def sortside(t):
            return sorted(cross(t),key=lambda q:(q[0]-a[0])*(c[1]-a[1])-(q[1]-a[1])*(c[0]-a[0]))
        m,n = sortside(i),sortside(j)
        v.p.data.append(f'<g data-water="{key}" data-reach="{i}-{j}"><title>{key} · {i} → {j}  {W.z(i)} → {W.z(j)} m</title>')
        v.poly(m+n[::-1], WATER if key == 'W1' else '#96cbdc',None)
        for u,r in zip(m,n):
            v.line(u,r,BLUE,.58,'water')
        at = lambda f: (a[0]+(c[0]-a[0])*f,a[1]+(c[1]-a[1])*f)
        v.line(a[:2],c[:2],BLUE,.35,'water','6 3')
        v.arrow(at(.34),at(.64),BLUE,.88,4.6)
        v.p.data.append('</g>')


def region_index(p):
    p.text(58,71,'构筑物定位索引',10.5,INK,'start',700)
    p.text(58,93,'编号对应实测外廓。坐标为世界 X / Y / Z（m），标高按各父点，过桥另查纵剖。',5.95,JADE,'start',600)
    p.bar(624,78,1000,4,25)
    for start,x in [(0,58),(25,412)]:
        rows = []
        for i,b in enumerate(ALL_IDS[start:start+25],start+1):
            rows.append([f'{i:02}',B[b]['name'],'B_'+b,joinxyz(origin(b)),f'{SHEET[b]:03}'])
        p.table(x,113,[28,92,72,109,39],['号','地标','父点','中心 m','详图'],rows,14.6,5.2,left=(1,2))
    p.note(58,519,[('三块拼接   /   原点 (600, −200, 0)   /   高程 −20 至 +100 m',RUST),
                   '西片   X −500 至 −60，Y −340 至 +24。中片   X −60 至 +240，Y −340 至 +84。',
                   '东片   X +240 至 +920，Y −900 至 +84。粗线圈定并集，内虚线为拼边。'],size=5.65,dy=14.8)
    for x,col,label in [(58,'#d3ac64','车马主道'),(168,'#8bb99e','校场独支'),(273,'#bacfcb','街巷与巡路'),
                        (400,WATER,'天河与引水'),(525,'#ebc8ae','殿署与门楼'),(653,'#cddece','营院台地')]:
        p.rect(x,568,22,7,col,LINE,.36,'key')
        p.text(x+28,571.5,label,5.15,INK,'start',600)
    p.text(58,594,'朱色 I 为道路接面，蓝色 H 为水口。方块标中心，短横依实向作宽。仅画本区承担的沿河段。',5.55,INK,'start',500)


def map_features(v):
    p = v.p
    for index,(a,b,c,d) in enumerate(TILES):
        v.rect((a,b,c,d),TILE_FILL[index],None)
        for x in range(ceil((a+.1)/100)*100,c,100):
            for y in range(ceil((b+.1)/100)*100,d,100):
                v.line((x-2.8,y),(x+2.8,y),GRID,.38,'grid')
                v.line((x,y-2.8),(x,y+2.8),GRID,.38,'grid')
    for a,b,c,d in TILES[:-1]:
        v.line((c,b),(c,d),BORDER,.69,'boundary','8 3')
    (x0,y0,x1,y1),(_,_,x2,y2),(_,y3,x3,_) = TILES
    v.path([(x0,y0),(x2,y0),(x2,y3),(x3,y3),(x3,y2),(x1,y2),(x1,y1),(x0,y1),(x0,y0)],INK,1.1,'boundary')
    for x in range(-500,921,100):
        y = -900 if x>=240 else -340
        v.line((x,y-1),(x,y-6),MUTED,.52,'grid')
        p.text(v.X(x),v.Y(y)-13,str(x),5.25,MUTED)
        y = 84 if x>=-60 else 24
        v.line((x,y+1),(x,y+6),MUTED,.52,'grid')
        p.text(v.X(x),v.Y(y)+13,str(x),5.25,MUTED)
    for y in range(-900,85,100):
        v.line((920,y),(927,y),MUTED,.52,'grid')
        p.text(v.X(941),v.Y(y),str(y),5.25,MUTED)
    for x,y,label in [(-500,-340,'西片'),(-60,-340,'中片'),(240,-900,'东片')]:
        v.note(x+13,y+10,label,5.25,JADE,3)
    waterways(v)
    for i,b in enumerate(ALL_IDS,1):
        x,y,z = origin(b)
        name = B[b]['name']
        p.data.append(f'<g data-building="B_{b}"><title>{i:02} · B_{b} · {name} · {joinxyz(origin(b))} m</title>')
        if b in ('TOP','MID','LOW'):
            layers(v,b,None)
        elif b in ('TJ','CT','INBR','OUTBR'):
            v.rect(W.rect('B_'+b), LIGHT,LINE,.42,'bridge')
        elif b not in OUTER.split():
            if b in ('LING','MING','TONG','LEI','REAR'):
                fill = '#edc1a8'
            elif b in 'WAIT GUEST COUNCIL WOFF EOFF LANG ARCH WATCH DUAN ELAW WLAW EYE WYE OBS WWU EWU'.split():
                fill = '#f1dfc0'
            else:
                fill = '#cddece'
            v.rect(W.rect('B_'+b),fill,INK,.68)
            if b in ('LING','REAR','MING','TONG','WOFF','EOFF','GUEST','WAIT','COUNCIL'):
                u,r,l,h = W.rect('B_'+b)
                v.rect((u+3,r+3,l-3,h-3),None,LINE,.47,'wall')
            if b in ('LEI','LANG','CAMPW','CAMPE','WATCH','OBS'):
                for q in PARTS[b]:
                    if q.kind == 'roof':
                        v.rect(q.at(),'#ffedcf',GOLD,.47,'roof')
        p.data.append('</g>')
    # 区内附属道路与墙，取物件实位。同名门址在总图上也必须连续封住。
    layers(v,OUTER,None,lambda q: q.kind!='marker')
    layers(v,DIPPERS,None,lambda q: '_PATH-' in q.id)
    layers(v,'DUAN WYE EYE WLAW ELAW',None,lambda q:q.kind in ('wall','leaf','door','sliding'))
    layers(v,'DAIS REAR TONG ARCH OBS MING LANG',None,
           lambda q:q.kind=='step' or q.name in ('后殿通凌霄殿夹道','月台北接殿阶过板') or
           (q.b=='TONG' and q.kind=='wall' and abs(q.xyz[0])>=28))
    layers(v,'LANG WOFF EOFF MING',None,lambda q:'_LINK-' in q.id)
    for k,a,c in road_spans():
        p.data.append(f'<g data-route="{k}"><title>{k} · {W.roads[k]["name"]} · {W.roads[k]["width_m"]} m</title>')
        shade=ROAD_COLOUR.get(k,'#bacfcb')
        if k in ('TIERS','HORSE') and a not in (W.path(k)[0],PT('I41')):
            v.oval(a[0],a[1],W.roads[k]['width_m']/2,None,shade,None)
        ribbon(v,a,c,W.roads[k]['width_m'],shade)
        p.data.append('</g>')
    layers(v,'TJ CT INBR OUTBR',None)
    layers(v,'HUBEN DRILL',None,lambda q:q.kind!='zone')
    x,y,_ = origin('LEI')
    v.path([(x+a,y+c) for a,c in DISPATCH[:5]],RUST,1.03,'road','5 2')
    for k in ORDERED_PORTS:
        x,y,_ = PT(k)
        col = BLUE if k.startswith('H') else RUST
        q,r = [tuple(v/1000 for v in pt[:2]) for pt in section(k)[:2]]
        p.data.append(f'<g data-interface="{k}" data-section-mm="{esc(str(section(k)))}"><title>{k} · {PORTS[k]["name"]}</title>')
        v.line(q,r,col,1.53,'seam')
        v.rect(box(x,y,3.1,3.1),col,INK,.24,'seam')
        p.data.append('</g>')
        v.note(x,y,k,5.55,col,0,8.5)
    for i,b in enumerate(ALL_IDS,1):
        x,y,z = origin(b)
        name = B[b]['name']
        short = min(size(b)[:2])<18
        label = f'{i:02}  '+name if not short or b in ('TJ','CT','WYANG','EYANG') else f'{i:02}'
        if b in ('TOP','MID','LOW','DRILL') or b in RIDGE:
            label += '  +'+num(z)
        v.note(x,y,label,5.35 if len(label)>2 else 5.05,RUST if b.endswith('YANG') else INK,1,9 if short else 0)
    for x,y,label,c in [
            (-434,-99,'W1  西渡来水',BLUE),(-294,0,'北埠航口',BLUE),(412,0,'W1  天津下游',BLUE),
            (280,0,'JOIN  两桥间汇河',BLUE),(745,0,'W1  下行束木',BLUE),(-444,-265,'W2  紫微西引',BLUE),
            (280,-401,'W2  内湖东出',BLUE),(280,-120,'灵台西岩',BLUE),(-470,-318,'文昌岔',JADE),
            (-102,-300,'三台道 8 m',GOLD),(0,-178,'御道 9 m',GOLD),(225,-322,'天厨膳道',JADE),
            (369,-392,'折东北赴虎贲',GOLD),(736,-648,'轮牧东路 8 m',GOLD),(600,-682,'独支 6 m',JADE),
            (780,-418,'东巡道',JADE),(548,-325,'中华门横街',JADE),(578,-516,'常陈南巡线',JADE),
            (420,-118,'横路',JADE),(402,-84,'明堂南路',JADE),(813,-558,'急令北出',RUST),
            (600,-101,'朝天桥北引',GOLD),(848,-837,'斗柄折东',JADE),(600,-858,'北斗山梁',JADE)]:
        v.note(x,y,label,5.6,c,2,8)
    p.text(53,1085,'X  东向     /     世界网格十字间隔 100 m     /     Y  南向',5.45,JADE,'start',600)
    p.text(1480,1085,'水流按蓝箭头，支路按接面编号。通明殿与雷府均取建筑边界，无星点。',5.45,RUST,'end',600)


def ports_panel(page):
    p = page.panel(1564,77,922,616,'02','二十三处接面放样表','X / Y / Z 及宽高 m   /   坡率 %   /   四角坐标见手册')
    rows = []
    for k in ORDERED_PORTS:
        a = PORTS[k]
        near = W.out['adjacent'][k]
        tags = ' · '.join(dict.fromkeys(t for t,j in near))
        ang = ' / '.join(f'{g:+.3f}' if g else '0' for t,g in near)
        rows.append([k,a['name'],joinxyz(PT(k)),num(a['width_m']),num(a['clear_m']),tags,ang,num(a['grade_max_pct'])])
    p.table(13,34,[52,134,168,62,68,162,187,63],['交接','接口名','世界基点 m','宽','净高','关联线','顺序纵坡 %','上限'],rows,20.5,5.8,left=(1,5))
    p.note(20,550,[('路口按道路存储顺序列带符号纵坡。水口 Z 为常水，接面自床底至过水控制顶。',JADE),
                  'I04 只接膳道步行。I48 在端门外，直通旧稿局部 (0, 66)。I42 以东西巡道为主面，北支另收 6 m。',
                  'I11 至 I13 中间的沿河街归天市。H05 至 H07 过紫微内湖，详见总图与邻区施工图。'],size=5.65,dy=21)


def north_panels(page):
    p = page.panel(1564,703,520,480,'03','I42  北门外分流','1∶200   /   候行中心标')
    v = View(p,260,211,200)
    for a,c,w,col in [((-44,0),(0,0),8,'#edd2a0'),((0,0),(44,0),8,'#edd2a0'),
                      ((0,-32),(0,0),6,'#c6e2d3'),((0,0),(0,28),8,'#c6e2d3')]:
        ribbon(v,a,c,w,col)
    for t in PARTS['NG']:
        if '_CURTAIN-' not in t.id and '_INSIDE-' not in t.id:
            draw_part(v,t,rect=translate(t.at(),-600,648))
    v.rect((-44,-.625,44,.625),'#cba369',GOLD,.47,'sweep','3 1',.72)
    v.rect((-2.1,-32,2.1,28),'#7cb8ab',JADE,.47,'sweep','3 1',.6)
    for s,n in SIDE:
        vx = 12*s
        v.rect(box(vx,0,3.2,1.25),SAND,RUST,.78,'sweep')
        v.arrow((vx+s,0),(vx-s,0),RUST,.63,2.7)
        vehicle_box(v,(0,vx,-s*pi/2),FORMATION,FIR,PALE)
    v.note(-32,-7,'西赴虎贲、三台道',5.6,GOLD)
    v.note(30,-7,'东接房宿 I17',5.6,GOLD)
    v.note(6,-29,'北行经 I43，独支至校场',5.55,JADE)
    v.note(0,28,'太微北门',5.5,INK)
    v.note(0,0,'I42',5.3,RUST,0,8)
    v.note(14.6,5.9,'马 3200 × 1250',5.05,RUST)
    v.note(-5,12,'六列 6000 × 4200',5.05,FIR)
    p.dimx(v.X(-12),v.X(0),111,12000,170)
    p.dimx(v.X(0),v.X(12),111,12000,170)
    p.dimy(354,v.Y(0),v.Y(12),12000,356)
    p.dimx(v.X(-3),v.X(3),43,6000)
    p.dimy(31,v.Y(-4),v.Y(4),8000,fs=4.4,left=True)
    p.note(20,403,[('东西与南北交替通过。四处横石均距路心 12000，取队心定位。',JADE),
                  '南队停、东马过，最近 8375。东马候、军列过，最近 8300。支路单边余 900。',
                  '两带交叠处不得同时占用。紧急发兵纳入军列时段，轮牧在东石前等候。'],size=5.4,dy=18)
    p.bar(443,449,200,4,2)

    p = page.panel(2094,703,392,480,'04','垣门与太阳门封墙','1∶100')
    v = View(p,196,116)
    for t in PARTS['NG']:
        if t.kind!='marker' and '_CURTAIN-' not in t.id and '_INSIDE-' not in t.id:
            draw_part(v,t,'NG')
    p.dimx(56,336,47,28000,64)
    p.dimx(156,236,180,'8000',169)
    p.dimy(348,66,166,'10000',336)
    v.note(0,0,'北门',5,RUST)
    p.text(195,198,'北门两扇各退 4000，门洞 8000 × 7000。',5.5,JADE,weight=600)
    for k,(b,title) in enumerate([('WYANG','西太阳门'),('EYANG','东太阳门')]):
        v = View(p,94+k*184,318)
        for s in (-1,1):
            v.rect((-1.25,s*8,1.25,s*10),FIR,INK,.52,'wall')
        layers(v,b,b)
        for j in range(12):
            v.line((-2.4, -7.93+j*1.27),(2.4,-6.45+j*1.27),'#97b5ab',.34,'hatch')
        p.dimx(v.X(-2.5),v.X(2.5),229,5000)
        p.dimy(v.X(4),v.Y(-8),v.Y(8),16000,v.X(2.6))
        p.text(v.x,432,title+'   /   通高 7000',5.15,RUST,weight=700)
    p.text(196,457,'接缝南北咬合，保留门名，实墙无孔、无扇、无通行链接。',5.45,INK)
    p.bar(33,191,100,3)


def ridge_panels(page):
    p = page.panel(14,1193,1118,540,'05','北斗七台与校场山梁 · 南门接入','1∶400   /   北上   /   朱箭头为登阶方向')
    v = View(p,44-2.5*490,54+2.5*846,400)
    v.rect((497,-843,893,-670),'#f1f0df',None)
    layers(v,'DRILL '+DIPPERS,None,lambda t:t.kind!='roof')
    layers(v,DIPPERS,None,lambda t:t.kind=='roof')
    ribbon(v,(600,-669),(600,-720),6,'#aecbbd')
    ribbon(v,(600,-720),(600,-764),6,'#aecbbd')
    v.arrow((600,-716),(600,-734),JADE,.69,3.8)
    for j,(b,n,r,d) in enumerate(STATUS['ridge']):
        x,y,z = origin(b)
        v.note(x,y-12.4,B[b]['name']+'  +'+num(z),5.35,INK,0)
        v.note(x,y+4,DIP_NAMES[j],4.9,RUST)
        q = find(b,B[b]['name']+'接山梁石阶').at()
        v.note((q[0]+q[2])/2,(q[1]+q[3])/2,str(n)+'级',4.7,GOLD,1,8)
    v.note(600,-778,'北斗校场 +8.000',6.4,JADE)
    v.note(600,-793,'点将台',5.4,GOLD)
    v.note(600,-720,'I43  +5.000',5.1,RUST)
    v.note(600,-689,'I42 来路 · 6 m',5.35,JADE)
    v.note(791,-727,'斗柄东折 · 梁道宽 4000',5.9,GOLD)
    p.dimx(v.X(554),v.X(646),v.Y(-807),92000,v.Y(-802))
    p.bar(796,443,400,4,10)
    p.note(30,502,[('步道自校场四角分入，天权南坪分出东梁。不通牧马。上升 2 m 用 16 × 125 / 320，上升 3 m 用 20 × 150 / 350。',JADE),
                 '图示校场外边 92000 × 70000。南入坡道按 CAMP 纵断切坡至场心收平。天枢、天璇、天玑、天权合围，玉衡、开阳、摇光沿脊递升。'],size=5.65,dy=17)
    p = page.panel(1142,1193,480,540,'06','七台同制 · 天权台揭顶','1∶100   /   B_DIP4')
    v = View(p,240,245,100)
    layers(v,'DIP4','DIP4',lambda q:q.kind=='pave' and '_PATH-' not in q.id)
    axes(v,[-14,-12,-4,4,12,14],[-11.5,-9,9,11.5],(-17,-15.5,17,15.5),fs=4.3)
    layers(v,'DIP4','DIP4',lambda q:q.kind!='pave' and '_PATH-' not in q.id)
    v.note(0,-3,'斗柄指时仪',5.6,GOLD,1,18)
    v.note(0,6,'天权  /  文曲',5.9,RUST)
    v.note(0,13.6,'南入 5000 × 4200',5.35,JADE)
    p.bar(48,442,100)
    p.note(150,437,[('台面 34000 × 31000   /   梁下 5600   /   脊顶 14000',JADE),
                    '正房内槽 24000 × 18000 轴中，南北檐各四柱。'],dy=14,size=5.4)
    p.note(24,483,[('七台各依当值更换正中器物，余按同一柱网放样。',RUST),
                  '天权用仪，摇光用兵戈架。其余五台案长 4200、宽 1220、高 910。','背墙与前墙厚 400，山墙厚 420。正门移扇，不占门前上台踏道。'],dy=17,size=5.3)
    p = page.panel(1632,1193,523,540,'07','虎贲值舍与三台道折点','1∶100   /   B_HUBEN')
    v = View(p,261.5,269,100)
    v.rect((-21,-22,21,22),WASH,BORDER,.53)
    # 两侧折线均由 TIERS 相邻实际节点裁至营界，保留斜过全宽。
    a,c = (-9*22/114,22),(81*22/108,-22)
    v.oval(0,0,4,None,'#e6cd9f',None)
    for e in (a,c):
        # 裁切到南北边。斜交处的视觉宽度按法线还原。
        near = ends((0,0),e,8)
        far = [(x+e[0]*(e[1]-y)/e[1],e[1]) for x,y in near]
        v.poly(near+far[::-1],'#e6cd9f',None)
        for nearpt,farpt in zip(near,far):
            v.line(nearpt,farpt,LINE,.33,'road')
        v.line((0,0),e,MUTED,.33,'road','4 2')
    horse_corner(v,(0,0),a,c,5)
    layers(v,'HUBEN','HUBEN')
    v.note(-13,-4,'虎贲骑官值舍',5.75,INK)
    v.note(-13,-10,'点验案',5.25,RUST)
    v.note(13,10,'换缰架',5.25,GOLD,0,17)
    v.note(-16,14,'军纛',5.4,GOLD)
    v.note(9.75,-13,'赴 I42',5.2,RUST)
    v.note(-2,17,'赴东桥',5.2,JADE)
    p.dimx(v.X(-21),v.X(21),39,42000)
    p.dimy(487,v.Y(-22),v.Y(22),44000)
    p.bar(43,512,100)
    p.text(316,512,'营界 42 × 44 m，骑舍面东，8 m 车道不设门槛。',5.35,JADE,weight=600)
    p = page.panel(2165,1193,321,540,'08','北门楼剖面与斗台分工','1∶125')
    v = View(p,158,194,125,True)
    timber_view(v,14,[-12,-4.35,4.35,12],7,17,cut=True,dim=False)
    for s in (-1,1):
        v.rect((s*4,0,s*14,7),STONE_FILL,INK,.58,'section')
    p.dimx(v.X(-4),v.X(4),211,8000)
    p.dimy(v.X(14)+10,v.Y(7),v.Y(0),'7000',v.X(14)+1)
    p.text(159,40,'门墩顶 +7.000   /   重檐脊 +17.000',5.2,JADE,weight=600)
    p.bar(39,232,125,4)
    rows = [[B[k]['name'],DIP_NAMES[j],DIP_USE[j],'+'+num(origin(k)[2])] for j,k in enumerate(RIDGE)]
    p.table(13,262,[62,53,121,59],['台名','星君','正中器物','Z'],rows,24,5.6)
    p.note(18,479,[('北门至校场只循 CAMP 独支。',JADE),
                  '天枢至天权面向同一校场，后三台另循梁步行。',
                  '本图中案与架的位置供放样，轮值人员查手册。'],dy=18,size=5.1)


def horse_corner(v,base,previous,nxt,r):
    """任一折点的 R5 内切线及马体全方向保守包络。"""
    x,y=base
    a=math.atan2(y-previous[1],x-previous[0])
    t=(math.atan2(nxt[1]-y,nxt[0]-x)-a+pi)%(2*pi)-pi
    sign=math.copysign(1,t)
    offset=r*math.tan(abs(t)/2)
    ox,oy=x-offset*cos(a)-r*sign*sin(a),y-offset*sin(a)+r*sign*cos(a)
    def pos(q,dr=0):
        ang=a+t*q
        return (ox+(r+dr)*sign*sin(ang), oy-(r+dr)*sign*cos(ang))
    radius=hypot(1.6,.625)
    def contour(delta):
        return [pos(j/64,delta) for j in range(65)]
    v.poly(contour(radius)+contour(-radius)[::-1],'#c5e1d2', JADE,.45,'sweep',opacity=.78)
    v.path(contour(0),JADE,.56,'sweep','3 1')
    v.poly(ctl.hull((*pos(.5),a+t*.5),(1.6,1.6,.625)),SAND,GOLD,.7,'sweep')
    v.arrow(pos(.28),pos(.74),RUST,.53,1.8)
    return ox,oy


def check_water_edges():
    for b,k,i,j in [('INBR','IN_BR','H04','H05'),('OUTBR','OUT_BR','OUT_BEND','LEDGE')]:
        x,y,z=PT(k)
        half=size(b)[1]/2
        l=size(b)[0]/2
        bank=[]
        for a in (i,j):
            u,v,_=PT(a)
            dx,dy=abs(u-x),abs(v-y)
            w=W.nodes[k]['width_m']/2
            # 在全板宽上求来、去水两条直槽的保守包络。内侧端帽只会落在宽 w 的圆内。
            reach=w*hypot(dx,dy)/dy+half*dx/dy
            # 对应上游最远里程及其洪水增量，避免以槽心一点评定整桥。
            allowance=(half*hypot(dx,dy)/dy+w*dx/dy)/hypot(dx,dy)
            peak=W.nodes[k]['flood_m']+max(0,W.nodes[a]['flood_m']-W.nodes[k]['flood_m'])*allowance
            bank.append((reach,l-reach,peak))
        air=origin(b)[2]-size(b)[2]-max(row[2] for row in bank)
        seat=.4
        require(min(e[1] for e in bank) > seat and air >= D['hydraulic_crossings']['TIERS/'+k][1],
                'SKEW_BRIDGE',b)
        STATUS[b+'_edges']=(bank,air,seat)
    reject('文昌南桥西端支座内伸至 800 mm', 'SKEW_BRIDGE',
           lambda:require(STATUS['INBR_edges'][0][0][1] >= .8,'SKEW_BRIDGE','西南角侵水'))
    # 拱桥桥面折线局部斜率的绝对上限。车体长端随坡相对参考点的最大高差。
    STATUS['pitch']=max(ctl.grade(W.path(k)) for k in ('COURT','KING','TIERS'))*max(CAR[:2])/100
    require(STATUS['pitch'] <= V['pitch_allowance_m'],'PITCH_MAX',STATUS['pitch'])


def chain(points):
    lengths=[0]
    for a,c in pairs(points):
        lengths.append(lengths[-1]+ctl.delta(a,c))
    return list(zip(lengths,(p[2] for p in points)))


def deck_panels(page):
    p=page.panel(14,1743,1430,340,'09','文昌岔至北门外 · 三台道全线展开纵断',
                 '横 1∶1000   /   竖 1∶100   /   里程沿 TIERS 折线累计')
    r=W.path('TIERS')
    profile=chain(r)
    v=View(p,56,177,1000,True,10)
    samples=[(0,'文昌岔'),(1,'文昌南桥'),(2,'上台'),(3,'起坡'),(4,'中台西'),(5,'I41'),(6,'中台东'),
             (7,'下台西'),(8,'下台'),(9,'东坡'),(10,'膳道'),(11,'平原'),(12,'东桥'),(13,'I51'),(14,'折北'),
             (15,'坡脚'),(16,'虎贲'),(17,'北垣西'),(18,'I42')]
    v.poly(profile+[(profile[-1][0],-2),(0,-2)],'#ede0bf',None)
    for h in (0,2,4,6,8):
        v.line((0,h),(profile[-1][0],h),GRID,.34,'grid','4 2')
        p.text(38,v.Y(h),('+' if h else '')+str(h),4.9,MUTED,'end',600)
    v.path(profile,INK,1.08,'section')
    for idx,s in enumerate(samples):
        j,title=s
        x,z=profile[j]
        top=52+15*(idx%2) if idx<5 else 73+17*(idx%3)
        v.line((x,z),(x,-2),BORDER,.47,'dimension')
        p.line(v.X(x),top+7,v.X(x),v.Y(z),BORDER,.42,'dimension')
        p.rect(v.X(x)-1.3,v.Y(z)-1.3,2.6,2.6,RUST,None)
        p.label(v.X(x),top,title,5.25,JADE)
        p.label(v.X(x),v.Y(-2)+10+11*(idx%2),num(x),4.55,MUTED)
        if j in (1,12):
            h=2 if j==1 else 1
            l=15 if j==1 else 14
            v.rect((x-l,z-h,x+l,z),STONE_FILL,INK,.57,'bridge')
    for j in (3,6,9,10):
        (x,z),(u,t)=profile[j:j+2]
        v.note((x+u)/2,(z+t)/2,f'{100*(t-z)/(u-x):+.0f}%',5.45,RUST,0,11)
    p.bar(53,270,1000,4,50)
    p.note(322,253,[('文昌岔起算 0.000 m，总长 '+num(profile[-1][0])+' m，路面净宽 8 m，坡折按世界线放样。', JADE),
                    '上台 +8，中台 +4，下台 +2。X205 以东沿纵坡削台，X225 接膳道 +1。X250 收零，东桥过水后经虎贲转北门。',
                    '东西断面从里程 0 至 802.000 对应 Y −300。后段按折线展开，北门外 I42 交轮牧东路，详 03、14。'],size=5.75,dy=19)
    p.text(24,321,'里程 m    /    三台地表顺坡收边，台名碑与铺地不得覆盖路面净界。支座宽均取 400，低水不改桥面高程。',5.2,GOLD,'start',600)
    for j,(b,k,title) in enumerate([('INBR','IN_BR','文昌南引水桥'),('OUTBR','OUT_BR','下台东桥')]):
        p=page.panel(1454+522*j,1743,512 if not j else 510,340,str(10+j),title+' · 东西纵剖','1∶80   /   过水，不行船')
        deck=origin(b)[2]
        l,_,t=size(b)
        low=deck-t
        node=W.nodes[k]
        high,bed=node['flood_m'],node['bed_m']
        rows,air,seat=STATUS[b+'_edges']
        a,c=-rows[0][0],rows[1][0]
        # 纵断水带示全板下的最大左右占宽，水面标注仍是管控点自身值。
        v=View(p,250,103+deck*12.5,80,True)
        v.rect((-l/2,low,l/2,deck),STONE_FILL,INK,.83,'section')
        for x in range(-int(l/2)+1,int(l/2)):
            v.line((x,low),(x+.45,deck),BORDER,.31,'hatch')
        for s in (-1,1):
            v.rect((s*(l/2-seat),bed,s*(l/2+1),low),SAND,INK,.62,'section')
            v.line((s*l/2,deck),(s*(l/2+1.8),deck),INK,.77,'section')
        v.rect((a,bed,c,W.z(k)),WATER,BLUE,.49,'water')
        v.line((a,high),(c,high),BLUE,.64,'water','4 2')
        v.line((-l/2-1,bed),(l/2+1,bed),INK,.74,'section')
        v.line((0,bed),(0,deck+.5),MUTED,.29,'grid','3 2')
        p.dimx(v.X(-l/2),v.X(l/2),61,quant(l),98)
        p.text(v.x,82,'桥面 Z '+num(deck)+'    /    梁底 '+num(low),5.6,RUST,weight=700)
        p.dimy(v.X(l/2)+21,v.Y(low),v.Y(deck),quant(t),v.X(l/2)+1)
        p.dimx(v.X(a),v.X(c),v.Y(bed)+15,'水带投影 '+num(c-a)+' m',v.Y(bed)+1)
        v.note((a+c)/2, (bed+W.z(k))*.5,'床底 '+num(bed),5.4,INK)
        v.note(c/2,(high+low)/2,'净 '+num(STATUS[b]),5.3,BLUE)
        p.note(16,296 if not j else 226,[
            (f'渠宽 {node["width_m"]} m   /   常水 {num(W.z(k))}   /   汛水 {num(high)}   /   最低梁下 {air:.3f} m',JADE),
            f'西端距槽 {rows[0][1]:.3f} m，东端 {rows[1][1]:.3f} m。扣 400 支座后最少余 {min(q[1] for q in rows)-seat:.3f} m。',
            '图示全宽包络，不得把斜交引水缩成正交。' if not j else '板宽 9000，两栏各 500，车行净 8000。内湖水往南经灵台西岩汇入天河。'],
            size=5.2,dy=15)
        if j:
            p.bar(54,310,80,5,2)
            p.text(339,312,'两跨均为独立整梁，水中无墩。',5.35,GOLD,weight=600)


BERTH = {4:(16,-18),6:(16,18),5:(28,18)}


def check_docking():
    width,length = TJ['width_m'],TJ['module_length_m']
    closed={j:(0,(j-5)*length) for j in range(1,10)}
    require(set(BERTH) == set(TJ['removed']),'DOCK_SET',BERTH)
    state=closed.copy()
    clear=100
    traces={}
    for reverse in (False,True):
        for j in (reversed(BERTH) if reverse else BERTH):
            x,y=BERTH[j]
            path=[closed[j],(x,closed[j][1]),(x,y)]
            traces[j]=path
            if reverse:
                path=path[::-1]
            require(state[j]==path[0], 'DOCK_SEQUENCE', (j,state))
            for a,c in pairs(path):
                u,v,w,h=box((a[0]+c[0])/2,(a[1]+c[1])/2,width+abs(c[0]-a[0]),length+abs(c[1]-a[1]))
                require(max(abs(v),abs(h)) <= W.nodes['TJ']['width_m']/2,'DOCK_BANK',j)
                for i,point in state.items():
                    if i == j:
                        continue
                    l,t,r,d=box(*point,width,length)
                    require(min(r,w)<=max(l,u) or min(h,d)<=max(t,v),'DOCK_CLASH',(i,j,a,c))
            state[j]=path[-1]
        if reverse:
            require(state==closed,'NO_RESTORE',state)
        else:
            clear=min(abs(y)-length/2-NAV['lane_m']/2 for x,y in state.values())
            require(clear>=5,'SHIP_LANE',clear)
    STATUS['dock']=traces,clear


def check_approaches():
    """天津北阶从两个转台闭合到御道。栈桥在 I12 止，按整个 W1 通航段找最近航迹。"""
    route = W.path('KING')
    def surface(y):
        for a,c in pairs(route):
            if a[1] >= y >= c[1]:
                return a[2]+(c[2]-a[2])*(y-a[1])/(c[1]-a[1])
        raise ValueError(y)
    west = -W.roads['KING']['width_m']/2
    down, steps, walk, up = [find('TJ','北岸'+k) for k in ('阶脚转台','独立石阶','阶顶平道','阶顶转台')]
    def landing(pad, offset=0):
        l,n,r,s=pad.rect
        z=pad.xyz[2]+pad.height
        low=pad.xyz[2]+.35
        require(quant(r+offset)==quant(west) and s-n>=3 and r>=steps.rect[2]
                and l<=steps.rect[0] and quant(surface(n))==quant(z) and quant(surface(s))==quant(low),
                'LANDING',pad.id)
    landing(down)
    landing(up)
    reject('北岸阶顶转台西缩 1 mm，断开御道','LANDING',lambda:landing(up,-.001))
    require(all(a.rect[1]==b.rect[3] for a,b in pairs([down,steps,walk,up])) and
            down.xyz[2]+down.height==steps.xyz[2] and steps.xyz[2]+steps.height==walk.xyz[2]+walk.height==
            up.xyz[2]+up.height and steps.wh[0]==walk.wh[0]==TJ['steps_width_m'] and
            steps.xyz[0]==walk.xyz[0]==TJ['steps_x_m'] and steps.param==(25,'N') and
            quant(steps.height)==25*152 and quant(steps.wh[1])==25*350,'STAIR_JOINT',steps.id)
    # 调转行向按同一包络。转台中线宽 3 m，步行者沿平道中心和横接中线通过。
    path=[(0,down.xyz[1]),(steps.xyz[0],down.xyz[1]),(steps.xyz[0],up.xyz[1]),(0,up.xyz[1])]
    rails=[q.rect for q in PARTS['TJ'] if q.kind=='rail' and q.name.startswith('北岸') and '接板' not in q.name]
    lateral=min(ctl.edge_box(a,c,r) for a,c in pairs(path) for r in rails)
    gate=find('TJ','北岸横闸')
    STATUS['northpath']=path,min(lateral,down.wh[1]/2,up.wh[1]/2,steps.wh[0]/2)-.45
    require(STATUS['northpath'][1]>=1 and min(ctl.edge_box(a,c,gate.rect) for a,c in pairs(path)) >= .45
            and west-steps.rect[2]==3.5 and west-max(r[2] for r in rails)>=3,'WALK_TJ',lateral)
    def retract(pit,blade,shift):
        dx,dy,dz=shift
        l,t,r,b=blade.rect
        swept=(l+min(0,dx),t+min(0,dy),r+max(0,dx),b+max(0,dy))
        require(all(ctl.within(a,pit.rect) for a in ctl.corners(swept)) and
                blade.kind=='liftbar' and blade.wh[0]==TJ['width_m']==pit.wh[0] and
                blade.xyz[:2]==pit.xyz[:2] and quant(pit.wh[1]-blade.wh[1])>=80 and
                quant(pit.height+dz)>=140 and quant(blade.height+dz)==0 and
                quant(pit.xyz[2]+pit.height)==quant(blade.xyz[2])==quant(surface(blade.xyz[1])),
                'BAR_TRAVEL',(blade.id,swept))
    for s,n in NS:
        bar,slot,board=[find('TJ',n+'岸'+name) for name in ('横闸','横闸地槽','铰接板')]
        retract(slot,bar,(0,0,-bar.height))
        require(ctl.gap(slot.rect,board.rect)>.25 and (s>0 or slot.rect[1]>down.rect[3]),'BAR_JOINT',slot.id)
    # 若改为横向抽板，西伸 9 m 至 -13.5，会越过转台西界并要求加宽口袋。
    reject('天津北岸闸板改为向西横抽，脱出闸槽','BAR_TRAVEL',
           lambda:retract(find('TJ','北岸横闸地槽'),gate,(-gate.wh[0],0,0)))
    a,c=W.path('BERTH')
    half=W.roads['BERTH']['width_m']/2
    deck=(a[0]-half,a[1],c[0]+half,c[1])
    require(a[0]==c[0] and c==PT('I12') and a[2]==c[2]==0 and
            sorted([tuple(u/1000 for u in row[:2]) for row in section('I12')[:2]])==
            [(deck[0],deck[3]),(deck[2],deck[3])],'BERTH_SECTION',deck)
    radius=hypot(*NAV['ship_lwh_m'][:2])/2
    def check_deck(extent):
        d,i,j=min((ctl.edge_box(PT(i),PT(j),extent),i,j) for k,i,j in water_segments() if k=='W1')
        require(d-radius>=NAV['bank_margin_m'],'BERTH_NAV',(d-radius,i,j))
        return d,i,j
    d,i,j=check_deck(deck)
    pos=(deck[2],deck[1])
    x,y,_=PT(i)
    dx,dy=PT(j)[0]-x,PT(j)[1]-y
    t=((pos[0]-x)*dx+(pos[1]-y)*dy)/(dx*dx+dy*dy)
    foot=(x+t*dx,y+t*dy)
    require((i,j)==('TURN','PIER') and 0<t<1 and abs(ctl.delta(foot,pos)-d)<1e-7,'BERTH_FOOT',(i,j,t))
    STATUS['pier']=deck,radius,foot,pos,d-radius
    reject('北埠登船栈桥向北伸长 12 m，压入通航包络','BERTH_NAV',
           lambda:check_deck((deck[0],deck[1]-12,*deck[2:])))


def ship_front(v,y,z,colour=GOLD):
    """通航断面视向东，左北右南。图形以船舶实宽、汛顶、吃水为外限。"""
    _,beam,high=NAV['ship_lwh_m']
    b=beam/2
    v.poly([(y-b,z+.45),(y-b*.9,z-.35),(y-b*.54,z-NAV['draft_m']),(y+b*.54,z-NAV['draft_m']),
            (y+b*.9,z-.35),(y+b,z+.45)],'#b4724b',INK,.62,'ship')
    v.rect((y-b*.78,z+.45,y+b*.78,z+high-.5),SAND,INK,.56,'ship')
    for i in (-.45,0,.45):
        v.rect((y+i*b-.25,z+1.24,y+i*b+.25,z+2.25),FIR,INK,.34,'ship')
    v.poly([(y-b*.95,z+high-.6),(y,z+high),(y+b*.95,z+high-.6)],colour,INK,.53,'ship')
    v.rect((y-b,z-NAV['draft_m'],y+b,z+high),None,RUST,.52,'sweep','3 2')


def tianjin_panel(page):
    p=page.panel(14,2093,1118,490,'12','天津九段浮桥 · 合桥平面与开桥纵剖','1∶100   /   左北右南   /   X 东向上')
    v=View(p,556,126,100,True)
    v.rect((-27,-13,27,7.5),WATER,None)
    v.rect((-53,-4.5,-43,4.5),WASH,LINE,.36,'road')
    v.rect((43,-4.5,48,4.5),WASH,LINE,.36,'road')
    v.rect((-43,-4.5,43,4.5),SAND,GOLD,.58,'bridge')
    for j in range(1,10):
        y=(j-5)*6
        fill='#e7b298' if j in TJ['removed'] else '#f7ebcc'
        v.rect((y-3,-4.5,y+3,4.5),fill,INK,.64,'bridge')
        for s,_ in SIDE:
            v.rect((y-3,s*4,y+3,s*4.5),STONE_FILL,FIR,.38,'rail')
            for dy in (-2.65,0,2.65):
                v.oval(y+dy,s*4.25,.13,None,GOLD,None)
        p.text(v.X(y),v.Y(2.64),f'{j:02}',6.55,RUST if j in TJ['removed'] else INK, weight=700)
    for s,title in NS:
        v.rect((s*43,-4.5,s*27,4.5),PALE,LINE,.54,'bridge')
        for hand,_ in SIDE:
            v.rect((s*27,hand*4,s*43,hand*4.5),STONE_FILL,FIR,.4,'rail')
        v.rect((s*43.3,-4.5,s*43.5,4.5),RUST,INK,.36,'door')
        v.note(35*s,2.7,title+'岸接板 16000',5.2,INK)
        v.note(s*43.4,5.7,'陆闸',4.95,RUST)
        p.dimx(v.X(27*s),v.X(43*s),64,'16000',80)
    v.rect((-43,-1.6,43,1.6),None,JADE,.52,'sweep','6 2')
    v.arrow((-42,0),(41,0),JADE,.63,4.2,True)
    v.note(-35,-2.65,'车行净宽 8000',5.3,JADE)
    v.note(36,-2.65,'每侧余 2400',5.3,JADE)
    v.rect((-47,-12,-44,-4.5),STONE_FILL,LINE,.53,'stairs')
    v.rect((-53,-12,-47,-8),STONE_FILL,LINE,.53,'stairs')
    for i in range(1,18):
        v.line((-47-i*.35,-12),(-47-i*.35,-8),LINE,.33,'stairs')
    v.path([(-45.5,0),(-45.5,-10),(-47,-10)],RUST,.67,'leader')
    v.arrow((-47,-10),(-52.5,-10),RUST,.86,4.1)
    v.note(-35,-9.2,'北阶 25 × 152 / 350',5.25,RUST)
    v.note(-35,-11,'截至 Y −53   全阶见 17',5.25,INK)
    for a,c,title in [(-27,-9,'01—03 留置'),(-9,9,'04—06 拆装'),(9,27,'07—09 留置')]:
        p.dimx(v.X(a),v.X(c),66,title,80,5.05)
    p.dimx(v.X(-27),v.X(27),46,'9 × 6000  =  54000',62,5)
    p.dimy(1011,v.Y(4.5),v.Y(-4.5),9000,v.X(44)+1)
    p.dimy(1039,v.Y(4),v.Y(-4),8000)
    p.dimx(v.X(-9),v.X(9),213,'净口 18000',174,5.1)
    p.text(878,222,'合桥互锁   /   不通船',5.8,RUST,weight=700)
    p.line(21,263,1097,263,GRID,.45,'frame')
    p.text(31,282,'开桥  /  汛水 +0.400 m 升程   ·   中三段移泊，航带无索，先升两岸横闸',5.65,JADE,'start',600)
    v=View(p,556,343,100,True)
    node=W.nodes['TJ']
    lift=node['flood_m']+TJ['freeboard_m']
    v.rect((-27,node['bed_m'],27,node['flood_m']),WATER,BLUE,.47,'water')
    v.line((-27,W.z('TJ')),(27,W.z('TJ')),BLUE,.52,'water','4 2')
    for s,n in NS:
        v.poly([(s*27,lift),(s*43,0),(s*43,-.36),(s*27,lift-.36)],STONE_FILL,INK,.55,'bridge')
        v.line((s*27,lift+1.05),(s*43,1.05),FIR,.48,'rail')
        for j in range(1,9):
            h=lift*j/8
            v.line((s*(43-2*j),h),(s*(43-2*j),h+1.05),FIR,.34,'rail')
        z=find('TJ',n+'岸横闸').xyz[2]
        v.rect((s*43.26,z-1.4,s*43.54,z),None,MUTED,.41,'door')
        v.rect((s*43.3,z,s*43.5,z+1.26),RUST,INK,.4,'door')
        v.line((s*43,0),(s*49,.3 if s<0 else 0),INK,1.2,'section')
        v.note(s*35,1.65,'汛坡 2.50%',5.3,JADE)
        v.note(s*19,-4.05,'箱底 −2.60',5.1,BLUE)
    for j in (1,2,3,7,8,9):
        y=(j-5)*6
        v.rect((y-2.9,lift-3,y+2.9,lift-2),GOLD,INK,.53,'bridge')
        v.rect((y-3,lift-2,y+3,lift),SAND,INK,.57,'bridge')
        v.rect((y-3,lift,y+3,lift+1.05),None,FIR,.5,'rail')
        p.text(v.X(y),v.Y(lift-1),f'{j:02}',5.1,INK,weight=600)
    ship_front(v,0,node['flood_m'])
    v.rect((-4,node['flood_m']-NAV['draft_m'],4,node['flood_m']+3.2),None,RUST,.64,'sweep','4 2')
    p.dimx(v.X(-4),v.X(4),314,'8000',321)
    p.dimx(v.X(-9),v.X(-4),373,'5000')
    p.dimx(v.X(4),v.X(9),373,'5000')
    v.note(33,-2.8,'汛位 −1.400',5.25,BLUE)
    v.note(33,-4.6,'常水 −1.800',5.25,BLUE)
    v.note(29,-6.2,'槽底 −5.500',5.25,MUTED)
    p.bar(49,455,100,5,2)
    p.note(219,438,[('九段以浮排顶面为通车面。常水 Z 0，汛水 Z +0.400。两岸铰接板长 16 m，排端随汛，陆端不动。',JADE),
                    '卸排后按两侧各余 5 m 控制整条航带。拖移与归位见 15。起拖前封桥禁航，收缆清口后仅通船。',
                    '浮箱吃水 1.200 m，常水箱底余深 2.500 m。北岸人行阶宽 4000，设在 X −10，距御道边 3500。'],size=5.5,dy=16.5)


def arch_panel(page):
    p=page.panel(1142,2093,1344,490,'13','朝天桥 · 拱石桥面平面与抛物线纵剖','平面 1∶150   /   纵断横 1∶150、竖 1∶60   /   左北右南')
    v=View(p,664,99,150,True)
    v.rect((-36,-9,36,9),WATER,BLUE,.35,'water')
    v.rect((-80,-5,80,5),WASH,INK,.67,'bridge')
    for s,n in SIDE:
        v.rect((-80,s*4.4,80,s*5),STONE_FILL,INK,.43,'rail')
        for i in range(-40,41):
            v.rect(box(2*i,s*4.7,.26,.26),FIR,None)
    v.rect((-80,-1.6,80,1.6),'#e0e9d8',JADE,.54,'sweep','5 1.5')
    v.arrow((-79,0),(79,0),JADE,.7,4,True)
    v.note(-69,3,'北端门  I48',5.4,RUST)
    v.note(69,3,'南引  I16',5.4,RUST)
    v.note(0,-3,'车身宽 3200  /  至栏内沿余 2800',5.05,JADE)
    p.dimx(v.X(-80),v.X(80),51,'160000',64,4.8)
    p.dimy(1219,v.Y(5),v.Y(-5),10000,v.X(80)+1)
    p.dimy(1261,v.Y(4.4),v.Y(-4.4),8800)
    for (a,z),(c,t) in pairs(CT['profile_yz_m']):
        p.dimx(v.X(a),v.X(c),157,quant(c-a),137,4.8)
    p.line(24,172,1319,172,GRID,.47,'frame')
    v=View(p,664,273,150,True,2.5)
    node=W.nodes['CT']
    bed,high=node['bed_m'],node['flood_m']
    v.rect((-36,bed,36,high),WATER,BLUE,.46,'water')
    v.line((-36,W.z('CT')),(36,W.z('CT')),BLUE,.58,'water','5 2')
    for s,_ in NS:
        v.rect((24*s,bed,26*s,-2),STONE_FILL,INK,.7,'section')
        v.poly([(26*s,bed),(36*s,bed),(37*s,-.54),(26*s,-2)],SAND,INK,.53,'section')
        v.poly([(36*s,bed),(41*s,-.75),(80*s,-.8),(80*s,0),(36*s,0)],'#ece3cc',None)
    v.line((-48,bed),(48,bed),INK,.72,'section')
    d=CT['profile_yz_m']
    arc=[(x/8,soffit(x/8)) for x in range(192,-193,-1)]
    v.poly(d+[[80,-.7],[36,-.7],[26,-2]]+arc+[[-26,-2],[-36,-.7],[-80,-.7]],'#e9d4aa',INK,.78,'section')
    for j in range(-24,25,2):
        v.line((j,soffit(j)),(j+j*.017,soffit(j)+.76),LINE,.39,'hatch')
    v.path([(x,soffit(x)+.76) for x,_ in arc],GOLD,.46,'section')
    v.path(d,INK,1.05,'section')
    for i,(x,z) in enumerate(d):
        v.line((x,z),(x,z+1.05),RUST,.48,'dimension')
        v.note(x,z+1.53,('+' if z else '±')+format(z,'.3f'),5.35,RUST)
    for (x,z),(a,c) in pairs(d):
        v.note((x+a)/2,(z+c)/2+.78,f'{(c-z)/(a-x)*100:+.0f}%',5.05,GOLD)
    ship_front(v,2.3,high)
    v.rect((-4,high-NAV['draft_m'],4,high+3.2),None,RUST,.59,'sweep','4 2')
    p.dimx(v.X(-24),v.X(24),412,48000,v.Y(bed)+1)
    v.note(-15,-1.6,'航孔',5.2,BLUE)
    v.note(17,-4.7,'汛位 −2.400',5.25,BLUE)
    v.note(-17,-4.7,'常水 −3.400',5.25,BLUE)
    v.note(0,-6.6,'槽底 −7.400',5.35,MUTED)
    p.note(69,337,[('起拱 Z −2.000，跨中拱腹 +2.000。',RUST),
                  '拱腹实曲线 z = 2 − y² / 144，|y| ≤ 24 m。',
                  '最薄处 |y| = 1.440，石厚 1185.6 mm。','航带与碰船反例详 16。'],size=5.65,dy=17)
    p.note(1038,337,[('桥面与券腹分别设碰撞。',JADE),'车道宽 8800，边栏各 600。','外侧实体不得横封拱孔。','1∶150 只适用于纵剖的横向量距。'],size=5.5,dy=17)
    p.bar(76,454,150,5,5)
    p.note(328,443,[('桥面最大纵坡 5%，北端 Y −80，南端 Y +80，收在同高岸坪。',JADE),
                    '左北右南，正负斜率按图面由左至右读取。桥面中心对端门 X600。桥下船沿天河往东，图见沿航向的船艏投影。'],size=5.9,dy=17)


def section_details(page):
    p=page.panel(14,2593,762,400,'14','北门外两路纵断与轮牧最急转角','左 横 1∶1000、竖 1∶100   /   右 1∶100')
    for key,path,datum,title,flags in [('HORSE',W.path('HORSE')[:4],153,'I42 → I17 · 轮牧东路','I42 巡道 弯头 I17'),
                                     ('CAMP',W.path('CAMP'),324,'I42 → 北斗校场 · 只走军列','I42 I43 场心')]:
        v=View(p,44,datum,1000,True,10)
        profile=chain(path)
        v.poly(profile+[(profile[-1][0],-1),(0,-1)],'#e6dcc0',None)
        v.line((0,-1),(profile[-1][0],-1),BORDER,.42,'dimension')
        v.path(profile,INK,.74,'section')
        p.text(26,datum-110,title,5.5,JADE,'start',700)
        for (x,z),label in zip(profile,flags.split()):
            v.line((x,z),(x,-1),BORDER,.54,'dimension')
            p.label(v.X(x),v.Y(z)-15,label+'  +'+num(z),5.05,RUST)
            p.text(v.X(x),v.Y(-2.15),num(x),4.7,MUTED)
        for (x,z),(a,c) in pairs(profile):
            v.note((x+a)/2,(z+c)/2,f'{(c-z)/(a-x)*100:.3f}%',5.3,GOLD,0,10)
    p.note(211,269,[('起点同为 I42，里程各自从 0 算起。',JADE),'轮牧先走平段，X780 才起坡。',
                  '校场独支自北门外立即抬升。','两线只有一个共点，先后放行。'],size=5.1,dy=18)
    p.bar(41,375,1000,4,25)
    v=View(p,512,198,100)
    v.rect((-4,-15,4,0),'#e3e8de',None)
    v.rect((0,-4,19,4),'#e3e8de',None)
    v.oval(0,0,4,None,'#e3e8de',None)
    v.path([(-4,-15),(-4,0)]+[(-4*cos(j*pi/36),4*sin(j*pi/36)) for j in range(19)]+[(19,4)],INK,.57,'road')
    v.path([(4,-15),(4,-4),(19,-4)],INK,.57,'road')
    v.path([(0,-15),(0,0),(19,0)],MUTED,.44,'grid','5 2')
    cx,cy=horse_corner(v,(0,0),(19,0),(0,-15),5)
    v.line((cx,cy),(cx-5,cy),GOLD,.41,'dimension')
    v.line((cx,cy),(cx,cy+5),GOLD,.41,'dimension')
    v.note(-1.85,-11,'I02',5.2,RUST)
    v.note(2.1,-6.1,'R5',4.7,RUST)
    v.note(13,2.35,'文昌岔 WEN_FORK',4.95,JADE)
    p.dimx(v.X(-4),v.X(4),41,8000)
    p.note(463,267,[('轮牧单骑最大转角 90°，马体 3200 × 1250。',JADE),'弯心半径 5000，半对角包络 1718。','偏离原道轴最大 1464.5，净边余 817.8 mm。',
                    '右图绿色外带按整马转动外接圆取界。','回监向北出 I02，不从宫门内穿行。'],size=5.2,dy=20)
    p.bar(637,378,100)
    p=page.panel(786,2593,635,400,'15','天津 · 移泊与回装平面','1∶150   /   北上   /   单段 9000 × 6000')
    v=View(p,95,210,150)
    v.rect((-11,-27,36,27),WATER,BLUE,.52,'water')
    v.rect((-11,-4,36,4),'#d0ebed',BLUE,.48,'sweep','4 2')
    for k in range(1,10):
        y=(k-5)*6
        v.rect(box(0,y,9,6),None if k in BERTH else SAND,INK,.51,'bridge','3 2' if k in BERTH else '')
        v.note(-1.8,y,f'{k:02}',5.1,INK)
    for j,path in STATUS['dock'][0].items():
        a,c=BERTH[j]
        v.rect(box(a,c,9,6),'#e7b298',RUST,.63,'bridge')
        for s,n in pairs(path):
            v.arrow(s,n,RUST,.65,3.45)
        v.note(a,c,f'{j:02}',5.15,INK)
    v.arrow((-9,-2),(34,-2),BLUE,.63,3.8)
    v.note(18,2,'净航带 8 m',5.1,BLUE)
    v.note(23,-11,'临泊区',5.15,RUST)
    p.note(352,53,[('一   双向封闭',RUST),'先升陆闸、止船、收缆。','起卸前确认桥上无人车。',
                   ('二   沿东向平移再靠岸',RUST),'04   →   (16, −18)','06   →   (16, +18)','05   →   (28, +18)',
                   ('三   开口复核',RUST),'航带内无排、无索才放船。','回装反序 05、06、04。','销接复查后沉闸放车。'],
                   size=5.5,dy=23.5)
    p.bar(384,350,150,4,5)
    p=page.panel(1431,2593,1055,400,'16','朝天桥 · 汛水最不利航带截面','1∶50   /   朝东看   /   左北右南   /   底标及净空 m')
    v=View(p,527,144,50,True)
    z=W.nodes['CT']['flood_m']
    bed=W.nodes['CT']['bed_m']
    v.rect((-24,bed,24,z),WATER,BLUE,.54,'water')
    v.line((-24,W.z('CT')),(24,W.z('CT')),BLUE,.49,'water','4 2')
    arc=[(x/16,soffit(x/16)) for x in range(-384,385)]
    profile=[(-24,2.36),(-12,2.96),(0,3.2),(12,2.96),(24,2.36)]
    v.poly(profile+arc[::-1],'#ead7b3',INK,.77,'section')
    for j in range(-23,24):
        target=3.2-abs(j)*.02 if abs(j)<=12 else 2.96-(abs(j)-12)*.05
        v.line((j,soffit(j)),(j,target),BORDER,.32,'hatch')
    for s in (-1,1):
        v.rect((s*24,bed,s*25,-2),STONE_FILL,INK,.55,'section')
    v.rect((-4,z-1.2,4,z+3.2),None,RUST,.65,'sweep','4 2')
    ship_front(v,2.3,z)
    v.line((-4,soffit(4)),(4,soffit(4)),RUST,.42,'dimension','2 1')
    v.line((4,soffit(4)),(4,z+3.2),RUST,.99,'dimension')
    p.dimy(v.X(5.3),v.Y(soffit(4)),v.Y(z+3.2),'1089',v.X(4)+1,5.05)
    p.dimy(v.X(-5.15),v.Y(soffit(4)),v.Y(z),'4289',v.X(-4)-1,5.05,left=True)
    p.dimy(v.X(5.3),v.Y(z),v.Y(z-1.2),'1200',fs=4.8)
    p.dimx(v.X(-4),v.X(4),46,'8000',fs=5.05)
    p.dimx(v.X(-24),v.X(24),310,'48000',295,5.4)
    v.note(-17.4,-1.58,'汛位 −2.400',5.8,BLUE)
    v.note(-17.4,-4.35,'常水 −3.400',5.8,BLUE)
    v.note(17.4,-4.3,'吃水 1200',5.5,INK)
    v.note(15,-6.45,'床底 −7.400',5.5,INK)
    v.note(16,4.2,'拱冠 +2.000   /   带边 +1.889',5.5,RUST)
    v.note(-15,4.4,'剖至 Y ±24，跨外接 13 纵断',5.35,JADE)
    p.bar(57,364,50,4,2)
    p.note(299,337,[('船长 10000，宽 3400。图中横漂至 Y +2.300，船侧贴至航带南缘。北缘对称。',JADE),
                  '顶高为水上 3200，吃水另计。汛水下拱净 4288.9，余 1088.9，高于 500 底线。常水下余 2088.9。',
                  '若拱冠降至 +0.800 m，汛水带边净空仅 3088.9，船顶侵入 111.1，拒绝出图。'],size=5.7,dy=18)


def north_landing(page):
    p=page.panel(14,3003,1140,340,'17','天津北岸 · 石阶上下转台与御道纵断','1∶100   /   左北右南   /   X 东向上')
    v=View(p,1314,108,100,True)
    v.rect((-128,-4.5,-43,4.5),SAND,LINE,.56,'road')
    v.rect((-43,-4.5,-39,4.5),PALE,FIR,.54,'bridge')
    v.rect((-43.5,-4.5,-43.3,4.5),RUST,INK,.41,'door')
    for y in (-123,-43):
        v.line((y,-4.5),(y,4.5),GOLD,.45,'dimension','3 2')
    v.rect((-128,-1.6,-39,1.6),None,JADE,.45,'sweep','4 2')
    v.arrow((-41,0),(-127,0),JADE,.59,4,True)
    for k in ('阶脚转台','阶顶平道','阶顶转台','独立石阶'):
        obj=find('TJ','北岸'+k)
        l,n,r,s=obj.rect
        v.rect((n,l,s,r),STONE_FILL if k!='阶顶平道' else PALE,INK,.56,'stairs')
        if obj.kind=='step':
            for i in range(1,obj.param[0]):
                v.line((n+i*.35,l),(n+i*.35,r),LINE,.33,'stairs')
    for item in PARTS['TJ']:
        if item.name.startswith('北岸') and item.kind=='rail' and '接板' not in item.name:
            l,n,r,s=item.rect
            v.rect((n,l,s,r),FIR,FIR,.41,'rail')
            for i in range(ceil((s-n)/2)):
                v.rect(box(n+i*2+.25,(l+r)/2,.28,.28),LIGHT,None)
    path,clear=STATUS['northpath']
    path=[(y,x) for x,y in path]
    for a,c in pairs(path):
        ribbon(v,a,c,.9,'#d5aeab',RUST,False)
        v.arrow(a,c,RUST,.52,3.5)
    v.note(-87,3.0,'御道   9000   /   向北上坡 5%   /   龙车宽 3200',5.6,JADE)
    v.note(-115,-3,'Y −123  坡顶 +4.000',5.25,INK)
    v.note(-54,-3,'Y −43  坡脚 ±0.000',5.25,INK)
    v.note(-90,-6.2,'阶道边至御道路边 3500     /     护栏 400 在阶外     /     护栏至道路 3100',5.4,FIR)
    v.note(-98,-9,'平道  +4.000',5.1,JADE)
    v.note(-85,-11.1,f'步行包络 900   /   转台单边余 {quant(clear)}',4.9,RUST)
    v.note(-51,-6,'阶脚 +0.200',5.2,RUST)
    v.note(-43.4,-5.5,'升闸',5.1,RUST)
    p.dimx(v.X(-123),v.X(-43),44,'80000    /    同轴无阶缓坡',61,5.1)
    p.dimy(v.X(-38),v.Y(4.5),v.Y(-4.5),'9000',v.X(-39),5)
    p.dimy(v.X(-38),v.Y(-8),v.Y(-12),'4000',fs=4.9)
    for a,b,label in [(-126,-123,3000),(-123,-55.75,67250),(-55.75,-47,'8750'),(-47,-44,3000)]:
        p.dimx(v.X(a),v.X(b),249,label,233.5,5)
    sec=View(p,1314,316,100,True)
    sec.line((-128,0),(-39,0),BORDER,.37,'grid','5 2')
    sec.rect((-126,3.65,-55.75,4),STONE_FILL,INK,.58,'section')
    sec.path([(-123,5.05),(-55.75,5.05),(-47,1.25)],FIR,.64,'rail')
    for i in range(34):
        y=-123+2*i
        sec.line((y,4),(y,5.05),FIR,.4,'rail')
    for i in range(6):
        y=-55.75+i*1.75
        z=4-i*.76
        sec.line((y,z),(y,z+1.05),FIR,.41,'rail')
    stairs_profile(sec,-55.75,4,25,.152,.35)
    sec.poly([(-47,.2),(-44,.05),(-44,-.3),(-47,-.15)],STONE_FILL,INK,.43,'section')
    sec.path([(-128,4),(-123,4),(-43,0),(-39,0)],GOLD,.73,'road','5 2')
    sec.note(-96,.52,'赭虚线   御道纵坡    /    青实线   阶道栏顶',5.1,FIR)
    p.dimy(32,sec.Y(4),sec.Y(0),4000,fs=4.8,left=True)
    p.note(974,58,[('北阶与御道分行',JADE),'北行过闸，先向西折上石阶。','由 Y −47 起升，每级 152 / 350。','至 −55.75 登顶，沿直道北行。','到 −123 才可向东接御道平段。',
                   ('上下口均宽 3000',JADE),'阶脚随坡，南 +0.050，北 +0.200。','阶顶转台 +4.000，两端同高。',('横闸中心 Y ±43.4',RUST),
                   '升起封行，沉板 1260 贴平。','地槽宽 280，深 1400，板厚 200。','不得向西抽闸占用阶道侧岸。'],size=5.6,dy=20)
    p.bar(985,304,100,5,2)


JOINT_MAP={
    'I01':('A-001 / 004','御道到阊阖，过门前后保持 +4'),
    'I02':('D-001 / 004','文昌东来，入文昌岔转正东'),
    'I03':('E-001','客道西接瑶池南堤岔'),
    'I04':('A-001 / 004','天厨接下台东侧步行膳道'),
    'I10':('C-001','北埠沿河路经本区转东南'),
    'I11':('C-001','接天市北埠沿河路西端'),
    'I12':('C-001','登船栈桥南端交天市南北大街'),
    'I13':('C-001','接天市沿河路东端，东抵 I54'),
    'I15':('F-001','津路北上，接天津南岸'),
    'I16':('F-001','朝天道北上接石拱桥南坡'),
    'I17':('F-004','房宿来马沿轮牧东路入 I42'),
    'H02':('E-001','W1  来自分水，折东南过北埠'),
    'H03':('F-004','W1  向束木西麓，过伏流口'),
    'H04':('E-001','W2  在文昌南桥下过三台道'),
    'H05':('D-001 / 004','W2  交西北，过阁道下入紫微'),
    'H07':('A-001','W2  内湖东出，过下台东桥')
}


def north_quay(page):
    p=page.panel(1164,3003,715,340,'18','北埠登船栈桥与 W1 船体扫掠','1∶150   /   北上   /   栈桥止于 I12')
    deck,radius,foot,pos,gap=STATUS['pier']
    v=View(p,181+360*1000/150,162,150)
    l,t,r,b=deck
    turn,pier=PT('TURN')[:2],PT('PIER')[:2]
    start=(turn[0]-.025*(turn[0]-PT('H02')[0]),turn[1]-.025*(turn[1]-PT('H02')[1]))
    channel=[start,turn,pier,(-311,0)]
    # 浅蓝为计算局部，虚线仅代表船体扫掠范围，不延伸为水岸。
    p.rect(16,30,498,299,'#e6f3f2',None)
    for a,c in pairs(channel):
        v.poly(ends(a,c,radius*2)+ends(c,a,radius*2),WATER,None)
    for a in (turn,pier):
        v.oval(*a,radius,None,WATER,None)
    # 此段中心线持续向左转。圆外侧取两法线间弧，内侧取两偏移线交点。
    angles=[math.atan2(b[1]-a[1],b[0]-a[0]) for a,b in pairs(channel)]
    require(all(a>b and a-b<pi/2 for a,b in pairs(angles)),'BERTH_BEND',angles)
    for side in (-1,1):
        def cast(o,theta,dist=radius):
            return o[0]-side*dist*sin(theta),o[1]+side*dist*cos(theta)
        edge_path=[cast(start,angles[0])]
        for o,(a,b) in zip(channel[1:-1],pairs(angles)):
            if side>0:
                edge_path.extend(cast(o,a+(b-a)*j/24) for j in range(25))
            else:
                edge_path.append(cast(o,(a+b)/2,radius/cos((a-b)/2)))
        v.path(edge_path+[cast(channel[-1],angles[-1])],BLUE,.48,'sweep','3 2')
    for a,c in pairs(channel):
        v.arrow(a,c,BLUE,.6,3.3)
    for (x,y),name in zip((turn,pier),('TURN','PIER')):
        v.oval(x,y,.49,None,INK,None)
        v.note(x,y,name+'   '+num(x)+' / '+num(y),5.25,BLUE,0,13)
    v.oval(*foot,radius,None,None,RUST,.73,'sweep')
    v.oval(*foot,.35,None,RUST,None)
    v.line(foot,pos,RUST,.77,'dimension')
    edge=tuple(a+(c-a)*radius/(radius+gap) for a,c in zip(foot,pos))
    v.oval(*edge,.38,None,RUST,None)
    v.note((edge[0]+pos[0])/2,(edge[1]+pos[1])/2,f'净余 {gap:.3f} m',5.2,RUST,0,16)
    v.rect(deck,SAND,INK,.73,'bridge')
    for i in range(1,40):
        v.line((l,t+i*.5),(r,t+i*.5),GOLD,.24,'floor')
    v.rect((-361,t,-359,b),PALE,FIR,.42,'road')
    v.arrow((-360,23),(-360,5),JADE,.57,3.8,True)
    v.line((l,b),(r,b),RUST,1.03,'seam')
    p.dimx(v.X(l),v.X(r),v.Y(t)-10,'8000',v.Y(t)-1,5)
    p.dimy(v.X(l)-22,v.Y(t),v.Y(b),'20000',v.X(l)-1,5,left=True)
    v.note(r+4,22.5,'I12    Z 0',5.3,RUST)
    v.note(-373,1.7,'靠水端 Y +4',5.4,JADE)
    v.note(-373,14,'BERTH',5.3,INK)
    p.note(290,217,[('最接近栈桥东北角    (−356, 4)',RUST),
               f'垂足   ({foot[0]:.3f}, {foot[1]:.3f}) m',
               f'轴线至角点  {gap+radius:.3f} m',
               f'扣船体全向半径  {radius:.3f} m',
               '浅蓝底止于局部范围，非实岸。'],size=5.3,dy=19)
    p.note(530,51,[('航迹与岸线',JADE),'干流由 H02 折东南，','在 TURN 折东至 PIER，','再沿 Y 0 通往天津。','船长 10 m，宽 3.4 m。','两侧虚线包住任意转角。',('交接面与栈桥',JADE),
                 '路面 Z 0，宽 8 m。','向南到 Y +24 交天市。','槽上禁止增设横向构件。','此图验通过，不验靠泊。'],size=5.8,dy=21)
    p.bar(560,303,150,5,3)
    p=page.panel(1889,3003,597,340,'19','十六处跨区接面与邻图索引','图号省 TG-   /   坐标见 02')
    external={k for k,port in PORTS.items() if any(e['sublevel']!=LEVEL for e in port['ends'])}
    require(set(JOINT_MAP)==external,'SEAM_ATLAS',external)
    rows=[]
    for k,(other,role) in JOINT_MAP.items():
        port=PORTS[k]
        near=[e['sublevel'] for e in port['ends'] if e['sublevel']!=LEVEL]
        require(len(near)==1 and W.levels[near[0]]['zone']=='TG-'+other[0],'PEER',k)
        rows.append([k,other,port['name'],num(PT(k)[2]),role])
    p.table(14,31,[50,100,126,53,240],['接面','邻区图','接口','Z m','交接关系'],rows,15.9,5.75,left=(2,4))
    p.note(19,313,[('I41、I42、I43、I45、I48、I51、I54 为区内接口。水口标高取常水面。',JADE),
                 '端面按四角世界坐标逐毫米匹配，分段坡率按总控里程。邻图只对照交接位置和使用方向。'],size=5.3,dy=14)


def sheet_region():
    page=Page(1,2500,3380,'01   太微平原与山梁   /   三台道、北门分流与天河过船控制')
    p=page.panel(14,77,1540,1106,'01','分区总平面 · 三片并界与五十处地标','1∶1000   /   L_TG_TaiWei   /   +X 东，+Y 南')
    region_index(p)
    map_features(View(p,553,965,1000))
    ports_panel(page)
    north_panels(page)
    ridge_panels(page)
    deck_panels(page)
    tianjin_panel(page)
    arch_panel(page)
    section_details(page)
    north_landing(page)
    north_quay(page)
    return page


def leaf_sweeps():
    """关扇 → 入槽全开。两片按相反方向旋转，止口外角修至铰轴同心弧。"""
    for part in allparts():
        if part.kind == 'door':
            vertical = bool(part.row['yaw_deg']%180)
            side,normal = int(vertical),int(not vertical)
            half,thickness = part.wh[side]/2,part.wh[normal]
            for sign,n in SIDE:
                axis = part.xyz[:2]
                axis[side]+=sign*half
                axis[normal]+=part.param*thickness/2
                x,y=axis
                dx,dy = ((part.param,-sign) if vertical else (-sign,part.param))
                yield part,(x,y),vertical,dx,dy,half,thickness
        elif part.kind == 'leaf':
            sign,direction=part.param
            dx,dy = -sign,direction
            t,r=part.wh
            x=part.xyz[0]+sign*t/2
            y=part.xyz[1]-direction*r/2
            yield part,(x,y),False,dx,dy,r,t


def sweep_rect(geom,opened=False):
    p,(x,y),vertical,dx,dy,r,t=geom
    # 内缘扫过整象限；厚度的外侧闭位还占铰点后方 t。收弧后整扇从不越过两扇中缝。
    interval=(0,t if opened else r)
    if vertical:
        return box(x+dx*(r-(0 if opened else t))/2,y+dy*interval[1]/2,
                   r+(0 if opened else t),interval[1])
    return box(x+dx*interval[1]/2,y+dy*(r-(0 if opened else t))/2,
               interval[1],r+(0 if opened else t))


def check_kinetics():
    leaves=list(leaf_sweeps())
    for geom in leaves:
        p,axis,vertical,dx,dy,r,t=geom
        swung=sweep_rect(geom)
        opened=sweep_rect(geom,True)
        if p.kind=='leaf':
            require([quant(j) for j in opened] == [quant(j) for j in p.rect],'OPEN_90',p.id)
        for q in PARTS[p.b]:
            if q is p or q.kind not in FURNISH|{'wall','column','plinth','door','step','rail','platform','leaf','sliding'}:
                continue
            if quant(p.xyz[2])>=quant(q.xyz[2]+q.height) or quant(q.xyz[2])>=quant(p.xyz[2]+p.height):
                continue
            a,c,u,w=swung
            x,y,i,j=q.rect
            require(min(i,u)-max(a,x) < 1e-7 or min(j,w)-max(c,y) < 1e-7,'SWING',(p.id,q.id,q.name,swung,q.rect))
    STATUS['leaves']=len(leaves)
    for s,n in NS:
        edge=abs(find('LEI',n+'廊下阶').rect[1 if s<0 else 3])
        room=('纠录' if s<0 else '廉访')+'典者'
        wallface=min(abs(q.xyz[1])-q.wh[1]/2 for q in PARTS['LEI'] if q.name==room+'前墙')
        STATUS[room+'阶脚']=wallface-edge
        require(wallface-edge >= 1.8,'TURN_SPACE',n)
        reject('雷府'+n+'厢前墙退回距轴 19 m','TURN_SPACE',lambda:require(18.8-edge>=1.8,'TURN_SPACE',n))
    for s,n in NS:
        sill=find('TONG',n+'中门可拆木槛')
        plug=find('TONG',n+'藏槛槽与齐平盖板')
        require(plug.wh[0] >= sill.wh[0]+.2-1e-6 and plug.wh[1]>=sill.wh[1]+.14 and
                plug.height >= sill.height+.04 and plug.xyz[2]+plug.height==0,'SILL_PIT',plug.id)
        # 6200 本体带收榫，下板后伸回 6400。平移时精确闵氏和为两个相接矩形，不转向。
        first=box(0,s*10.4,6.2,3.42)
        second=box(-3.75,s*12,13.7,.22)
        obstacles=[q for q in PARTS['TONG'] if q.kind in FURNISH|{'wall','step','platform','plinth'}]
        solids=[q.rect for q in obstacles]
        solids+=[(-3.2,8.2,3.2,8.45),(-3.2,-8.45,3.2,-8.2)]+list(BANDS.values())
        free=min(ctl.gap(h,r) for h in (first,second) for r in solids)
        require(free >= .1-1e-6,'SILL_CLEAR',free)
        STATUS[n+'撤槛']=free
    def latch(opened, covering, in_place):
        require(opened and covering and not in_place,'SILL_LOCK','门开、槛撤、盖合方可放行')
    latch(True,True,False)
    reject('只开扇、木槛未撤', 'SILL_LOCK', lambda:latch(True,True,True))
    reject('藏槛槽敞口就放行', 'SILL_LOCK', lambda:latch(True,False,False))

    active={'LING','LEI','MING','OBS','ARCH','TONG','DUAN','WWU','EWU','WYE','EYE','WLAW','ELAW','COURT','SCREEN'}
    shapes={b:{q.id:q.rect for q in PARTS[b] if q.kind in FURNISH|{'wall','plinth','column','rail'}} for b in active}
    for i,obj in enumerate(leaves):
        if obj[0].b in active:
            shapes[obj[0].b]['leaf'+str(i)]=sweep_rect(obj,True)
    def walk(label,pts,solids,r=.45):
        distance,where=route_clearance(pts,solids,r)
        require(distance>=.1,'WALK',(label,distance,where))
        STATUS.setdefault('walk',{})[label]=(distance,where)
    for b,chains in {
        'LEI':[('迎令上殿',[(-41,0),(-17,0),(-9,0),(-1,0)]),
               ('北厢纠录',[(0,-8),(0,-18.8),(-9,-18.8),(-9,-24),(-10,-24)]),
               ('南厢廉访',[(0,8),(0,18.8),(-9,18.8),(-9,24),(-10,24)]),
               ('北值房出勤',[(33,-24),(24,-24),(24,-32)]),
               ('南值房出勤',[(33,24),(24,24),(24,-32)]),
               ('绕坛接后廊',[(0,0),(0,-4.6),(9,-4.6),(9,0),(24,0)])],
        'MING':[('前庭登礼坛',[(0,28),(0,16),(0,7),(0,4.15)]),
                ('五室贯通',[(-26,0),(-6,0),(-6,-5),(0,-5),(0,-11),(0,-5),(6,-5),(6,0),(26,0)])],
        'OBS':[('东阶到浑仪',[(18,0),(11,0),(0,0),(-1.94,0)]),('入记录室',[(8,0),(8,-7.6)])],
        'ARCH':[('东阶检卷',[(27.12,0),(0,0),(0,-16)])],
        'LING':[('朝见从南入',[(0,35),(0,1)]),('北门赴后殿',[(0,-24),(0,-35)])]
    }.items():
        for title,path in chains:
            walk(title,path,shapes[b])
    all_solids={}
    for b in ('TONG','DUAN','SCREEN','WLAW','ELAW','WYE','EYE','WWU','EWU','COURT'):
        tx,ty,_=origin('TONG')
        x,y,_=origin(b)
        for code,rect in shapes[b].items():
            all_solids[b+'_'+code]=translate(rect,x-tx,y-ty)
    for s,n in SIDE:
        walk(n+'掖经角门入庑',[(68*s,82),(68*s,48),(31.75*s,48),(31.75*s,-12),
                         (25*s,-12),(25*s,-26),(53*s,-26),(53*s,-69)],all_solids)
        # 闭朝使者仍能抵前厅，只把闭门作为实障。角门开扇在此模式收起。
        closed={q:r for q,r in all_solids.items() if '_leaf' not in q}
        closed.update({q.id:q.rect for q in PARTS['TONG'] if q.kind=='door' or q.name.endswith(('值房内门','值房联门'))})
        closed.update({'南闭门':(-3.2,8.2,3.2,8.45),'北闭门':(-3.2,-8.45,3.2,-8.2)})
        walk(n+'掖闭朝递表',[(s*68,82),(s*68,48),(s*31.75,48),(s*31.75,4.5),(s*18.5,4.5)],closed)
        locked=[(s*31.75,-12),(s*25,-12)]
        reject(n+'庑锁门仍准边路入内','CORNER_LOCK',
               lambda:require(route_clearance(locked,closed,.45)[0]>0,'CORNER_LOCK',n))
    walk('东班横穿就位',[(-68,82),(-68,48),(-39,48),(-39,42),(14,42),(14,24),(19,24)],all_solids)
    walk('核帖至唱班',[(53,-111.5),(53,-106),(42,-106),(42,-109),(10,-109)],all_solids)
    mark=find('COURT','太微谒者赞引班石')
    require(all(o.at()[0]>mark.at()[2] and o.at()[3]<mark.at()[1] for o in PARTS['LING'] if '三公' in o.name),
            'RITES','三公在赞引位东北')
    walk('西班就位',[(-68,82),(-68,48),(-31.75,48),(-31.75,27),(-22,27)],all_solids)
    # 004 / 21—23 的实物、接面与过路范围。保持原 TURN_M 及接坡点不动。
    turn=PT('TURN_M')
    extra=find('MING','阶前横街南补铺')
    front=find('MING','接朝天桥北路前庭六米踏道')
    route=[(-20,0),(-10,3.5),(10,3.5),(20,0)]
    street=W.roads['PATROL']['width_m']/2
    def forecourt(rect):
        line=[(x+turn[0],y+turn[1]) for x,y in route]
        nearest=min(ctl.edge_box(a,b,front.at()) for a,b in pairs(line))-street
        south=rect[3]-max(y for x,y in line)-street
        require(rect[1]==turn[1]+street and rect[0]<=line[0][0]-street and rect[2]>=line[-1][0]+street and
                min(nearest,south)>=.5 and front.at()[3]==turn[1] and extra.xyz[2]+extra.height==-1,
                'MING_LINK',(nearest,south))
        return route,nearest,south
    STATUS['forecourt']=forecourt(extra.at())
    reject('明堂阶脚漏铺南侧横街','MING_LINK',lambda:forecourt((*extra.at()[:3],extra.at()[1])))
    bridge=find('LANG','北巷接望楼过道')
    require(bridge.at()[1]==W.rect('B_WATCH')[3] and bridge.at()[3]==W.rect('B_LANG')[1] and
            origin('LANG')[2]==origin('WATCH')[2]==bridge.xyz[2]+bridge.height+2 and
            bridge.wh[0]-sum(q.wh[0] for q in PARTS['LANG'] if q.kind=='rail')==5.4,'WATCH_LINK',bridge.id)
    obstacles={q.id:q.at('WATCH') for b in ('LANG','WATCH') for q in PARTS[b]
               if q.kind in FURNISH|{'column','plinth','rail','wall'} and q.xyz[2]<5.6}
    walk('郎署北巷接望楼西跑',[(-1,20),(-5.5,20),(-5.5,4.35),(-6.75,4.35),(-6.75,-3.95),(-4.25,-3.95)],obstacles)
    for office,wing,side in [('WOFF','WWU',1),('EOFF','EWU',-1)]:
        a=find(office,'署至庑廊门过街石')
        b=find(office,'穿庑至朝庭过街石')
        end=0 if side>0 else 2
        require(a.at()[end]==W.rect('B_'+office)[2-end] and a.at()[2-end]==W.rect('B_'+wing)[end]
                and b.at()[end]==W.rect('B_'+wing)[2-end] and b.at()[2-end]==W.rect('B_COURT')[end]
                and a.wh[1]==b.wh[1]==4.4,'OFFICE_LINK',office)
        obs={q.id:q.at(office) for ref in (office,wing) for q in PARTS[ref]
             if q.kind in FURNISH|{'wall','plinth','column','window'}}
        walk(B[office]['name']+'穿庑入庭',[(0,0),(64*side,0)],obs)


def gate_details(page):
    p=page.panel(14,2243,652,430,'09','A—A  穿堂中道纵剖放大','1∶50   /   北 → 南   /   Y 门轴 ±8200')
    v=View(p,325,325,50,True)
    timber_view(v,11.5,[-8.4,8.4],6,13.5,front=False,cut=True,hall='TONG',dim=False)
    v.rect((-10,-.24,10,0),STONE_FILL,INK,.7,'section')
    v.line((-14,0),(14,0),INK,.85,'section')
    for sign,n in NS:
        v.rect((sign*5,0,sign*8.2,6),None,RUST,.54,'door','4 1')
        v.rect((sign*8,6,sign*9,6.34),RED_WOOD,INK,.56,'section')
        v.note(6.5*sign,3.6,n+'门开位',5.2,RUST)
        v.line((8.69*sign,0),(8.91*sign,0),VIOLET,1.32,'detail')
    v.rect((-3.5,0,5.5,4.8),None,GOLD,.7,'sweep','6 2')
    v.note(0,2.5,'龙车高 4800',5.5,GOLD)
    v.note(0,.7,'中道 0%',5.1,JADE)
    v.note(0,14.3,'脊 +13.500',5.1,RUST)
    p.dimy(v.X(11.4),v.Y(6),v.Y(0),6000,v.X(9.7))
    p.dimy(v.X(-11.6),v.Y(13.5),v.Y(0),13500,left=True)
    p.dimy(v.X(1.6),v.Y(6),v.Y(4.8),1200,fs=4.45)
    p.dimx(v.X(-10),v.X(10),350,20000,333)
    p.dimx(v.X(-9),v.X(9),370,18000,353)
    p.bar(38,400,50,3)
    p.text(368,403,'南北中门齐开。朱虚线投影开扇，紫线为切顶界。揭槛后承重面无凸起。',5.25,JADE)
    p=page.panel(676,2243,877,430,'10','南中门启闭与可拆木槛外移','1∶20   /   北门按 Y 镜像   /   局部 m')
    v=View(p,621,103,20)
    for s,n in SIDE:
        o=find('TONG','南中门'+n+'垛')
        draw_part(v,o,rect=translate(o.rect,0,-5))
        o=find('TONG','南中门'+n+'开扇')
        draw_part(v,o,rect=translate(o.rect,0,-5))
        v.line((s*3.2,3.2),(s*3.2,4.32),INK,.58,'wall')
        v.note(3.7*s,3.4,'门垛',5.2,LIGHT)
    v.rect((-3.2,3.2,3.2,3.45),None,RUST,.54,'door','4 2')
    v.rect((-3.2,3.69,3.2,3.91),SAND,VIOLET,.69,'door')
    v.rect((-3.1,3.69,3.1,5.8),None,VIOLET,.52,'sweep','4 1')
    v.arrow((0,4),(0,5.8),VIOLET,.83,4.4)
    v.note(0,4.7,'先收榫，再向南平移',5.3,VIOLET)
    p.dimx(v.X(-3.2),v.X(3.2),49,6400,66,5)
    p.dimx(v.X(-2.95),v.X(2.95),81,5900,99,5)
    p.dimy(v.X(-4.55),v.Y(0),v.Y(3.2),3200,left=True)
    p.note(20,52,[('开扇 90°   /   开启后双侧各扣 250',RUST),
                  '1   两端活榫各 100。闭门时先收榫，抬起通长木槛。',
                  '2   6200 × 220 本体沿门中线移出，最少侧余 100。',
                  '3   中心到 y +12.0 后西移 7500，侧移时不旋转。',
                  '4   落入盖板下，盖平后再开双扇。归位按反序。',
                  '5   扇端外角按铰轴同心弧收口，避免内合时两端咬撞。'],size=5.75,dy=19.8)
    p.text(22,190,'南槽收纳平面    /    1∶20    /    中心 x −7.500，y +12.000',5.65,JADE,'start',600)
    a=View(p,197,265,20)
    a.rect((-3.34,-.26,3.34,.26),STONE_FILL,INK,.74,'detail')
    a.rect((-3.3,-.18,3.3,.18),PAPER,LINE,.42,'detail')
    a.rect((-3.2,-.11,3.2,.11),SAND,GOLD,.54,'detail')
    p.dimx(a.X(-3.34),a.X(3.34),228,6680,250)
    p.dimy(377,a.Y(-.26),a.Y(.26),520)
    p.note(23,307,[('木槛 6400 × 220 × 180   /   单独编号',RUST),
                  '内腔 6600 × 360 × 220。盖合后与坪面齐平，承重不撤。',
                  '槽边距西班前缘 1740。撤槛时先清门区，再开放班列。'],size=5.6,dy=19)
    p.bar(35,399,20,4)
    p.text(762,404,'向前坪外移至 y +12.0',5.35,VIOLET)
    p=page.panel(1563,2243,517,430,'11','东庑角门与短角墙','1∶50   /   西侧对称')
    v=View(p,59-500,203+240,50)
    for n in ['翼北端接缝','翼角封边','角门南颊','庑可锁角门','角门北颊','庑短角墙','庑回折墙']:
        draw_part(v,find('TONG','东'+n),'TONG')
    v.rect((27.91,-13.3,28.09,-10.7),None,VIOLET,.62,'door','3 1')
    v.path([(43,-12),(25,-12),(25,-19)],JADE,.81,'passage','5 2')
    v.arrow((25,-17),(25,-19),JADE,.84,4.2)
    v.note(25,-17.5,'北入东庑',5.1,JADE)
    v.note(32,-12,'开启后净 2240',5.15,JADE)
    v.note(37.25,-14,'实墙 18500',5.2,LIGHT)
    v.note(46.5,-20,'接庑南墙',5.35,RUST)
    p.dimy(v.X(24.1),v.Y(-13.3),v.Y(-10.7),2600,fs=4.55,left=True)
    p.dimx(v.X(28),v.X(46.5),120,18500,145,4.7)
    p.note(22,294,[('墙厚 400，双扇厚 180。闭时两颊与扇身扣接，闭口高 4200。',RUST),
                  '东角门 X628，西角门 X572。两口均在 Y −212，向厅侧开启。',
                  '开朝经侧路折入庑南口，避中轴。平日横闩锁闭，来客由翼厅接待。',
                  '北颊少 1 mm 或缺扇，闭合验收即失败。'],size=5.5,dy=19)
    p.bar(42,399,50,4)
    p=page.panel(2090,2243,476,430,'12','端门中洞开扇平面','1∶80   /   局部 Y 向南')
    v=View(p,238,173,80)
    for q in PARTS['DUAN']:
        if q.kind=='leaf' or q.name.endswith('主门墩'):
            draw_part(v,q,'DUAN')
    v.rect((-4,.5,4,.75),None,VIOLET,.42,'door','3 2')
    v.rect((-1.6,-7,1.6,7),None,JADE,.52,'sweep','4 1')
    v.arrow((0,6.7),(0,-6.7),JADE,.72,4.5)
    v.note(-8,0,'西门墩',5.25,LIGHT)
    v.note(8,0,'东门墩',5.25,LIGHT)
    p.dimx(v.X(-4),v.X(4),53,8000,70,5)
    p.dimx(v.X(-3.75),v.X(3.75),82,7500,122,5)
    p.dimy(v.X(13.1),v.Y(-1.5),v.Y(1.5),3000,v.X(12)+1)
    p.dimy(v.X(-5.2),v.Y(-3.5),v.Y(-1.5),2000,fs=4.6,left=True)
    p.note(21,290,[('端门轴 Y −140.500    /    洞高 6600',RUST),
                  '外缘 y +61，内缘 +58，铰轴 +60，开扇端部 +56。','厚 250，扇长 4000。支承垛厚 3000，开位向北伸 2000。',
                  '静态直入两侧各余 2150。转弯后的最小值见 07。'],size=5.6,dy=20)
    p.bar(42,400,80,4)


# ----- 输出及回读。图、清册、页面分开校核，不以一个层次的通过代替另一个。 -----
BUILDERS=(sheet_region,sheet_ling,sheet_tong,sheet_rear,sheet_lei)
CODE = [f'TG-B-{j:03}' for j in SHEETS]
PNG_RESULT = ('texts','segments','width','height','clips','overlaps','lines','empty','geometry')
MAIN_SCRIPT=TECH/'天宫施工图_TG-B.py'
OBJ_ADDR={file:ROOT/W.zones[ZONE][file] for file in ('script','objects','svg_dir','manual')}
require(list(OBJ_ADDR.values())==[MAIN_SCRIPT,LISTING,ATLAS,BOOK],'OWNER','施工图独占路径有变')


def sha(s):
    return hashlib.sha256(s.encode('utf-8')).hexdigest()


def build_json(rows):
    # 任何一条都可按行摘录，先由 JSON 再解析，防止序列化过程中引入小数或类型漂移。
    data='[\n  '+',\n  '.join(json.dumps(t,ensure_ascii=False,separators=(',',':'),allow_nan=False) for t in rows)+'\n]\n'
    parsed=json.loads(data,object_pairs_hook=ctl.unique)
    require(parsed==rows and len(data.splitlines())==len(rows)+2,'RELOAD','清册回读')
    check_catalog(parsed)
    return data


def check_atlas(graphics,items):
    table={p.id:p for p in items}
    counts={}
    require(list(graphics)==CODE,'SHEET_SET',list(graphics))
    for code,svg in graphics.items():
        root=ET.fromstring(svg)
        description=root.find(XML_NS+'title').text
        x,y,w,h=map(int,root.get('viewBox').split())
        require(description==code+' '+SHEETS[int(code[-1])] and root.get('width')==f'{w}mm'
                and root.get('height')==f'{h}mm' and x==y==0 and DIGEST in root.find(XML_NS+'metadata').text,
                'TITLE_BLOCK',code)
        group=[g for g in root.iter() if g.get('data-part')]
        present={g.get('data-part') for g in group}
        needed={k for k,p in table.items() if p.row['sheet']==code}
        require(needed<=present<=table.keys(),'PART_GEOMETRY',(code,needed-present,present-table.keys()))
        for g in group:
            k=g.get('data-part')
            require(g.get('data-shape')==table[k].kind and len(g)>1 and
                    g[0].tag==XML_NS+'title' and k+' · '+table[k].name in g[0].text,
                    'EMPTY_GEOMETRY',(code,k))
        # 原生矢量坐标不依赖国外字库、栅格或剪裁。非线性段已离散为显式节点。
        require({q.tag[len(XML_NS):] for q in root.iter()} <=
                {'svg','title','metadata','desc','g','rect','polygon','polyline','ellipse','text'},'NATIVE',code)
        counts[code]=(w,h,len(list(root.iter(XML_NS+'text'))),len(needed),len([g for g in root.iter() if g.get('data-panel')])-1)
        if code==CODE[0]:
            def values(tag):
                return [g.get('data-'+tag) for g in root.iter() if g.get('data-'+tag)]
            require(Counter(values('building'))==Counter('B_'+b for b in B) and Counter(values('interface'))==Counter(PORTS.keys())
                    and Counter(values('reach'))==Counter(a+'-'+c for k,a,c in water_segments())
                    and Counter(values('route'))==Counter(k for k,a,c in road_spans()),'TOTAL_MAP',code)
            for g in root.iter():
                if g.get('data-interface'):
                    require(ast.literal_eval(g.get('data-section-mm'))==section(g.get('data-interface')),'FACE_DRAW',g.attrib)
    return counts


def read_receipt(graphics,counts):
    if not BOOK.exists():
        return {}
    comment=re.search(r'<!-- TG-B-EDGE (.*?) -->', BOOK.read_text(encoding='utf-8-sig'))
    if not comment:
        return {}
    old=json.loads(comment[1],object_pairs_hook=ctl.unique)
    for k,data in graphics.items():
        row=old.get(k,{})
        if row.get('sha256')!=sha(data) or row.get('texts')!=counts[k][2]:
            return {}
    return old


def edge_qa(graphics,counts):
    receipt={}
    for k,data in graphics.items():
        res=edge_sheet(data)
        ver=re.search('Edg/([0-9.]+)',res['ua'])
        require(res['texts']==counts[k][2] and ver,'QA',k)
        row=dict(sha256=sha(data),edge=ver[1],**{field:res[field] for field in PNG_RESULT})
        receipt[k]=row
        print('PASS Edge',k,ver[1],str(row['width'])+'×'+str(row['height']),
              ' '.join(f'{name}={row[name]}' for name in PNG_RESULT if name not in ('width','height')),'临时 PNG 已清理',flush=True)
    return receipt


def validate_receipt(data,graphics,counts):
    if not data:
        return
    require(set(data)==set(CODE),'QA_SET',set(data))
    for k,row in data.items():
        w,h,n,*_=counts[k]
        require(row['sha256']==sha(graphics[k]) and row['texts']==n and row['segments']>0
                and [row['width'],row['height']]==[ceil(w*96/25.4),ceil(h*96/25.4)]
                and all(row[field]==0 for field in PNG_RESULT[4:]),'QA_MISMATCH',(k,row))


def write_checked(path,content,check=False):
    targets={LISTING,BOOK,*(ATLAS/(k+'.svg') for k in CODE)}
    require(path in targets and path.resolve()==path and ROOT in path.parents,'OUTPUT',path)
    if path.exists() and path.read_text('utf-8-sig')==content:
        return
    require(not check,'DRIFT',path.relative_to(ROOT))
    path.write_bytes(content.encode('utf-8'))
    require(path.read_bytes().decode('utf-8')==content,'WRITE',path)
    print('已生成',path.relative_to(ROOT),flush=True)


def generate_model():
    items=make_parts()
    verify(items)
    require(len(allparts())==len(items) and not any(k not in B for k in PARTS),'PART_PARENT',PARTS.keys())
    obj=build_json([q.row for q in items])
    graphics={p.code:p.svg() for p in (f() for f in BUILDERS)}
    counts=check_atlas(graphics,items)
    print('PASS',D['contract_version'], DIGEST[:12],len(TILES),'片 /',len(B),'处 /',len(PORTS),'接面 /',
          len(list(water_segments())),'水段 /',len(list(road_spans())),'路段 /',len(items),'件 / 逐轴偏差 0 mm',flush=True)
    print('PASS 5 张 XML',sum(r[4] for r in counts.values()),'分图 /',sum(r[2] for r in counts.values()),'文字 /',
          STATUS['pairs'],'对干涉筛查 /',STATUS['leaves'],'扇 /',len(STATUS['walk']),'条步行线 /',len(TESTS),'负向反例',flush=True)
    print('PASS 通明殿',' '.join(f'{k}≥{v[0]:.3f}m' for k,v in W.out['hall'].items()),flush=True)
    print('PASS 天津开口 %.3fm / 朝天汛水余 %.3fm / 文昌南、下台东全板汛空 %.3f、%.3fm / 轮牧余 %.3fm'%
          (STATUS['flood'][0],STATUS['flood'][2],STATUS['INBR_edges'][1],STATUS['OUTBR_edges'][1],STATUS['horse'][0]),flush=True)
    return items,obj,graphics,counts


# ----- 可读手册。说明、每一行实物与校核表来自本次生成批。 -----
def tab(header,rows):
    def line(cells):
        cells=[str(cell).replace('|','&#124;') for cell in cells]
        require(len(cells)==len(header) and all('|' not in s and '\n' not in s for s in cells),'MD_CELLS',cells)
        return '| '+' | '.join(cells)+' |'
    return '\n'.join([line(header),line(['---']*len(header)),*(line(row) for row in rows)])


def mark(ref):
    return f'<a id="{ref}"></a>'


def folded(label,content):
    return f'<details>\n<summary>{label}</summary>\n\n{content}\n\n</details>'


def signed(z):
    return ('+' if z>0 else '')+num(z)


def axis_chain(axis):
    return ' + '.join(str(quant(b-a)) for a,b in pairs(axis))


def figure(n):
    k=CODE[n-1]
    name=k+' '+SHEETS[n]
    target='TG-B/'+k+'.svg'
    return f'{mark("fig"+str(n))}\n\n## {name}\n\n[打开原幅 {k}]({target}) · [本图所列单件](#items{n})\n\n![{name}]({target})'


def front_matter(items,obj,counts,measured):
    version=D['contract_version']
    caption='原幅 Edge 已验' if measured else '本次仅生成几何，Edge 待验'
    sheets=[]
    for n,k in enumerate(CODE,1):
        w,h,labels,quantity,panels=counts[k]
        sheets.append([f'[{k}](#fig{n})',SHEETS[n],f'{w} × {h}',panels,labels,f'[{quantity}](#items{n})'])
    return [
        '# TG-B 太微垣、三台、北斗、九天应元府与两桥｜建筑施工说明与物件清册',
        f'**K8 钟山天庭 · 阶段 2 · {version} · PAL 盛唐大明宫高台木构**',
        f'本册覆盖 {len(TILES)} 片、{len(B)} 处地标和 {len(PORTS)} 个接面，共 {sum(c[4] for c in counts.values())} 个分图、{len(items)} 件。'
        f'单人自审。应用范围为 UE5 米制灰盒、通行和物件落位。{caption}。未进入引擎实玩。无需制作人决断。',
        '[查 50 处父点与使用人](#parents) · [接面与纵坡](#ports) · [扫掠与反例](#checks) · [验收记录](#result) · '
        '[完整物件表](#objects) · [JSON](../技术参考/天宫施工物件清册_TG-B.json) · [生成器](../技术参考/天宫施工图_TG-B.py)',
        tab(['图号','内容','原幅 mm','分图','文字','单件'],sheets),
        '### 坐标与图例',
        '唯一放样依据为[总控规范与放样表](天宫世界UE5施工规范与放样表.md)和[同版坐标](../技术参考/天宫UE5放样坐标.json)。'
        '对图用[总控与分区图](天宫UE5总控与坐标分区图.svg)。天津桥心为零点。+X 向东，+Y 向南，+Z 向上。'
        f'工作层 §{LEVEL}§ 的世界原点为 ({joinxyz(W.levels[LEVEL]["origin_m"],", ")}) m。'
        '层原点只在接面转换时使用一次。建筑局部坐标直接叠加父点。纸面毫米按原幅 100% 量取，图签注明分图比例与竖向夸张。',
        '粗实线为剖切，青黑为实体轮廓，细灰线为投影与轴网，赭色为量尺。门扇弧线按铰边画，朱线为动作或控制边界。'
        '紫虚线标切顶线或受礼后续路径，具体见分图。北向平面中左掖在东、右掖在西。两桥详图单独标明旋转方向。'
        '悬停单件可查编号和三围，SVG 的 §data-part§ 对应 JSON 的 §id§。编号是放样索引，班石、点卯碑均不作星点或人数推断。',
        f'坐标 SHA-256 为 §{DIGEST}§。清册 SHA-256 为 §{sha(obj)}§。'
    ]


def region_doc():
    return [
        figure(1),
        '### 从文昌到北门',
        '西片跨 X −500 至 −60、Y −340 至 +24。中片跨 X −60 至 +240、Y −340 至 +84。东片跨 X +240 至 +920、Y −900 至 +84。'
        '三块共享边线，北部缺口归邻区。高程控制在 −20 至 +100 m。地面、铺装、栏杆和斜垣都按实界落位。',
        '文昌方向由 I02 下接文昌岔，I03 从西接客道。上台 +8，中台 +4，下台 +2。中台 I41 与天津御道同高平交，向北出 I01。'
        '下台东缘最后 2 m 随三台道削坡，X225 接 I04 膳道支点，X250 到太微平原零坪。下台东桥过 W2，出 I51 后折向东北，经虎贲到 I42。'
        '虎贲骑舍东开，西置点验案，东侧换缰架不入八米路带。图 09 给出逐个坡折里程。',
        '北门内六米直道穿常陈七营之间，过东西太阴门巡线至后殿北阶。门外东西为轮牧干路，向北是校场独支。'
        '李靖所部从营内出北门，不从虎贲营房、雷府或七台借道。天枢、天璇、天玑、天权接校场四角，玉衡、开阳、摇光沿东梁递升。'
        '七台皆面南。南门宽 5 m，后墙两窗，屋脊高出台面 14 m，前后檐柱距 23 m。各台器物按使用需求分配，供核验占地。',
        tab(['台名','使用人','Z m','当值器物','梁道踏步 mm','平长 m'],[
            [B[b]['name'],DIP_NAMES[j],signed(origin(b)[2]),DIP_USE[j],f'{n} × {quant(h/n)} / {quant(t/n)}',num(t)]
            for j,(b,n,h,t) in enumerate(STATUS['ridge'])]),
        '四条步行支路在校场四角接入。天权南门外先留平头，西下校场、东过斗柄。梁道总宽 4 m，拐角铺条不叠面。'
        '检查每条直段中心两侧各 1.8 m 的铺面连续性、阶梯端高和相邻台界。校场南中沿 CAMP 切六米上坡口，过 I43 到场心才收平。',
        '### 皇城墙与街门',
        '北门净口 8000 × 7000。中华门横街宽 6000，东西太阴门门洞均为 6000 × 6500，设横闩。南垣两掖净口各 5000。'
        '东西垣侧只在 Y −519 至 −513 与 −328 至 −322 断开。两太阳门在 X448、752 和 Y −231，'
        '各为连续 5000 × 16000 × 7000 实墙。上下咬合 2500 厚垣身。斜角依轮廓砌筑，斜向法厚 2000。封墙不配门扇、切墙洞或通行链接。',
        '### 天津与朝天桥',
        'W1 从 H02 经北埠航口、天津、内湖汇口、朝天桥向 H03 下行。W2 从 H04 经文昌南桥到 H05，出紫微内湖后由 H07 回本区，'
        '转南经下台东桥、灵台西岩，在两桥之间入 W1。水面、床底、汛位分别放样。JOIN 沿干流宽 62 m，支槽到汇口仍留 10 m。',
        '天津 X0。御道自 Y −43 至 −123 以 5% 抬升到 +4。北岸石阶宽 4 m，X −10。阶脚转台 Y −47 至 −44 随御道同坡。'
        '从 +0.200 起，25 级，每级升 152、踏 350，至 Y −55.75 到 +4。平道北行 67.25 m 到坡顶再向东折回御道。'
        '阶道东边至御道西边 3500，栏外至御道 3100。转台宽 3 m，转弯按半径 450 mm 单人，最少净余 1050。'
        '南端 I54 接沿河路，I15 出津路。朝天桥 X600，北端 Y −80，经明堂支路、端门外横路到 I48，南端 Y +80 接 I16。'
        '天津开闭、朝天拱腹、船形与汛水下界见本图 12、13、15、16 和[验算](#checks)。'
        '图 17 展开北岸石阶与御道。图 18 给北埠栈桥与船形投影。图 19 供跨区检索。'
    ]


def ling_doc():
    return [
        figure(2),
        '### 由横街登月台',
        '中华门横街 Y −325，净宽 6 m。横街北边至御阶脚仍有 4 m。中央丹陛宽 4 m，御阶在两旁，各宽 8 m。'
        '从 Y −332 连上二十级，150 / 350，到 +3 m。月台 90 × 24 m，北端以 24 × 2 m 同标高过板接主殿，导入南中门。'
        '车止横街。殿后以宽 8 m、长 26 m 夹道接后殿同高南廊。',
        f'主殿外包 106 × 70 m，南北向轴线 X600。横向柱网 13 间，柱距 mm 为 {axis_chain(LX)}。'
        f'进深 9 间，柱距 mm 为 {axis_chain(LY)}。台明边至最外柱中各留 3000。'
        '外檐柱 Ø680，围身柱 Ø760，金柱 Ø880 配 1400 方覆莲础，墙厚 600。南中门 8000 × 5400，次门各 4800，山面廊门 4200。'
        '立面以平面已扣出的门窗投影，窗下槛高 1100。',
        '主殿为重檐庑殿，四廊围中厅，内槽挑空。总控 5.6 m 为外廊梁底，内槽按本轮净高 6.0 m 放样，世界 Z 分别为 +8.600、+9.000。'
        '殿脊 +27.000。内槽切顶线高出台明 5.800，外廊为 5.400。§FG_TG_B_LING_01_ROOF§ 切顶保影，墙头 Top Cap 80 mm 计入墙高。'
        '屋顶上檐无可行走楼板。',
        '### 常朝、临礼与班列',
        '玉帝御座面南，台高 600，前案和御座同置在台面。北部五方礼座只用于应时临礼。中央黄帝含枢纽居中，苍帝在东、赤帝在南、白帝在西、黑帝在北。'
        '三公在东，九卿在其正北，内五诸侯近中道西侧。铜鹤、宝鼎和成对幡幢退到中道两侧。内五诸侯沿局部 x −9.500 排列，避开西铜鹤。',
        '太微谒者先在东庑北端的亭内核帖，再避开廊柱向西入庭，在 (610, −309, 0) 的赞引班石唱班。三公班石在此位东北。'
        '两处共用一位谒者，亭属 B_EWU，班石属 B_COURT。亭详见 [004](#fig4)，路线见 [003](#fig3) 的 08。'
    ]


def tong_doc():
    return [
        figure(3),
        '### 坐标、门禁与七间穿堂',
        '本章用 B_TONG (600, −200, 0) 作局部原点，X 向东，Y 向南。I48 与旧图 (0, 66) 同点，穿过北中门后在 (0, −20) 接朝庭。'
        '硬尺和通行姿态取[通明殿地理构造](通明殿地理构造.md)、[原图](通明殿布局详图.svg)及[旧通行脚本](../技术参考/通明殿通行.py)。'
        '仅解析旧脚本的语法树，保留原 13 组障碍和受礼坐标。新柱础、内外踏道和开扇实物另做一次扫掠。',
        tab(['控制部位','平面 mm','竖向 mm','定位或工况'],[
            ['端门','结构 8000，净 7500','净 6600','铰轴 y +60，内皮 +58，北伸至 +56'],
            ['内屏','20000 × 2000，四扇实接','3800','x −16 至 +4，y +34.5 至 +36.5，南缘至端门内皮 21.5 m'],
            ['前坪','56000 × 23400','±0','侧界 x ±28，y +11.1 至 +34.5。西、东两坪分列'],
            ['通明殿','56000 × 20000','脊 13500','柱网 54000 × 18000，外檐投影进深 23000'],
            ['中明间','8400 × 18000','±0，梁下 6000','七间正中平穿，纵坡 0%，无常设台坎'],
            ['南北中门','结构 6400，净 5900','净 6000','各扣开扇 250 × 2。轴在 y ±8.2，开扇内端 y ±5'],
            ['左右次间','各宽 4800','+300','二级入次间，四级至值房。北置架铃，南西钟东鼓'],
            ['东西两翼','前后室各 18000 × 9000','+900，净 6000','南北阶宽 8000，侧阶宽 4000，均六级 150 / 350'],
            ['两庑角门','结构 2600，双扇开净 2240','净 4200','x ±28，y −12。角墙回折至 x ±46.5，再北接两庑南封墙'],
            ['殿外朝庭','78000 × 96000','±0 露天','两庑外墙各开一道廊门通官署，南口与前坪分流']]),
        f'面阔七间的轴距 mm 为 {axis_chain(TX)}，进深为 {axis_chain(TY)}。翼门跨轴处用抱框柱抬梁，便门净宽 2600，柱础不落在门中。'
        '南北踏道切入翼台边缘，台基网格按踏道扣槽后接上平台。朝庭与两翼等高线以本图 01、02、08、09 为准。',
        '### 开朝与闭朝分别走一遍',
        '**闭朝。** 南北中门、两庑角门和未授权内门落锁。从右掖纵路进入西翼直符收表厅，长案、验印台、急卷柜分开。'
        '张道陵与许逊值西后室，葛玄与丘弘济值东后室。来使由左掖纵路进入东翼候宣轩，茶几与长榻让出回廊。'
        '获准传奏后经值房北便门下阶入朝庭。值守者在中厅北半取兵器、用急传符铃，钟鼓靠南。',
        '**开朝。** 口令放行前清空门区。木槛两端各收榫 100，6200 × 220 本体平抬，沿中线外移到 y ±12 后向西移 7500，落入本侧齐地槽。'
        '复盖再开双扇。先从右掖入坪，西班就西坪，东班在 y +42 横穿后沿内屏东面入列，清空横道方放车驾。'
        '外使可经开启的两角门进入庑南口。驶离与还驾分别验算，前坪不作原地调头。停驾再起的接法见[扫掠表](#checks)。',
        '端门至内屏按门内皮量 21.5 m，扇端至屏南缘只余 19.5 m，车行按后者的障碍实位扫掠。'
        '双扇按铰轴同心弧收止口外角。槛槽、门闩与活动扇的事件时序仍需在 UE 中复查。'
    ]


def rear_doc():
    return [
        figure(4),
        '### 殿后、宿卫和官署',
        '后殿在北门与凌霄殿之间，台明 +3，南接同高夹道，北经二十级踏道落至营前。东西暖阁分开，中央留阅奏席。常陈西四营、东三营夹道排列。'
        '东面余下一院单作宿卫，四角分道，营内兵器架留出南口。北门外分流见 [001](#fig1)。',
        '文书库在西北，台面 +2。东西各四列、每列南北两段，共十六段档案架。每段 10800 × 550 × 2680，十二格列，背板计入深度。'
        f'最窄架间 {STATUS["shelf"]:.3f} m，端部留 1.360 m。中横巷接东阶，检卷案偏在横巷南侧。'
        '向东过殿后夹道到郎署，三排各五庐。庐门向南，轮值榻、戈架、巡符案分别落位。'
        '望楼在十五庐以北。分图 22 的北巷过道从 Y −473 接到 −484，长 11000、宽 6000。两栏各占 300，净宽 5400，均接 +2 台面。'
        '西上第一跑，北平台折返，东跑回南。二层板留井口，南接板跨到值守层，警鼓置上层。',
        '西庑廊门接西官署，南面是仪仗场。东庑廊门接东官署，南面是议事厅。西官署供临朝纠察，东官署供太白金星处理外事。'
        '右执法与西官署沿用闻仲的临朝职责，雷府本署独立。东庑北端廊下设谒者亭，核帖案与匣架同用 YEZHE 子组。'
        '分图 23 沿 Y −279 展开两署入庭线。每侧先过 7000 的铺面，穿 13000 庑廊，再走 7500 齐地石面到朝庭。两段铺面宽均为 4400。'
        '候朝院出北口向东至右掖，来使馆出北口向西至左掖。',
        '### 明堂、灵台与天河北岸',
        '从朝天桥北引向西到 TURN_M，或由右掖门沿横路西来。明堂南庭自 Y −118、Z 0 起，八级每级升 125、踏 750，宽 8000。'
        '分图 21 在阶脚南侧 X358 至 406、Y −115 至 −111 补铺齐地路面。横行净带在 X362 至 372 向南让开阶脚，'
        '到 X392 再渐收，X402 回原路。按整段中心线两侧各 3000 加端圆核验，阶脚和补铺南边分别余 500。TURN_M 与原纵坡不动。'
        '明堂台面 +1。四面开门，南北两室夹中室，东西两室贯通边跨。外墙厚 480，隔墙厚 360。四面月令案各用一色，'
        '中室 6400 × 5200 宗祀礼坛南上四级，坛上置铜鼎。西室存太常卿正祀典籍，东室分供祭馔。'
        '礼坛与外门之间维持可连续步行的南北通道和绕行线。',
        '灵台居明堂正西，东阶脚 (327, −146, +2) 接 PATROL 末点。向西上二十级 150 / 350 到 +5。'
        '北、南、西三面低石栏高 920，东面留入口。西沿 X291，内湖出水中心 X280，东岸 X285，水平相隔 6 m。'
        '台面较常水高 7.140 m。浑仪圆台直径 8000，高 600，观天浑仪转动外径 5600。圭表置南，气运记录室在东北，门向南，梁下 5200。'
        '台外岩岸退镜和仰视遮挡见[相机技术方案](../技术参考/俯视角CRPG室内与建筑相机技术方案.md)。'
    ]


def lei_doc():
    distances=STATUS['reserve']
    return [
        figure(5),
        '### 从东太阴门到西府门',
        '新址只设府院，无星点。总控父点 (837, −516, 0) m，建筑外包 80 × 64 × 17 m，西东边 X797、877，北南边 Y −548、−484。'
        '西府门外脸 (797, −516, 0) 与东太阴门轴 (752, −516, 0) 同高相望，经 I45 (780, −516, 0) 接巡道。'
        '**闭门两扇外脸净距 45 m。** 东太阴门扇厚 180 全收在轴西，东脸 X752。西府门扇厚 160 全收在府内，西脸 X797。'
        '其中东太阴门楼下 5 m，两门楼外皮间露天 40 m。以两扇为端面，对全部清册逐件检查中间 45 × 6 × 6.5 m 净空。'
        'I45 轴到西府门 17 m，巡道东边到门 14 m。'
        '整院地面面层向下埋 350，最高脊顶 Z +17.000。',
        '### 两进分工',
        '西门净宽 6000，雷门使者在北亭验令，南亭候令。演雷坪南北各十二块点卯碑，两排各六，正中留 6 m 迎令带。'
        '雷鼓在两阵外侧。碑只给站位次序，二十四天君与三十六雷将分开记述。'
        '正殿西向，南北向正脊。台明 28000 × 30000，墙中 20000 × 22000，墙厚 500。四面八阶，升 1200。'
        '回廊绕挑空内槽，梁下 5600。西正门 5400 × 4800，东门移扇。闻仲法坛在东侧面西，坛面 +1.800，雷令案在法座前。'
        '沙盘居西北，双鞭仪仗架在西南，沿坛北边绕行可抵后院。',
        '北厢纠录、南厢廉访，均有公案、复核长案和四柜。前墙离轴 20 m，阶脚离轴 17.8 m，扣墙半厚 0.2 m 后两边各留 2 m 转身。'
        '主门错到 X828，副门 X846。房内轴深 9 m，换得两侧畅通。后院两雷兵值房向西接发兵廊。'
        '法坛、点卯和雷兵分区，值房可直接出勤。金鞭与麒麟纹为旧仪仗形象，归属、坐骑现状和人物名录均未由建筑推定。',
        '### 后院出勤',
        '急令从 X861 廊道北行，Y −548 出门，再北行 10 m 后折西至 X780。由巡道北上到 Y −648，向西到 I42，北过 I43 进入校场。'
        '廊柱轴距 6400，础间 5680，北口净宽 5000。按 3 m 步队中心线，每边仍余 1 m。上巡道后服从路口分时，不横穿房宿交马坪。',
        f'按院界到道路净边量，最近轮牧东路 {distances["HORSE"]:.3f} m，三台道 {distances["TIERS"]:.3f} m，'
        f'校场支路 {distances["CAMP"]:.3f} m，东巡道 {distances["PATROL"]:.3f} m。总控要求至少 {num(D["new_sites"]["B_LEI"]["keepout_m"])} m。'
        '选址与史料界限见[九天应元府与财部正署星官选址考据](../考据资料/九天应元府与财部正署星官选址考据.md)。'
    ]


def parent_doc():
    rows=[]
    for j,k in enumerate(ALL_IDS,1):
        people='、'.join(B[k]['people']) or '—'
        rows.append([f'{j:02}','B_'+k,B[k]['name'],joinxyz(origin(k)),joinxyz(size(k),' × '),
                     people,len(PARTS[k]),f'[{SHEET[k]:03}](#fig{SHEET[k]})'+('、[004](#fig4)' if k=='EWU' else '')])
    return [
        mark('parents'),'## 地标、实物归属与人员索引',
        '地标外包和父点均从总控读取。使用人按总控登记，空白项用横线表示。院内分栋沿用父点，接坡、引道、藏槛槽、地下基础和转角墙按单件真实边界另查。'
        '东庑分在两张图，按父点计数时谒者亭仍归东庑，按图号计数时归 004。',
        tab(['序','父点','名称','世界 m','外包 m','登记使用人','件','图号'],rows)
    ]


def port_doc():
    rows=[]
    def triple(x):
        return ', '.join(str(n) for n in x)
    for k in ORDERED_PORTS:
        p=PORTS[k]
        a,c,d,e=section(k)
        require(a[:2]==e[:2] and c[:2]==d[:2] and a[2]==c[2] and d[2]==e[2],'PLUMB',k)
        adjacent='、'.join(dict.fromkeys(o['sublevel'].replace('L_TG_','') for o in p['ends']))
        rows.append([k,p['name'],adjacent,joinxyz(PT(k)),triple(a[:2]),triple(c[:2]),triple((a[2],e[2])),
                     f'{mm(p["width_m"])} × {mm(p["clear_m"])}',num(p['grade_max_pct'])])
    road=[]
    for k,a,c in road_spans():
        record=W.roads[k]
        length=ctl.delta(a,c)
        grade=100*(c[2]-a[2])/length
        require(abs(grade) <= record['grade_max_pct']+1e-7,'SEGMENT_GRADE',(k,a,c,grade))
        road.append([k,record['name'],joinxyz(a),joinxyz(c),f'{length:.3f}',f'{grade:+.4f}',
                     joinxyz([record['width_m'],record['clear_m']],' × '),num(record['grade_max_pct'])])
    water=[]
    for key,i,j in water_segments():
        source,target=W.nodes[i],W.nodes[j]
        a,c=PT(i),PT(j)
        width=source['width_m'],target['width_m'] if j!='JOIN' or key!='W2' else source['width_m']
        water.append([key,i+' → '+j,joinxyz(a),joinxyz(c),joinxyz(width,' → '),
                      joinxyz([source['bed_m'],target['bed_m']],' → '),joinxyz([source['flood_m'],target['flood_m']],' → '),
                      f'{100*(c[2]-a[2])/ctl.delta(a,c):+.4f}'])
    return [
        mark('ports'),'## 接缝、有效边界与坡折表',
        '按接面定义的前进方向列左、右两端。中心为世界 m，两底角列世界 XY 整数 mm。两底角共用下限，两顶角共用上限。'
        'I 口下限为路面，H 口以床底为下限，常水位另列。两侧各取层原点换算中心和四角，各分量最大残差 0 mm。'
        'I41、I42、I43、I45、I48、I51、I54 在本层内部交接。干支路分列，不在路口取平均宽度。',
        tab(['接面','控制点','相接层','世界中心 m','左底 XY mm','右底 XY mm','下、上 Z mm','宽 × 高 mm','坡限 %'],rows),
        '主干交接向西经 I02 接文昌、I03 接宫东客道，向北经 I01 接阊阖。I04 只接膳道。I10、I11、I12、I13 与北埠沿河街、登船口衔接。'
        'I15、I16 交南侧引路，I17 接房宿。H02、H03 为天河入出，H04、H05、H07 为紫微引水入出。',
        folded(f'展开 {len(road)} 个本区路段的三维折点、净界和纵坡',
               tab(['线路','路名','起 XYZ m','终 XYZ m','平长 m','坡 %','宽 × 高 m','限 %'],road)),
        '### 水系断面',
        '按实际水流方向列常水面 XYZ、床面 Z 和汛面 Z。H05 先交西北片区，经阁道下方进入紫微，内湖出流由 H07 回本区。每个本区段的常水和汛水都向下游降低。',
        tab(['水系','起点 → 终点','起 XYZ m','终 XYZ m','宽 m','床面 m','汛面 m','坡 %'],water)
    ]


def check_doc(items):
    hall=[]
    for k,(low,distance,index,name,pose) in W.out['hall'].items():
        x,y,t=pose
        hall.append([k,name,index,f'{x:.3f}, {y:.3f}, {math.degrees(t):.2f}°',f'{distance:.6f}',f'{distance-low:.6f}',f'{low:.6f}'])
    fitted=[[k,res[3],f'{res[0]:.6f}',f"{min(res[0],W.out['hall'][k][0]):.6f}"] for k,res in STATUS['fitted'].items()]
    leafname={'leaf'+str(i):g[0].id for i,g in enumerate(leaf_sweeps())}
    def part_id(k):
        k=k[k.index('TG-B-'):] if 'TG-B-' in k else k.split('_')[-1]
        return leafname.get(k,k)
    things={p.id:p for p in items}
    route_table=[]
    for route,(clear,raw_hit) in STATUS['walk'].items():
        tag=part_id(raw_hit)
        route_table.append([route,f'{clear:.3f}',tag,things[tag].name])
    wh=[]
    for b,k in [('INBR','IN_BR'),('OUTBR','OUT_BR')]:
        edge,air,seat=STATUS[b+'_edges']
        wh.append([B[b]['name'],num(origin(b)[2]),num(origin(b)[2]-size(b)[2]),num(W.nodes[k]['flood_m']),
                   f'{STATUS[b]:.3f}',f'{air:.6f}',f'{min(e[1] for e in edge)-seat:.6f}'])
    limit=STATUS['flood']
    return [
        mark('checks'),'## 实测、反例与适用范围',
        '### 龙车、仪仗与人行',
        f'车体长 9 m，轴后 {V["rear_m"]} m、轴前 {V["front_m"]} m，宽 {V["width_m"]} m、高 {V["height_m"]} m。'
        f'车轴 R{R} m。六列矩形 6 × 4.2 m。由 I48 依旧曲线到朝庭，每 {mm(STEP)} mm 以内采一个姿态，共 {len(W.out["hall_poses"])} 姿。'
        '南行反序并转向 180°，重新计算不对称车体。每姿将有向矩形与实障求距，扣去半采样长乘以（1 + 最远角半径 / 转弯半径）的连续误差。'
        '下表用通明殿局部坐标，方位角从东向南为正。采样号从 0 起。车身与屏、门、坪边按净余至少 0.8 m 复核，仪仗按 0.5 m。表中余量均为单侧。',
        tab(['工况','原图控制物','采样号','轴 X, Y, 角度','离散 m','扣差 m','连续下界 m'],hall),
        '旧稿障碍以门垛与扇体的合包矩形为准。本期用实位墙、开扇、柱础、台基、踏道和陈设再验，取同一工况中较小的连续下界。'
        '两坪的表列值是原曲线南行对静态列班区的复核。北行穿堂后直行至横街，阶前单独校核车体外接圆，未安排车上御阶。',
        tab(['动作','单件控制物','按单件 m','采用值 m'],fitted),
        f'南出受礼时，直行到 (0, +19.5) 面南停稳，车体距西坪 {STATUS["parkGap"]:.3f} m。'
        f'原绕屏曲线到同一纵坐标时已经转向，不能直接拼接。另取 S′，四段 R12 反向切弧，侧移 8.4 m，两组弧间直行 {STATUS["middle"]:.6f} m，'
        f'最后 8.8 m 回 I48。全程 {len(STATUS["after"])} 姿，连同两处班列边缘复核。原路线、原受礼点与通行脚本不变。',
        f'按扇厚和轴心对 {STATUS["leaves"]} 片转扇检查从闭合至 90° 的整段保守包络。含端门、南北中门和两庑角门。'
        '止口外角需收弧到铰轴半径以内。移扇收进侧槽，现场建模须保留收扇腔。长槛收榫后沿两条正交直线外移，按两段扫过的完整矩形验墙、阶、柱、闭位和两坪，'
        f'南北两槛最小余量各 {STATUS["南撤槛"]:.3f}、{STATUS["北撤槛"]:.3f} m。',
        f'下列 {len(route_table)} 条路径以半径 0.45 m 的人形圆柱投影作连续胶囊扫掠，计及开位扇和转角端圆。'
        '表值已扣人体半径。相同门态下复用逆向包络。闭朝时内门锁闭，递表终点止于前厅。过值房北奏另验授权门态，东西各余 0.850 m。'
        '器物随人移动、拔兵器与多人拥挤需另试。',
        folded('展开逐路最小余量与障碍编号',tab(['路径','余量 m','控制件','名称'],route_table)),
        '### 归牧、发兵与上山',
        f'回监路线从 I17 沿北垣西行，交 I42 后过虎贲、下台东桥、三台、文昌南桥，折北出 I02。'
        '单骑外廓暂取 3.20 × 1.25 m，转角半径 5 m。逐段检查前后切距之和，半对角半径覆盖全部方位。'
        f'最急转角在文昌岔，偏离折线最多 1.4645 m，双向保守边余 {STATUS["horse"][0]:.6f} m。'
        '营舍出檐及换缰架按实廓让开通行带。此结果限定单列，不推及散群。',
        f'I42 中心 (600, −648, 0)。等候横石沿四臂各退 12 m，按人马中心定位。'
        f'先放东西牧马，南列距马带 {STATUS["phase"][0]:.3f} m。换相后放南北军列，东马距军列带 {STATUS["phase"][1]:.3f} m。'
        '若同到先停后放。朝廷部队由北门来，雷府急令并入军列时段。六列在 6 m 支线每侧余 0.900 m。'
        '坡度和坡折点查[分段表](#ports)。',
        '### 汛限和拆桥',
        '文昌南桥与下台东桥先验槽心，再按整块 9 m 宽桥板取来水直槽的最远投影，计算上游汛位增量。'
        '两端支座各占 0.4 m。西引渠在桥下换向，按上、下游法向半宽分别展开，不能用九米渠宽直接当所需跨径。',
        tab(['桥','桥面 Z','梁底 Z','汛面 Z','槽心净空 m','全板净空下界 m','扣支座最少余 m'],wh),
        f'通航船取 10 × 3.4 m，水面上高 3.2 m，吃水 1.2 m。W1 主槽每个节点按半对角圆包住船体任意转角，'
        f'仅计天然槽岸的最少边余 {STATUS["bank"]:.3f} m，常水最小船底余深 {STATUS["draft"]:.3f} m。桥下另按 8 m 直航带控制，'
        '船心横漂上限 2.3 m，顶余至少 0.5 m，底余至少 0.6 m，侧余至少 1 m。桥下先归直，禁止在孔内掉头。',
        '北埠栈桥从 (−360, +4) 向南接 I12，20 × 8 m，路面 0，交接净高 6.5 m。按栈桥四边对 W1 全部本区航段求最近点。'
        f'最不利为东北角 (−356, +4) 到 TURN 至 PIER 中心线的垂足 ({STATUS["pier"][2][0]:.6f}, {STATUS["pier"][2][1]:.6f})。'
        f'扣船体全向半径 {STATUS["pier"][1]:.6f} m 后仍余 {STATUS["pier"][4]:.6f} m。只验过船，靠泊装卸另验。栈桥以总控 BERTH 路段放样，不增地标。',
        '天津常水 −1.800，汛水 −1.400，升程 0.400，16 m 铰板最大坡 2.5%。合桥车行净宽 8 m。'
        '两岸横闸在 Y ±43.4，北闸轴 +0.020、南闸轴 0。升闸封路，沉板 1260 收平。槽深 1400，底余 140，厚向单边余 40。'
        '闸槽到接板净隔 260，北闸在阶脚转台的南侧，不能绕闸上板。卸桥时陆、水两路均禁行，'
        '先拖 04，后拖 06，最后拖 05。各段先向东再向岸，中心终点依次为 (16, −18)、(16, 18)、(28, 18)。'
        f'对 9 × 6 m 刚体逐次平移的整段矩形查干涉，反序归位再核九段拼齐。净口 {limit[0]:.3f} m，航带至最近留排 {STATUS["dock"][1]:.3f} m。'
        '仅在收索清口后放船。牵引张力、风浪、浮力稳定与升降机构动力学未模拟。',
        f'朝天桥面控制折点 (Y, Z) m 为 {", ".join("("+joinxyz(x,", ")+")" for x in CT["profile_yz_m"])}。'
        '拱腹 §z = 2 − y² / 144§，适用范围为 −24 ≤ y ≤ 24。'
        f'按各段端点及导数相等处检索，最薄 {W.out["bridge"]["stone"]*1000:.1f} mm，在 y = ±1.44 m。'
        '用分段路面和负形航孔建碰撞，拱下不得放实心外包盒。船位扫到航带边缘时，控制点在 y = ±4，拱腹 +1.888889 m。',
        tab(['朝天工况','水面 Z m','净空 m','船顶余 m','船底余 m'],[
            [t,num(w),*(f'{val:.6f}' for val in STATUS[k][1:])] for t,w,k in
            [('常水',W.z('CT'),'normal'),('汛水',W.nodes['CT']['flood_m'],'flood')]]),
        f'天津、朝天分别扣两侧护栏，车身单侧余 {W.out["bridge"]["floating"]:.3f}、{W.out["bridge"]["car"]:.3f} m。'
        '两桥取直通双向，反向交换车头车尾，并验六列。桥面、三台道各坡段按最大坡率与车体最长悬伸相乘，'
        f'高度差上界 {STATUS["pitch"]:.3f} m，小于俯仰预留 0.450 m。通明殿和端门为平穿，平直车顶余 1.200、1.800 m。',
        '### 物件、相机与楼层',
        f'以整数毫米比对物件的世界坐标和旋转后平面界。对同父件中涉及陈设、旋转门、移扇、开扇或踏步的 {STATUS["pairs"]:,} 对三维盒做相交筛查。'
        '相切允许，承插构件、铺装、廊下组、承重台与屋面分层处理。此项不声明全世界任意构件之间都无相交。'
        '门洞按墙段断开，带窗槛墙在窗下，过梁在净高以上。阶梯盒先扣台沿再铺踏步，桥、天然台地、斜垣、挑空和圆台按图裁形。',
        f'另验 {STATUS["stones"][0]} 块殿内外班石上方 2.2 m 的投影。西铜鹤曾遮住第二块内五诸侯班石，整列西退 1.5 m 后，'
        f'离固定实体最少 {STATUS["stones"][1]:.3f} m。雷府每块点卯碑前按半径 0.45 m 单人站位复核，均留在迎令带外。',
        f'以视点 1.600 m、梁高 6 m 算入檐预触距离。俯角 35°、45°、60° 分别为 {joinxyz(STATUS["camera"],"、")} m。'
        f'可连续放入凌霄殿、雷府四周廊内的中心线通带分别宽 {STATUS["LINGwalk"]:.3f}、{STATUS["LEIwalk"]:.3f} m。'
        '屋面组 RoofShadow 淡出保影，檐下 200 mm 处分切。墙顶补实，VisionBlocker 保持闭门视线。'
        '局部 Cutout 只调遮挡表现。望楼上层实板和南接板用 FloorMask，楼梯井留空。Solid 不撤承重面，Open 供开放坪地和齐地标识。'
        '近景、跨层、最远拉镜下的阴影与封边留待 UE5 验证。',
        f'### 负向校准 · {len(TESTS)} 项',
        '每项在本次有效模型的内存副本或独立试算参数上执行。只接受预期错误码。若意外通过或因其他原因失败，脚本以错误退出。'
        '改动门扇、障碍、路线、水位、坡折、尺度或父点后重跑全表。',
        tab(['序','破坏动作','预期及实得错误','结果'],[[str(i),name,key,'已拒绝'] for i,(name,key) in enumerate(TESTS.items(),1)])
    ]


def audit_doc(receipt,counts):
    review=[
        mark('result'),'## 验收与重查',
        '### 复验命令',
        '从仓库根目录执行。默认生成器在有 Edge 的电脑上实际渲染，再回读图、清册与手册。§--check§ 只比对已有输出，'
        '§--check --edge§ 另做现场渲染。只用 Python 标准库和总控模块。浏览器用户目录、测试页和临时截图由 TemporaryDirectory 回收。',
        '§§§powershell\npython 技术参考/天宫施工图_TG-B.py\n'
        'python 技术参考/天宫总控校验.py --check --objects 技术参考/天宫施工物件清册_TG-B.json\n'
        'python 技术参考/天宫施工图_TG-B.py --check --edge\n'
        'python 技术参考/天宫总控校验.py --check --edge --objects 技术参考/天宫施工物件清册_TG-B.json\n§§§',
        'XML 逐图核对物理毫米纸幅、viewBox、图名、父点、交接面、标号和本图每件轮廓。'
        'Edge 在字体就绪后逐字框量取，核画布与分图框、全部文本两两相交及字框穿线。线宽计入，椭圆离散另加弦高补偿。'
        '实测还检查空文字和图元越框。五个计数依次为 clips、overlaps、lines、empty、geometry。下列浏览器记录逐图绑定 SVG 内容摘要。'
    ]
    if receipt:
        version=receipt[CODE[0]]['edge'].split('.')[0]
        review.append(f'**修后通过 · Microsoft Edge {version}**。本批 {sum(r["texts"] for r in receipt.values()):,} 个文本框，'
                      f'{sum(r["segments"] for r in receipt.values()):,} 条受检线段，五项均为零。'
                      '已修正班石站位、文书库长面投影、雷府阶脚转身带、角门标注和藏槛位置。图件改变后旧记录失效。')
        review.append(tab(['图号','原幅像素','文字','线段','裁切','字叠','压线','空字','越框','SHA-256 前十二位'],
                          [[k,f'{r["width"]} × {r["height"]}',r['texts'],r['segments'],
                            *(r[a] for a in PNG_RESULT[4:]),r['sha256'][:12]] for k,r in receipt.items()]))
        review.append('<!-- TG-B-EDGE '+json.dumps(receipt,ensure_ascii=False,separators=(',',':'))+' -->')
    else:
        review.append('**暂缓图面验收。** 本次没有可匹配的浏览器实测，需在装有 Edge 的电脑上运行生成器加 §--edge§。')
    review += [
        '### 单人自审与抽查',
        '基线为 Git §cd11f3836d694f1dd6826770460171295903916a§ 及共用工作区的 TG-1.0 总控。'
        '本轮按坐标、门禁、行走和通航验收。原有主文与人物名录、历史 SVG 按排程留在阶段 3 联编。'
        '手册的现行图组仅含 TG-B 五图。总控、旧图与邻区图只核对地理关系，不改写。'
        '旧图未收录新雷府，旧图上表现为星数或符号的内容不据以增设星点。',
        tab(['范围','核对结果及采用决定','重查时机'],[
            ['A · 原硬尺','端门、穿堂、屏与坪线保留。双扇和落闩按两种门态测试。','扇厚、门轴、槛槽或障碍变化'],
            ['B · 受礼出驾','旧曲线不能同时经过停位。加一条受礼后专用曲线 S′，保留常行线。代价是多维护一条路径。','换车长、半径、停位或班列'],
            ['B · 北路分流','四向中心等候标分时。共口同过会相交，分时会多一次等待。','扩大马群、增兵或延长列队'],
            ['B · 雷府两厢','司房前墙后退 1 m，保后墙与案位。内深减少 1 m，阶脚到墙留 2 m。','增加临时卷柜或调整门槛'],
            ['A · 门距','两太阴门扇厚向垣内收至外脸齐轴。东扇骑轴会占去 90 mm，门楼与基点不动。','改扇厚、收扇方向或门墩'],
            ['A · 班石','西侧五石整列西移 1.5 m，保留班次，移开铜鹤足下的站位。','移动铜鹤、柱础或更改班次'],
            ['B · 阶脚','明堂阶前补铺 48 × 4 m，横带南移让开踏步。保留原阶和路口，代价是增加铺地。','横街或明堂南阶改线'],
            ['B · 引见','东庑核帖与入庭唱班用两处落位，增一块齐地班石。','东庑柱列、官班顺序变化'],
            ['B · 桥务','三段各有临泊位，按先封后移安排。桥断时车船不能同时通过。','船型、锚索、汛位或调度变化']]),
        '**已确定需求** 包括两处不立星点、两太阳门封墙、钟鼓与四师分翼、三台道过虎贲、北斗独支、院界及全部接面。'
        '**暂定假设** 包括 0.9 m 人行外廓、单骑尺寸与 R5、发兵步队 3 m、开桥移泊顺序、屋面分切与局部院内构造。'
        '**待用构想** 为门闩、木槛与桥务的状态提示。仅留触发条件，未写任务结果、台词或灵通规则。',
        '### 必要实玩点',
        tab(['前情','实际操作','可观察结果'],[
            ['闭朝，外客到达','从两掖试角门，再转前厅。切到天师从值房北出。','角门和中门均不能绕过。前厅可达，获准传奏者能从北阶进庭。'],
            ['班列已就位，撤槛开门','双向驶过内屏，再自朝庭出驾停在 y +19.5 后继续南行。','无碰扇、压班或木槛残留碰撞。无需原地掉头。'],
            ['牧马归监，雷府同时发兵','在 I42 换相，沿独支上坡入校场，再回访。','横石前有候行空间。军列不借轮牧东路上山。'],
            ['天津通车后进入汛期','封闸、拖出三段、清索，船贴航带边缘过朝天，反序归桥。','开闭互锁，移泊区不挡船，汛水不撞拱，恢复后车能通行。'],
            ['镜头低俯角进入室内','由月台进殿、穿雷府主廊、上望楼并绕灵台外缘。','屋面淡出留影，墙头完整。楼梯井无假地板，闭门后不提前看进他室。']]),
        '### 资料、旧图与联查',
        '设计依据为[天宫布局与星官](天宫布局与星官.md)、[钟山天庭人物册](../人物设定/03_钟山天庭.md)、'
        '[人物与生态](../跨阶段设计记录/全图人物与生态.md)、[通明殿跨阶段记录](../跨阶段设计记录/天庭/通明殿.md)。'
        '图纸与动作按[总控校验](../技术参考/天宫总控校验.py)对接。[翠云宫施工手册](../幽冥舆图/翠云宫建筑施工说明与物件清册.md)只用于交付精度参照。',
        '史料与改编边界见[通明殿选址](../考据资料/通明殿星官与选址考据.md)、[四大天师](../考据资料/四大天师古籍考据.md)、'
        '[四御、五帝与北斗](../考据资料/天庭四御五帝与北斗星官考据.md)及[雷府选址](../考据资料/九天应元府与财部正署星官选址考据.md)。'
        '柱距、收槛槽、梁道铺石、点卯排布、门禁施工和桥体尺寸均为项目设计。',
        '本轮更新 TG-B-001 至 TG-B-005。各级对照图为[钟山天庭总图](钟山天庭总图.svg)、[总控图](天宫UE5总控与坐标分区图.svg)、'
        '[太微朝堂旧图](太微垣朝堂图.svg)、[三台旧剖面](三台地势剖面图.svg)、[通明殿旧图](通明殿布局详图.svg)。'
        '相邻路线与水口联查[紫微内宫](紫微垣内宫图.svg)、[西北天门与瑶池](西北天门与瑶池图.svg)、[天市](天市垣坊市图.svg)、'
        '[平邪山](平邪山区域地形图.svg)、[束木山](束木山区域地形图.svg)。以上各图留原，阶段 3 主文收录和邻区单体合图另验。',
        '本区另对照同批邻图上的 16 处跨区交接。TG-A-001、004 核御道、膳道与 H07。TG-C-001 核沿河西折、街段、栈桥及 I13。'
        'TG-D-001、004 核文昌和 H05 阁道下水路。TG-E-001 核客道和 H02、H04。TG-F-001 核津路与朝天道，TG-F-004 核轮牧和 H03。'
        '接口基准仍取总控两端记录。邻区若改图，沿 TG-B-001 分图 19 回查，不自动继承邻区的候选改动。'
    ]
    return review


def bill(items):
    blocks=[mark('objects'),'## 单件清册',
        f'共 {len(items)} 件，按图号和父点分组。全部为 TG-B、§{LEVEL}§、PAL。每行给出单一放样件、可动组件或代理。'
        '同一可动件在不同开闭状态复用原 ID。门洞组合用双扇一体框，端门与通明殿中门单扇另列。档架逐段、庐与营按栋号逐件登记。',
        '定位取底面中心。局部 XYZ 用 m，世界 XYZ 用 cm，本体长宽高均为未旋转的整数 mm，Yaw 为从 +X 朝 +Y 的度数，只施加一次。'
        '逐轴换算为 §10 × world_cm = 10 × building.world_cm + 1000 × local_m§。例如桥板贴顶放样时须用底面 Z 加厚度取路面。'
        '实物辨形见 SVG 的同号轮廓和构造说明。完整机器表见[单件 JSON](../技术参考/天宫施工物件清册_TG-B.json)。',
        ' · '.join(f'[{code}](#items{i})' for i,code in enumerate(CODE,1))]
    for n,k in enumerate(CODE,1):
        group=[p for p in items if p.row['sheet']==k]
        blocks.extend([mark(f'items{n}'),f'### {k} · {len(group)} 件',
                       f'[查看本图](#fig{n}) · [回清册目录](#objects)'])
        for parent in dict.fromkeys(p.b for p in group):
            entries=[p.row for p in group if p.b==parent]
            rows=[]
            for row in entries:
                rows.append([row['id'],row['name'],joinxyz(row['local_m'],', '),joinxyz(row['world_cm'],', '),
                             joinxyz(row['size_mm'],' × '),row['yaw_deg'],row['material_group'],row['fade_group'],
                             row['camera_rule'],row['note']])
            blocks.append(folded(f'B_{parent}　{B[parent]["name"]}　{len(entries)} 件',
                tab(['ID','单件','局部 m','世界 cm','长 × 宽 × 高 mm','Yaw °','材质','分组','相机','施工注记'],rows)))
    blocks.append('[回到放样接面](#ports) · [回到验收记录](#result)')
    return blocks


def manual(items,obj,counts,receipt):
    paragraphs=front_matter(items,obj,counts,receipt)
    paragraphs+=region_doc()+ling_doc()+tong_doc()+rear_doc()+lei_doc()
    paragraphs+=parent_doc()+port_doc()+check_doc(items)+audit_doc(receipt,counts)+bill(items)
    return '\n\n'.join(paragraphs).replace('§',chr(96))+'\n'


MD_LINK=re.compile(r'(!?)\[([^\]\n]+)\]\(([^()\n]+)\)')


def check_manual(doc,items,graphics):
    ids=re.findall(r'<a id="([\w-]+)"></a>',doc)
    require(len(ids)==len(set(ids)),'ANCHORS',ids)
    images=[]
    total=0
    for indicator,label,link in MD_LINK.findall(doc):
        total+=1
        if link.startswith('#'):
            require(link[1:] in ids,'BROKEN_ANCHOR',link)
            continue
        file=(BOOK.parent/link).resolve()
        require(ROOT in file.parents and file.is_file() and file.stat().st_size>0,'BROKEN_LINK',link)
        if indicator:
            k=file.stem
            images.append(k)
            require(k in graphics and file.parent==ATLAS and file.read_text('utf-8-sig')==graphics[k] and
                    ET.fromstring(graphics[k]).find(XML_NS+'title').text==label and
                    '\n## '+label+'\n' in doc,'FIG_LINK',link)
    require(images==CODE and doc.count('![')==len(CODE),'FIGURES',images)
    require(doc.count('<details>')==doc.count('</details>')==doc.count('<summary>'),'FOLDS','手册')
    # 回读 Markdown 的十列，按章恢复公共字段。完整比较每一项，不用总数代替。
    parent=code=None
    body=doc.split(mark('objects'))[-1]
    parsed={}
    for line in body.splitlines():
        if line.startswith('### TG-B-'):
            code=line.split()[1]
        elif line.startswith('<summary>B_'):
            parent=line[9:].split()[0]
        elif line.startswith('| TG-B-'):
            fields=[html.unescape(t.strip()) for t in line[1:-1].split('|')]
            require(len(fields)==10,'BILL_CELLS',line)
            k,name,loc,world,dims,yaw,material,group,camera,note=fields
            require(k not in parsed,'BILL_DUPLICATE',k)
            parsed[k]=dict(id=k,name=name,local_m=list(map(float,loc.split(','))),world_cm=list(map(float,world.split(','))),
                size_mm=list(map(int,dims.split('×'))),yaw_deg=float(yaw),material_group=material,fade_group=group,
                camera_rule=camera,note=note,sheet=code,building=parent,zone=ZONE,sublevel=LEVEL,arch_style='PAL')
    require(set(parsed)=={p.id for p in items},'BILL_MISSING',len(parsed))
    for p in items:
        require(parsed[p.id]==p.row, 'BILL_DRIFT',(p.id,parsed[p.id],p.row))
    return total


def manual_html(doc):
    """标准库实现本册实际使用的 Markdown 子集，把本地链接按手册所在目录解析。"""
    def inline(s):
        safe=html.escape(html.unescape(s))
        def substitute(m):
            prefix,title,link=m.groups()
            if prefix:
                return '<img loading="eager" src="'+link+'" alt="'+title+'">'
            return '<a href="'+link+'">'+title+'</a>'
        safe=MD_LINK.sub(substitute,safe)
        safe=re.sub(chr(96)+r'([^'+chr(96)+']+)'+chr(96),r'<code>\1</code>',safe)
        return re.sub(r'\*\*(.+?)\*\*',r'<strong>\1</strong>',safe)
    content=['<base href="'+BOOK.parent.as_uri()+'/">',"""<style>
      html{font:16px/1.7 "Microsoft YaHei",sans-serif;color:#153744;background:#fafaf7}
      main{box-sizing:border-box;max-width:1510px;margin:auto;padding:32px;background:white}
      img{display:block;width:100%;height:auto} a{color:#166762}
      h1,h2{line-height:1.35}h2{border-bottom:2px solid #aa5835;padding-bottom:12px}
      table{border-spacing:0;width:100%;font-size:13px;table-layout:auto}
      td,th{padding:6px;overflow-wrap:anywhere;vertical-align:top;text-align:left}
      th{background:#254f4e;color:white} tr:nth-child(even){background:#e7efec}
      details{padding:9px 0}summary{color:#a43c2a;font-weight:bold}
      code,pre{overflow-wrap:anywhere;white-space:pre-wrap}
      </style><main>"""]
    table=fence=False
    for line in doc.splitlines()+['']:
        if table and not line.startswith('|'):
            table=False
            content.append('</table>')
        if line.startswith(chr(96)*3):
            content.append('</pre>' if fence else '<pre>')
            fence=not fence
        elif fence:
            content.append(html.escape(line))
        elif not line or line.startswith('<!--'):
            continue
        elif line.startswith('|'):
            cells=[t.strip() for t in line[1:-1].split('|')]
            if all(t=='---' for t in cells):
                continue
            tag='td' if table else 'th'
            if not table:
                content.append('<table>')
                table=True
            content.append('<tr>'+''.join(f'<{tag}>{inline(s)}</{tag}>' for s in cells)+'</tr>')
        elif line.startswith('#'):
            header,txt=line.split(' ',1)
            content.append(f'<h{len(header)}>{inline(txt)}</h{len(header)}>')
        elif line.startswith(('<details>','<summary>','</details>','<a id=')):
            content.append(line.replace('<details>','<details open>'))
        else:
            content.append('<p>'+inline(line)+'</p>')
    require(not table and not fence,'MD_END','手册表格或命令块未闭合')
    return '\n'.join(content+['</main>'])


BOOK_JS=r"""
<script>
window.addEventListener('load',async()=>{
 await document.fonts.ready;
 const imageList=[...document.images].map(im=>{
  const r=im.getBoundingClientRect();
  const heading=[...document.querySelectorAll('h2')].filter(h=>h.compareDocumentPosition(im)&4).at(-1);
  return [im.alt,im.complete,im.naturalWidth,im.naturalHeight,r.width,r.height,heading?.textContent];
 });
 const rows=[...document.querySelectorAll('details tr')].filter(
   t=>/^TG-B-[A-Z0-9_]+-\d{4,}$/.test(t.cells[0].textContent));
 const bad=rows.filter(t=>t.cells.length!==10 || t.getBoundingClientRect().height<1);
 const data={ua:navigator.userAgent,fonts:document.fonts.status,images:imageList,
  links:document.querySelectorAll('a[href]').length,rows:rows.length,bad:bad.length,
  headings:document.querySelectorAll('h2').length,overflow:Math.max(0,document.body.scrollWidth-window.innerWidth)};
 const out=document.createElement('pre');out.id='qa';out.textContent=JSON.stringify(data);
 document.body.replaceChildren(out);
});
</script>"""


def edge_manual(doc,items,links):
    with tempfile.TemporaryDirectory(prefix='K8-TG-B-book-') as directory:
        folder=Path(directory)
        result=measure(folder,'manual',manual_html(doc)+BOOK_JS,1600,1180)
        require(result['rows']==len(items) and result['links']+len(CODE)==links and result['overflow']==result['bad']==0,
                'BOOK_QA',result)
        require(len(result['images'])==5,'BOOK_COUNT',result)
        for n,(name,loaded,x,y,w,h,heading) in enumerate(result['images'],1):
            require(name==heading==CODE[n-1]+' '+SHEETS[n] and loaded and min(x,y,w,h)>0 and
                    abs((x/y)-(w/h))<.001,'BOOK_IMAGE',(n,name,heading,x,y,w,h))
    require(not folder.exists(),'BOOK_TEMP',folder)
    print('PASS Edge 手册 5/5 嵌图可见，图题一致，展开',result['rows'],'条明细，丢行=0，横向溢出=0',flush=True)


def edge_controls():
    # 独立小样验探测器能抓到越界、重字及压线，不向图册写入测试文字。
    sample=('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100" width="100mm" height="100mm">'
            '<g data-panel="0 0 100 100" id="probe"><text x="-4" y="20">出界</text>'
            '<text x="10" y="68">重字</text><text x="10" y="68">重字</text>'
            '<polyline points="10,60 90,60" stroke="#555"/></g></svg>')
    with tempfile.TemporaryDirectory(prefix='K8-TG-B-probe-') as tmp:
        r=measure(Path(tmp),'probe',sample+'<script>'+QA_JS+'</script>',600,500)
        require(r['clips']==1 and r['overlaps']==1 and r['lines']==2,'QA_PROBE',r)
    print('PASS Edge 负样本命中裁切 1、字叠 1、压线 2',flush=True)


def main():
    # Windows 重定向时可能回落到 GBK，统一日志输出，避免几何符号令已通过的校验异常退出。
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, 'reconfigure'):
            stream.reconfigure(encoding='utf-8', errors='replace')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='只读，逐项比对清册、图纸、手册')
    checks=parser.add_mutually_exclusive_group()
    checks.add_argument('--edge',action='store_true',help='强制本机 Microsoft Edge 实测全幅 PNG、DOM 与手册')
    checks.add_argument('--no-edge',action='store_true',help='只做 Python 数值、XML 和链接回读。图有变化则原渲染记录失效')
    args=parser.parse_args()
    now=args.edge
    if not (args.check or args.no_edge or now):
        try:
            ctl.edge_path()
            now=True
        except FileNotFoundError:
            print('未检测到本机 Edge，本次执行几何与文本校验。')
    items,obj,graphics,counts=generate_model()
    if args.check:
        require(ATLAS.is_dir() and BOOK.is_file() and LISTING.is_file(),'MISSING','先运行生成器')
    else:
        ATLAS.mkdir(exist_ok=True)
    if now:
        edge_controls()
        receipt=edge_qa(graphics,counts)
    else:
        receipt=read_receipt(graphics,counts)
    validate_receipt(receipt,graphics,counts)
    if not now:
        print('本次未启动 Edge。'+('既有验收记录与五图摘要一致。' if receipt else '暂无匹配的验收记录。'))
    for k,svg in graphics.items():
        write_checked(ATLAS/(k+'.svg'),svg,args.check)
    write_checked(LISTING,obj,args.check)
    require(set(path.name for path in ATLAS.glob('*.svg'))=={q+'.svg' for q in CODE},'ATLAS_DIR','当前图组限五图')
    check_catalog(json.loads(LISTING.read_text(encoding='utf-8-sig'),object_pairs_hook=ctl.unique))
    doc=manual(items,obj,counts,receipt)
    links=check_manual(doc,items,graphics)
    if now:
        edge_manual(doc,items,links)
    write_checked(BOOK,doc,args.check)
    require(links==check_manual(BOOK.read_text(encoding='utf-8-sig'),items,graphics),'LINKS','回读')
    print('PASS 手册',links,'个链接及嵌图，断链=0。清册回读',len(items),'件，Markdown 与 JSON 逐字段一致。')
    print('PASS TG-B 五图同源，无漂移。' if args.check else 'PASS TG-B 生成及回读完成。')


if __name__=='__main__':
    main()
