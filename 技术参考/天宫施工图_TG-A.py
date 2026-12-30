"""K8 · 天宫 TG-A ｜ 紫微宫与内湖，阶段二。Python 3.10+，只用标准库。

python 技术参考/天宫施工图_TG-A.py                校验后重建图、表、手册
python 技术参考/天宫施工图_TG-A.py --check --edge   只读比对，另作 Edge 实测
所有施工坐标来自同一个契约。world_cm 是底面中心。楼板及桥另按面标高回算。
图元在纸面毫米坐标下直接构造。四图由同一套实体外廓、台阶、断面生成。
"""
from __future__ import annotations

import argparse
import collections
import copy
import hashlib
import html
import json
import math
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from decimal import Decimal
from itertools import pairwise, combinations
from math import cos, sin, pi, hypot, radians

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "技术参考/天宫UE5放样坐标.json"
OUT = ROOT / "天宫舆图/TG-A"
MANUAL = OUT.parent / "TG-A建筑施工说明与物件清册.md"
INVENTORY = SOURCE.with_name("天宫施工物件清册_TG-A.json")
ZONE = "TG-A"
LEVEL = "L_TG_ZiWei"
PORT_IDS = ("I01", "I04", "I05", "I56", "H06", "H07")
EPS = 1e-8


class Fault(AssertionError):
    def __init__(self, code, context):
        self.code = code
        super().__init__(f"{code}  {context}")


def need(condition, code, context=""):
    if not condition:
        raise Fault(code, context)


def unique(pairs):
    d = {}
    for k, v in pairs:
        need(k not in d, "DUPLICATE_KEY", k)
        d[k] = v
    return d


def quant(x, unit=1000):
    """拒绝多余小数，不用容差吞掉 1 mm。"""
    v = Decimal(str(x)) * unit
    need(v.is_finite() and v == int(v), "PRECISION", x)
    return int(v)


def scalar(i, unit):
    return i // unit if i % unit == 0 else i / unit


def fmt(x, digits=3):
    return f"{x:.{digits}f}".rstrip("0").rstrip(".") if digits else str(round(x))


def cat(p, sep=", "):
    return sep.join(fmt(v) for v in p)


def mix(a, b, t):
    return tuple(i + (j - i) * t for i, j in zip(a, b))


def distance(a, b):
    return hypot(b[0] - a[0], b[1] - a[1])


def ring(p):
    return pairwise([*p, p[0]])


def box(x, y, w, h):
    return x - w/2, y - h/2, x + w/2, y + h/2


def corners(b):
    x, y, u, v = b
    return [(x, y), (u, y), (u, v), (x, v)]


def bounds(points):
    xs, ys = zip(*(p[:2] for p in points))
    return min(xs), min(ys), max(xs), max(ys)


def pad(b, a):
    return b[0]-a, b[1]-a, b[2]+a, b[3]+a


def inside(a, b):
    return all(a[i] >= b[i]-EPS and a[i+2] <= b[i+2]+EPS for i in (0, 1))


def overlap(a, b, gap=0):
    return all(a[i] < b[i+2]+gap-EPS and b[i] < a[i+2]+gap-EPS for i in (0, 1))


def clip(a, b, rect):
    """线段与闭矩形的参数交集，也用于三维视线的逐段检查。"""
    lo, hi = 0, 1
    for i in (0, 1):
        d = b[i] - a[i]
        if abs(d) < EPS:
            if a[i] < rect[i]-EPS or a[i] > rect[i+2]+EPS:
                return None
        else:
            u, v = [(rect[i+j]-a[i])/d for j in (0, 2)]
            lo, hi = max(lo, min(u, v)), min(hi, max(u, v))
            if hi < lo-EPS:
                return None
    return lo, hi


def convex_clear(p, q, gap=0):
    """凸外廓分离轴。gap > 0 时为保守轴向间距。"""
    for a, b in list(ring(p)) + list(ring(q)):
        nx, ny = b[1]-a[1], a[0]-b[0]
        if abs(nx)+abs(ny) < EPS:
            continue
        x = [u*nx + v*ny for u, v in p]
        y = [u*nx + v*ny for u, v in q]
        if max(min(x)-max(y), min(y)-max(x)) >= gap*hypot(nx, ny)-EPS:
            return True
    return False


def corridor(a, b, w):
    n = distance(a, b)
    dx, dy = (a[1]-b[1])*w/2/n, (b[0]-a[0])*w/2/n
    return [(p[0]+s*dx, p[1]+s*dy) for p, s in ((a,-1),(b,-1),(b,1),(a,1))]


def ellipse(x, y, w, h, n=32):
    return [(x+w*.5*cos(i*2*pi/n), y+h*.5*sin(i*2*pi/n)) for i in range(n)]


RAW = SOURCE.read_text(encoding="utf-8-sig")
DIGEST = hashlib.sha256(RAW.encode()).hexdigest()
C = json.loads(RAW, object_pairs_hook=unique)
LM = {k: v for k, v in C["landmarks"].items() if v["zone"] == ZONE}
PORT = {k: v for k, v in C["cross_zone_interfaces"].items()
        if any(e["sublevel"] == LEVEL for e in v["ends"])}
W2 = C["water_systems"]["W2"]
WET = {k: v for group in C["water_systems"].values() for k, v in group["nodes"].items()}
POINT = dict(C["control_points"])
POINT.update({k: [quant(x, 10)/1000 for x in v["world_cm"]] for k, v in C["landmarks"].items()})
POINT.update({k: v["world_m"] for k, v in C["cross_zone_interfaces"].items()})
POINT.update({k: v["world_m"] for k, v in WET.items() if "world_m" in v})
ROAD = C["routes"]
VEH = C["vehicle"]
TILE = C["sublevels"][LEVEL]["rects_xy_m"][0]
PAPER_IDS = tuple(f"TG-A-{i:03}" for i in range(1, 5))
WEST = [f"A_W{i}" for i in range(1, 8)]
EAST = [f"A_E{i}" for i in range(1, 9)]
NORTH = ["A_HOME", "A_FIVE", "A_FU", "A_JIA"]
MIDDLE = ["A_GARDEN", "A_NV", "A_ZHU", "A_ARMY", "A_PILLAR", "A_BR"]
SOUTH = ["A_GATE", "A_SHU", "A_LAW", "A_YIN", "A_BED", "A_IN", "A_CHEF", "A_GAL"]
SHEET = {k: i for i, keys in enumerate([WEST+EAST, NORTH, MIDDLE, SOUTH], 1) for k in keys}
need(len(LM) == 33 and set(SHEET) == set(LM), "LANDMARK", list(LM))
need(set(PORT) == set(PORT_IDS) and TILE == [-280, -900, 240, -340], "TILE_PORT", PORT.keys())
need(C["zones"][ZONE]["arch_style"] == "PAL" and C["architecture"]["PAL"]["clear_m"] == [5, 6], "PAL")
need(all(ROOT / C["zones"][ZONE][a] == b for a, b in
         (("objects", INVENTORY), ("manual", MANUAL), ("svg_dir", OUT), ("script", Path(__file__).resolve()))), "SCOPE")


def pt(k):
    return tuple(POINT[k] if isinstance(k, str) else k)


def env(k):
    return box(*pt(k)[:2], *LM[k]["size_m"][:2])


def path(k):
    return [pt(a) for a in ROAD[k]["points"]]


KING = path("KING")[ROAD["KING"]["points"].index("I01"):]
IMP = path("IMPERIAL")
AXIS = KING + IMP[2:5]
CHEF = path("KITCHEN")[:-1]
GAL = path("GALLERY")[:2]
STOP = path("A_STOP")[1:]
FLOW = W2["reaches"]["IN"]["path"]+W2["reaches"]["OUT"]["path"][1:]
STATIONS = FLOW[FLOW.index("H06"):FLOW.index("H07")+1]
POOL = [tuple(p) for p in W2["pool_xy_m"]]
BRX, BRY, BRZ = pt("A_BR")
BRW, BRL, BRT = LM["A_BR"]["size_m"]
GATE_W, GATE_H = C["chariot_controls"]["KING"]["gates"][0][1:]


@dataclass
class Piece:
    row: dict
    shape: str
    xy: list
    block: str
    label: str = ""

    @property
    def id(self):
        return self.row["id"]

    @property
    def key(self):
        return self.row["building"]

    @property
    def z(self):
        return self.row["world_cm"][2]/100

    @property
    def top(self):
        return self.z+self.row["size_mm"][2]/1000

    @property
    def rect(self):
        return bounds(self.xy)

    @property
    def pos(self):
        return tuple(u/100 for u in self.row["world_cm"])


PIECES = []
BY_KEY = collections.defaultdict(list)
BY_BLOCK = collections.defaultdict(list)
MATERIAL = {
    "wood": "PAL_榆木朱漆", "base": "PAL_青石錾面", "jade": "PAL_白玉浅刻",
    "dark": "PAL_乌木螺钿", "tile": "PAL_青灰筒瓦铜脊", "gilt": "PAL_鎏金青铜",
    "stove": "PAL_耐火砖黑铁", "silk": "PAL_绢本竹木", "water": "PAL_水磨石",
    "stone": "PAL_夯土包砖", "soil": "PAL_湖石苔土", "lac": "PAL_朱漆描金",
}


def add(key, name, xyz, size, shape, note, mat="wood", cam="Cutout", group="PROPS",
        *, yaw=0, block="", label="", polygon=None, sheet=None):
    """所有调用均给世界米。图纸和单件共用同一几何对象。"""
    base = LM[key]
    world = [quant(round(v, 6)) for v in xyz]
    dims = [quant(round(v, 6)) for v in size]
    local = [v-quant(q, 10) for v, q in zip(world, base["world_cm"])]
    block = block or key
    subgroup = "" if key == block else "_"+block[len(key)+1:]
    row = dict(id=f"TG-A-{key[2:]}-{len(BY_KEY[key])+1:04}", name=name,
               zone=ZONE, sheet=PAPER_IDS[(sheet or SHEET[key])-1], sublevel=LEVEL, building=key,
               world_cm=[scalar(i, 10) for i in world], local_m=[scalar(i, 1000) for i in local],
               size_mm=dims, yaw_deg=yaw, fade_group=base["fade_group"]+subgroup+"_01_"+group,
               camera_rule=cam, material_group=MATERIAL[mat], arch_style=base["arch_style"], note=note)
    x, y = (u/1000 for u in world[:2])
    l, w = (u/1000 for u in dims[:2])
    if polygon is None:
        if shape in ("urn", "lamp", "clock", "drum", "tree"):
            poly = ellipse(0, 0, l, w)
        elif shape in ("altar", "dias", "oct", "incense", "basin"):
            e = .19*min(l, w)
            poly = [(-l/2+e,-w/2),(l/2-e,-w/2),(l/2,-w/2+e),(l/2,w/2-e),
                    (l/2-e,w/2),(-l/2+e,w/2),(-l/2,w/2-e),(-l/2,-w/2+e)]
        elif shape == "pier":
            # 圆头石墩以两段半圆接直身，迎、背水端的半径均为 1 m。
            r = w/2
            poly = [(direction*(l/2-r)+r*cos(a*pi/16), r*sin(a*pi/16))
                    for direction,start in ((1,-8),(-1,8)) for a in range(start,start+17)]
        elif shape == "throne":
            poly = [(l*i, w*j) for i,j in [(-.5,-.5),(.5,-.5),(.5,.30),(.34,.30),
                                             (.34,.50),(-.34,.50),(-.34,.30),(-.5,.30)]]
        else:
            poly = corners(box(0, 0, l, w))
        c, s = cos(radians(yaw)), sin(radians(yaw))
        polygon = [(round(x+u*c-v*s, 6), round(y+u*s+v*c, 6)) for u,v in poly]
    obj = Piece(row, shape, polygon, block, label)
    PIECES.append(obj)
    BY_KEY[key].append(obj)
    BY_BLOCK[block].append(obj)
    return obj


# ---------- 门扇按开足时的底面中心落位，柜、案与墙也使用真实外廓 ----------
@dataclass
class Door:
    code: str
    centre: tuple
    normal: tuple
    raw: float
    thick: float
    clear: float
    leaves: list
    rebate: float

    @property
    def net(self):
        return self.raw - 2*self.thick

    @property
    def along(self):
        nx, ny = self.normal
        return abs(ny), abs(nx)

    def leaf(self, side, angle):
        # 两扇的对缝收斜口，使摆动时最远点始终留在各自半圆内。
        nx, ny = self.normal
        ax, ay = self.along
        r = self.raw/2
        c, s = cos(angle), sin(angle)
        def turn(u, v):
            along = side*(r-u*c-v*s)
            away = u*s-v*c
            return (self.centre[0]+ax*along+nx*away, self.centre[1]+ay*along+ny*away)
        return [turn(0, 0), turn(r, 0), turn(r-self.rebate, self.thick), turn(0, self.thick)]

    def sector(self, side):
        # 外包圆弧用切线多边形，弦内误差不漏算薄障碍。
        r = self.raw/2
        points = [self.leaf(side, 0)[0], self.leaf(side, 0)[1]]
        for i in range(90):
            a = radians(i+.5)
            h, p = self.leaf(side, a)[:2]
            points.append(mix(h, p, 1/cos(radians(.5))))
        points.append(self.leaf(side, pi/2)[1])
        return points


DOORS = collections.defaultdict(list)


def door(key, block, code, centre, normal, raw, thick, clear, name):
    d = Door(code, centre, normal, raw, thick, clear, [], math.ceil(thick**2/(raw/2)*1000)/1000)
    for sign, hand in [(-1, "西" if normal[1] else "北"), (1, "东" if normal[1] else "南")]:
        points = d.leaf(sign, pi/2)
        l,t,r,b = bounds(points)
        yaw = {(0,-1):270, (0,1):90, (1,0):0, (-1,0):180}[normal]
        p = add(key, f"{name} {code} {hand}扇", ((l+r)/2,(t+b)/2,centre[2]+.02),
                (raw/2, thick, clear-.04), "leaf",
                f"开足 90°，铰轴 XY {cat(points[0])}，对缝斜收 {quant(d.rebate)} mm。闭合挡视线。",
                "lac", "VisionBlocker", "DOOR", yaw=yaw, block=block, polygon=points, label=code)
        d.leaves.append(p)
    DOORS[block].append(d)
    return d


def symmetry(half):
    return [-v for v in half[::-1]]+list(half)


@dataclass
class Hall:
    key: str
    block: str
    title: str
    centre: tuple
    xs: list
    ys: list
    eave: float
    peak: float
    back: bool
    wide: bool

    @property
    def x(self): return self.centre[0]

    @property
    def y(self): return self.centre[1]

    @property
    def z(self): return self.centre[2]

    @property
    def a(self): return self.xs[-2]

    @property
    def b(self): return self.ys[-2]

    @property
    def l(self): return 2*(self.xs[-1]+self.eave)

    @property
    def w(self): return 2*(self.ys[-1]+self.eave)

    @property
    def clear(self): return LM[self.key].get("clear_m", 5.6)

    @property
    def cap(self): return self.clear-.20

    @property
    def ext(self): return box(self.x, self.y, self.l, self.w)

    @property
    def core(self): return box(self.x, self.y, self.a*2, self.b*2)

    @property
    def aisle(self):
        return min(self.xs[-1]-self.a, self.ys[-1]-self.b)-.42-.24

    @property
    def doors(self): return DOORS[self.block]

    @property
    def items(self): return BY_BLOCK[self.block]

    @property
    def furnishings(self):
        return [p for p in self.items if p.row["fade_group"].endswith("_PROPS")]

    def put(self, name, xyz, size, shape, note, *args, **kwargs):
        pos = [round(a+b, 6) for a,b in zip(self.centre, xyz)]
        return add(self.key, name, pos, size, shape, note, *args, block=self.block, **kwargs)

    def prop(self, name, x, y, l, w, h, shape="desk", mat="dark", z=0, yaw=0, note="", label=""):
        notes = {
            "rack": "隔板分格。正面留取卷位，底脚落地。", "desk": "沿案长边办理交接，短侧让行。",
            "stove": "双釜独立火口，背侧设烟道，正面留添火位。", "lamp": "落地灯，独立于随檐挂灯。",
            "incense": "束腰炉身，接灰盘承托。", "seat": "座前留起身空间。", "urn": "宽肩收口，石座防倾。",
            "screen": "屏心阻视，镜头近侧可局部隐去。", "bed": "侧面登榻，床屏留在本层。",
            "basin": "内凿浅槽，独立收水。", "drum": "铜钉固鼓皮，架脚落石地。"}
        return self.put(name, (x,y,z), (l,w,h), shape, note or notes.get(shape, "按外廓放样，本层独立拾取。"),
                        mat, "Solid" if shape in ("stove","dias","flush","altar","step") else "Cutout",
                        "PROPS", yaw=yaw, label=label)

    def construct(self):
        self.put(self.title+"石台面", (0,0,-.6), (self.l,self.w,.6), "floor",
                 "标高取上皮，贴坡侧设挡墙，台沿禁抠洞。","base","FloorMask","FLOOR")
        self.put(self.title+"歇山屋面", (0,0,self.clear), (self.l,self.w,self.peak-self.clear), "roof",
                 ("中轴 10400 范围抬梁至 6560，侧廊 5600。中央不铺楼板。" if self.wide else "四坡深檐，明间举折。含瓦当和斗栱。切顶转仅投影，中央不铺楼板。"),"tile","RoofShadow","ROOF")
        # 四边檐柱按轴逐柱落位。柱础作为与柱同位一体的构件，三围取柱础外角。
        for j,y in enumerate(self.ys):
            for i,x in enumerate(self.xs, 1):
                if abs(y)!=self.ys[-1] and abs(x)!=self.xs[-1]:
                    continue
                loc = f"{i}{chr(65+j)}"
                self.put(f"{self.title}檐柱 {loc}",(x,y,0),(.84,.84,self.clear),"post",
                         "覆莲方础 840×840×200，上承直径 520 朱柱，柱脚计入净距。","wood","Cutout","POST")
        # 墙厚 480，窗间墙、窗台、过梁独立。门楣抬起让御阶中轴贯通。
        raw, t, clear = (8.4,.2,6.2) if self.wide else (3.6,.12,4.2)
        for s, side in ((1,"南"),(-1,"北")):
            cuts = []
            if s==1 or self.back:
                code = "M1" if s==1 else "M2"
                door(self.key,self.block,code,(self.x,self.y+s*(self.b-.24),self.z),
                     (0,-s),raw,t,clear,self.title)
                cuts.append((-raw/2, raw/2, code))
            for n, sign in enumerate((-1,1), 1 if s==1 else 3):
                cx = sign*(self.xs[len(self.xs)//2]+self.xs[len(self.xs)//2+1])/2
                cuts.append((cx-1.20,cx+1.20,f"C{n}"))
            last = -self.a-.24
            for i,(lo,hi,tag) in enumerate(sorted(cuts)+[(self.a+.24,)*2+("",)],1):
                self.put(f"{side}墙心 {i}", ((lo+last)/2,s*self.b,0), (lo-last,.48,self.cap), "wall",
                         "厚 480，顶封实心深灰 Top Cap，内嵌金柱。","stone","Cutout","WALL")
                last = hi
                if not tag:
                    continue
                wx = (lo+hi)/2
                top = clear
                if tag[0]=="C":
                    self.put(f"{side}墙窗台 {tag}", (wx,s*self.b,0),(hi-lo,.48,1.0),"sill",
                             "台高 1000，实心压顶。","base","Cutout","WALL")
                    self.put(f"{side}直棂窗 {tag}", (wx,s*self.b,1),(hi-lo,.16,2.6),"window",
                             "直棂嵌榫，窗心厚 160。","wood","Cutout","WALL",label=tag)
                    top=3.6
                crown = max(self.cap, top+.36)
                self.put(f"{side}过梁 {tag}",(wx,s*self.b,top),(hi-lo,.48,crown-top),"lintel",
                         "仪门明间抬梁，净高计至下皮。" if top>self.cap else "与窗间墙齐封实心顶。",
                         "wood","RoofShadow" if top>self.cap else "Cutout","ROOF" if top>self.cap else "WALL")
            self.put(("西" if s<0 else "东")+"山墙",(s*self.a,0,0),(.48,self.b*2-.48,self.cap),"wall",
                     "厚 480，金柱藏于墙内，墙顶实封。","stone","Cutout","WALL")
            self.put(("西" if s<0 else "东")+"檐悬灯",(s*(self.a-1.2),self.ys[-1],4.6),
                     (.56,.56,self.clear-4.6),"pendant","底离地 4600，随檐同切，不占中轴。","gilt","RoofShadow","ROOF")


HALLS = {}


def hall(k, title, xs, ys, peak, offset=(0,0,0), unit="", eave=1.2, back=False):
    ident = (k+"_"+unit) if unit else k
    h = Hall(k,ident,title,tuple(v+o for v,o in zip(pt(k),offset)),symmetry(xs),symmetry(ys),
             eave,peak,back,k in ("A_HOME","A_FIVE"))
    HALLS[ident]=h
    h.construct()
    return h


H = hall("A_HOME","帝居",[5.2,11,18,25,31.5,36],[3.8,11.5,16],18,(0,-5,0),eave=1.5)
F = hall("A_FIVE","五帝内座",[5.2,11,17.5,22],[6,10.2],13,(0,1.5,0),back=True)
FU = hall("A_FU","四辅",[3,9,15,21.8,26],[3.6,9.6,14,18.2],12)
JI = hall("A_JIA","六甲",[3,9,15,19.5,24,28.2],[3.6,8,12,16.2],12)
NV = hall("A_NV","女史",[3,9.2,13.4],[4.2,8.4],9)
ZH = hall("A_ZHU","柱史",[3,9.2,13.4],[4.2,8.4],9)
SH = hall("A_SHU","尚书院",[3,9,15,21,27,33],[4.8,8.8,13],11,back=True)
LA = hall("A_LAW","大理院",[3,9,15,19.5,24,28.2],[3.6,8,12,16.2],12,back=True)
YI = hall("A_YIN","阴德库",[3,9,15,21,27,31.2],[4,9.5,15,19.2],12)
IN = hall("A_IN","内厨",[3,8.5,14,19,23.2],[3.2,9.6,13.8],9,back=True)
CH = hall("A_CHEF","天厨",[3,8.2,12.4],[3,8.5,14,19.5,25,29.2],11,(0,-.5,0),back=True)
GARDENS, CAMPS = [], []
for j,(x,y,z,name) in enumerate([(-31,-28,6,"西阁"),(5,-35,7,"星籍正堂"),(34,-8,4,"东榭"),
                                  (-29,11,2,"西斋"),(12,29,0,"临湖院")],1):
    GARDENS.append(hall("A_GARDEN",name,[3,7.2,11.4],[3.6,7.8],9.6,(x,y,z),f"G{j}",back=True))
for j in range(6):
    CAMPS.append(hall("A_ARMY",f"第{j+1}营",[3,8.2,12.4],[4.2,8.4],10,
                      ((j%3-1)*34,-28 if j<3 else 20,2 if j<3 else 0),f"B{j+1}",back=True))


# 帝居兼起居和御前理事。方位名只作施工索引，秘器留名未定。
H.prop("昊天御座须弥坛",0,-6.5,8,4.8,.75,"dias","jade",label="御坛",
       note="莲瓣束腰，正面接五级御座阶，坛顶 +55.750。")
H.prop("昊天御座",0,-7,3.6,2.1,2.65,"throne","lac",.75,label="御座",
       note="云龙背屏与扶手收肩，底座落于须弥坛。")
H.prop("御座五级陛",0,-3.1,4,2,.75,"step","base",note="自南登坛，五级 150×400。")
H.prop("龙纹御案",0,1.6,5.2,1.5,.96,"desk","lac",label="御案",note="案后至坛阶首级净 2950，两侧绕行后从正面登坛。案沿浅刻龙纹。")
H.prop("诏书玉印台",-8,-4.8,2.6,1.25,1.02,"desk","jade",label="印台")
H.prop("照界秘器供台",8,-4.8,2.6,1.6,1.16,"altar","jade",label="秘器",
       note="只做供台，宝器专名与外形留白。")
H.prop("玄纹御屏",0,-10.15,10,.38,3.7,"screen","dark")
H.prop("西寝榻",-24,-7.25,5,3.4,.72,"bed","dark")
H.prop("东读书榻",24,-7.25,5,3.4,.72,"bed","dark")
for sign, pos in [(-1,"西"),(1,"东")]:
    H.prop(pos+"隔扇屏",sign*16,-5,10,.4,3.9,"screen","dark",yaw=90)
    H.prop(pos+"三足熏炉",sign*7.6,2.5,1.5,1.5,1.85,"incense","gilt",label="熏炉")
    H.prop(pos+"侧侍案",sign*22,3.4,3.2,1,.86)
    for j, y in enumerate((-8.8,7.6),1):
        H.prop(pos+f"莲灯架 {j}",sign*12.8,y,.88,.88,2.38,"lamp","gilt")
        H.prop(pos+f"诏卷格 {j}",sign*29,y,3.4,.65,2.8,"rack",yaw=90)
# 北、南、中三块齐平嵌铺，中心保留净 8 m。东西礼台高出地坪。
for side, x,y in [("北",0,-2.05),("南",0,2.05),("中",0,0),("西",-10,0),("东",10,0)]:
    if x:
        F.prop(f"五帝内座·{side}方礼台",x,y,4.4,3.2,.45,"altar","jade",label=side+"台",
               note="三层浅台，面向中庭。")
    else:
        F.prop(f"五帝内座·{side}方礼台",x,y,2.8,1.55,.18,"flush","jade",-.18,label=side+"台",
               note="地坪开槽 180，礼石上皮与 +40.000 齐，不抬槛。")
for s in (-1,1):
    F.prop("迎礼熏炉",s*14.6,0,1.2,1.2,1.68,"incense","gilt")
    for y in (-2,2):
        F.prop("剪烛灯架",s*6.4,y,.72,.72,2.16,"lamp","gilt")
for h, xp in [(FU,[-15,-6,6,15]),(JI,[-19,-12,-5,5,12,19])]:
    for i,x in enumerate(xp,1):
        h.prop(f"{h.title}第{i}直案",x,0,3,1,.87,label=f"{i}直")
        h.prop(f"{h.title}第{i}坐榻",x,-1.65,1.8,.9,.48,"seat")
        h.prop(f"{h.title}第{i}签架",x,-h.b+1.5,3.2,.63,2.55,"rack")
    h.prop("当值告牌",h.a-2.5,5,2.2,.4,2.1,"screen","lac")
    h.prop("换班铜鼓",-h.a+2.5,5,1.5,1.5,1.9,"drum","gilt")
for h in GARDENS:
    h.prop(h.title+"星籍案",-4.8,.25,3,1,.86,label="星案")
    h.prop(h.title+"凭几榻",4.6,-.6,2.8,1.9,.65,"bed")
    h.prop(h.title+"藏卷柜",-4.1,-2.46,3,.56,2.32,"rack")
    h.prop(h.title+"宫灯",5.65,2,.68,.68,1.96,"lamp","gilt")
GARDENS[1].prop("星枢宝鉴承案",3.55,-2.2,1.68,.91,.96,"altar","jade",
                note="正堂校历，承案单独计件。")
for h in CAMPS:
    h.prop(h.title+"点卯案",-4.6,.35,3.2,1.1,.91,label="点卯")
    h.prop(h.title+"兵架",4.8,-2.65,4.6,.9,2.5,"rack","wood")
    h.prop(h.title+"轮值榻",4.8,1.75,4,1.85,.49,"bed")
    h.prop(h.title+"铜鼓",-6.5,-2.4,1.4,1.4,1.72,"drum","gilt")
CAMPS[1].prop("六军兵符验合案",-3.45,-2.6,2.2,.86,1.12,"desk","lac")
for h in (NV, ZH):
    for s in (-1,1):
        h.prop("内宫仪程卷架" if h==NV else "朝臣旧档架",s*5.4,-2.95,4.8,.62,2.48,"rack")
    h.prop("传漏值案" if h==NV else "天帝言动记过案",-4.1,.5,3.1,1.1,.84,label="传漏" if h==NV else "记过")
    h.prop("值书方凳",-4.1,1.85,.8,.68,.48,"seat")
NV.prop("铜壶更漏",4.3,.45,1.6,1.6,2.66,"clock","gilt",label="更漏",note="浮箭标刻，落水盘独立收水。")
NV.prop("报时铜钟",7.2,1.8,1.46,1.46,2.18,"drum","gilt")
ZH.prop("记过册封匣台",4.75,.38,2.55,1.2,1.06,"desk","lac",label="封匣")
ZH.prop("检档梯",7.7,-.35,1.1,.86,1.05,"step","wood",note="四级矮梯，固定扶栏。")
for i,(h,work,secondary,records) in enumerate([
    (SH,"批红大堂御批案","诏令封发台","待批奏章架"),
    (LA,"平刑复核堂主案","平刑核卷玉简台","天纪移卷架"),
    (YI,"功过账库核销案","赈粮契勾稽台","阴德功过簿柜")]):
    h.prop(work,0,-2.35,5.4,1.55,1,"desk","lac",label=["批红","复核","核销"][i])
    h.prop("堂上主座",0,-4.2,2.2,1.2,1.62,"throne","dark")
    h.prop(secondary,10,-1.5,3.6,1.42,.95,"desk","jade")
    h.prop("收文勘印案",-10,2.5,3.4,1.15,.89)
    h.prop("退文匣案",-10,-2.5,3.4,1.15,.89)
    h.prop("公牍交割案",10,2.5,3.4,1.15,.89)
    for s in (-1,1):
        for j in range(3 if h!=YI else 4):
            h.prop(records+f" {('西' if s<0 else '东')}{j+1}",s*(15.6+3*j),0,
                   9.6 if h==YI else 5.4,.78,2.88,"rack",yaw=90)
        h.prop("堂灯",s*5.6,4.6,.82,.82,2.42,"lamp","gilt")
SH.prop("尚书批红官印座",1.6,-2.35,.68,.55,.16,"altar","jade",z=1,note="置批红案东首。")
LA.prop("当庭核证长凳",0,5,4.2,.85,.51,"seat")
YI.prop("封账屏",0,-10.2,8,.48,3.7,"screen")
for h in (IN, CH):
    along = h==CH
    for j in range(4 if along else 3):
        x,y = (-6.1,-18+9*j) if along else ((-14,-6,6)[j],-7.35)
        h.prop(f"{h.title}双釜灶 {j+1}",x,y,4.8,1.78,1.08,"stove","stove",yaw=90 if along else 0)
        h.prop(f"{h.title}切配案 {j+1}",x+3.25 if along else x,y if along else -3.9,3.5,1.16,.92,
               "desk","wood",yaw=90 if along else 0)
    for j in range(3):
        h.prop(f"{h.title}调羹料架 {j+1}",6.72 if along else 16.9,-17+10*j if along else -6+5*j,
               3.2,.72,2.4,"rack",yaw=90)
    h.prop("试毒验膳台",4.5 if along else -5.5,15 if along else 5.2,4.1,1.55,.94,
           "desk","jade",label="验膳",note="验毒、辨味、留样后转至封食台。")
    h.prop("封食装匣台",-4.5 if along else 5.4,20 if along else 5.2,3.65,1.32,.86,
           "desk","wood",label="封食")
    h.prop("洗釜槽",4.6 if along else -15,8 if along else 3.5,3.2,1.55,.91,"basin","water")
    h.prop("清水瓮",5.6 if along else -15,4.8 if along else 7,1.32,1.32,1.35,"urn","water")



# 深进殿身沿既有轴网加内金柱，抽去明间两排，腾出拜位与取卷通道。
GOLDEN_POSTS={
    H.key:([11,18,25],3.8), FU.key:([9,15],9.6), JI.key:([9,19.5],8),
    SH.key:([9,15,21],4.8), LA.key:([9,19.5],8), YI.key:([9,15,21],9.5)}
for k,(xs,yy) in GOLDEN_POSTS.items():
    h=HALLS[k]
    for x in symmetry(xs):
        for y in [-yy,yy]:
            ix=h.xs.index(x)+1
            iy=chr(65+h.ys.index(y))
            h.put(f"{h.title}金柱 {ix}{iy}",(x,y,0),(1,1,h.clear),"goldpost",
                  "方础 1000×1000×240，柱径 640，井口上部挑空。","wood","Cutout","POST")


# ---------- 城垣、两门、天床与天柱 ----------
def local(key, name, delta, *args, **kwargs):
    return add(key, name, [x+y for x,y in zip(pt(key),delta)], *args, **kwargs)


def portal(k, raw, height, thickness):
    is_gate = k=="A_GATE"
    x,y,z=pt(k)
    name=LM[k]["name"]
    length,depth,rise=LM[k]["size_m"]
    if not is_gate:
        length,depth=depth,length
    def sc(a,b,c):
        return (a,b,c) if is_gate else (b,a,c)
    for s in (-1,1):
        hand = ("西东" if is_gate else "北南")[int(s>0)]
        local(k,name+hand+"门墩",sc(s*(length+raw)/4,0,0),
              sc((length-raw)/2,depth-1.2 if is_gate else 3.2,height),
              "abut","门框包在墩内，门槛与路面齐。","stone","Solid","WALL")
    local(k,name+"抬梁",sc(0,0,height),sc(length-.6,depth-.6,.8),"header",
          "通行净空取梁底，下口不悬灯。","wood","RoofShadow","ROOF")
    roof_base=height+.8+(5.6 if is_gate else 0)
    local(k,name+"门楼屋盖",(0,0,roof_base),sc(length,depth,rise-roof_base),"roof",
          "门额、瓦当同切。下层门洞保留碰撞。","tile","RoofShadow","ROOF")
    d = door(k,k,"M0" if is_gate else "M3",(x,y+1.5,z) if is_gate else (x+1.6,y,z),
             (0,-1) if is_gate else (1,0), raw,thickness,height,name)
    local(k,name+"通行地坪",(0,0,-.6),sc(length,depth,.6),"floor","路槽无坎。","base","FloorMask","FLOOR")
    return d


GATE = portal("A_GATE",GATE_W+.6,GATE_H,.30)
GALLERY = portal("A_GAL",6.4,5.6,.20)
for sign,side in [(-1,"西"),(1,"东")]:
    local("A_GATE",side+"立面铜铺首灯",(sign*8.5,4,4.6),(.9,.75,1.4),"pendant",
          "侧墩挂灯，避开车洞。","gilt","RoofShadow","ROOF")
# 闸洞和上部构架分层。敞构随上盖收隐，不在车道上方增加一层行走面。
GATE_UPPER=[]
for j,y in enumerate((-3.24,3.24)):
    for i,x in enumerate((-10.8,-3.6,3.6,10.8),1):
        GATE_UPPER.append(local("A_GATE",f"阊阖门楼檐柱 {i}{'AB'[j]}",(x,y,7.8),(.84,.84,5.6),
                                "post","上层敞构，方础 840×840×200，柱径 520，底承抬梁，顶接门楼屋盖。",
                                "wood","RoofShadow","ROOF"))
local("A_BED","天床石台",(0,0,-.48),(36,14,.48),"floor","外候平台，上皮与门外平地齐平。","base","FloorMask","FLOOR")
for s in (-1,1):
    local("A_BED","候驾长榻",(s*9,0,0),(7.2,2.6,.65),"bed","收缰、歇脚位避开御道。","dark")
    for v in (-1,1):
        local("A_BED","天床灯柱",(s*15,v*5.2,0),(1.15,1.15,4.8),"lamp","石座铜灯，独立明装。","gilt")
local("A_BED","天床候命案",(0,1,0),(3,1.3,.9),"desk","候命点，距御道中线 62 m。","wood")
for nm,z,l,w,h,sh,material in [
        ("天柱下磐",0,12,12,2,"oct","base"),("天柱柱身",2,7.2,7.2,21,"oct","stone"),
        ("瞭台承盘",23,11,11,1.2,"oct","base"),("天柱顶标",24.2,2.4,2.4,2.8,"oct","gilt")]:
    local("A_PILLAR",nm,(0,0,z),(l,w,h),sh,"八角收分，天柱总高 27 m。瞭台在 +41.200。",
          material,"Solid","WALL")
for k in WEST+EAST:
    name = LM[k]["name"]
    local(k,name+"包砖基座",(0,0,0),(12,10,6),"tower","贴垣高台，墙体接到基座。","stone","Solid","WALL")
    local(k,name+"候望层",(0,0,6),(9.6,7.6,5.6),"watch","外檐柱间 4800×3800，观察层梁底净 5600。",
          "wood","Cutout","WALL")
    local(k,name+"庑殿顶",(0,0,11.6),(12,10,4.4),"roof","四面出檐 1200，分楼切顶。","tile","RoofShadow","ROOF")

# 控制图墙线仅为示意。保留柱心和水口。两条南折肩避开官署与内厨。
# 墙段分件放样到毫米，斜墙中心线与塔基、拐角搭接。
WEST_BEND, EAST_BEND = (-222,-384,4), (153,-380,4)
N_CAP = [(-150,-875,62), (100,-875,62)]
WALLS = []
WALL_RUNS = [
    ["A_W7",(-160,-384,4),WEST_BEND,"A_W6","A_W5",(-236,-470,25)],
    [(-236,-478,25),(-236,-505,11)], [(-236,-515,11),"A_W4","A_W3","A_W2","A_W1",
        *N_CAP,"A_E1","A_E2","A_E3","A_E4","A_E5",(206,-515.5,11)],
    [(206,-504.5,11),"A_E6","A_E7",EAST_BEND,"A_E8"],
    ["A_W7",(-15,-380,4)],[(15,-380,4),"A_E8"]]
for seq in WALL_RUNS:
    owner = next((a for a in seq if isinstance(a,str)), "A_GAL")
    for a,b in pairwise(seq):
        if isinstance(a,str):
            owner=a
        elif isinstance(b,str):
            owner=b
        u,v=pt(a),pt(b)
        thick = 8 if [u,v]==N_CAP else 3.2
        ang = math.degrees(math.atan2(v[1]-u[1],v[0]-u[0]))%360
        label = "北垣无门实墙" if thick==8 else "垣墙"
        obj=add(owner,label,(round((u[0]+v[0])/2,3),round((u[1]+v[1])/2,3),min(u[2],v[2])),
                (round(distance(u,v),3),thick,abs(u[2]-v[2])+8),"citywall",
                f"墙脚 {cat(u)} 至 {cat(v)} m，沿坡收阶，垣顶高出本段坡面 8 m，墙角榫合。",
                "stone","Solid","CURTAIN",yaw=round(ang,8),sheet=1)
        WALLS.append((u,v,obj))
for k,n,wide in (("A_W4","INTAKE",10),("A_E5","OUTLET",11)):
    x,y,z=pt(n)
    add(k,"西引水门梁" if x<0 else "东泄水门梁",(x,y,1.6),(3.2,wide,17.4),"culvert",
        "下皮 +1.600，水洞口不铺地坪，不作为道路。","stone","Solid","CURTAIN",sheet=1)



# ---------- 水工、桥、路、御阶 ----------
# 洲边全部在滩界内，两洲错开，主过水条带贯穿桥孔。
ISLANDS = [
    [(-121,-490),(-114,-500),(-93,-502),(-78,-498),(-72,-489),(-87,-480),(-111,-481)],
    [(67,-527),(77,-541),(98,-544),(114,-537),(120,-527),(110,-519),(80,-518)]]
PIERS = []
for i,pts in enumerate(ISLANDS,1):
    a,b,c,d=bounds(pts)
    add("A_BR",f"湖心小洲 {i}",((a+c)/2,(b+d)/2,-4.4),(c-a,d-b,5.4),"island",
        "滩缘折点见水工图，驳岸下沉至 −4.400，顶 +1.000。","soil","Solid",
        "BANK",polygon=pts,sheet=1)
SLAB=local("A_BR","湖桥承重面板",(0,0,-BRT),(BRW,BRL,BRT),"deck",
           "承重面上皮为放样点 +5.000，梁底 +3.000。","base","FloorMask","FLOOR")
for sign in (-1,1):
    local("A_BR","湖桥外挑石栏",(sign*(BRW/2+.15),0,0),(.3,BRL,1.18),"rail",
          "端部抱边外挑，内皮 X=±5.000，桥面净宽全留。","base","Solid","WALL")
    for off in (15,33,49):
        PIERS.append(local("A_BR","分水墩",(0,sign*off,-9.4),(10,2,7.4),"pier",
                           "墩底 −4.400，圆梭迎水，支座与梁底齐。","base","Solid","PIER"))
ABUTMENTS=[]
for title,y0,y1 in (("北岸桥台",-568,-564),("南岸桥台",-457,-452)):
    ABUTMENTS.append(add("A_BR",title,(BRX,(y0+y1)/2,-4.4),(BRW,y1-y0,7.4),"bearing",
                          f"桥台沿 Y [{y0}, {y1}]，石座顶抵梁底 +3.000，背接岸坡。",
                          "stone","Solid","PIER"))
# 用东垣外膳道折点做桥脊，南北各 7 m。两半坡与原纵坡分别对齐。
for i,(a,b) in enumerate(pairwise(CHEF)):
    if i not in (1,2):
        continue
    y = -513.5 if i==1 else -506.5
    grade = (b[2]-a[2])/(b[1]-a[1])
    z = 15+grade*(y+510)
    add("A_CHEF","膳道越渠北板" if i==1 else "膳道越渠南板",(225,y,round(z-abs(grade)*3.5-1,3)),
        (4,7,round(1+abs(grade)*7,3)),"smallbridge",
        f"顺膳道坡 {grade*100:.4f}%，竖厚 1000，最高点见板端。","base","FloorMask","FLOOR",sheet=1)


def chef_deck(y):
    a,b=CHEF[1:3] if y<=CHEF[2][1] else CHEF[2:4]
    return mix(a,b,(y-a[1])/(b[1]-a[1]))[2]


FOOD_BEARINGS=[]
for side in (-1,1):
    y=CHEF[2][1]+6*side
    top=round(chef_deck(y-.7)-C["hydraulic_crossings"]["KITCHEN/OUTLET"][0],3)
    obj=add("A_CHEF","跨渠桥台"+("北" if side<0 else "南"),(CHEF[2][0],y,0),(4,1.4,top),
            "bearing","顶面顺坡收口，北缘取板下最高点，台内皮离净渠岸 300 mm。",
            "stone","Solid","PIER",sheet=1)
    FOOD_BEARINGS.append(obj)


@dataclass
class Rise:
    name: str
    start: float
    low: float
    flights: int
    count: int
    tread: float
    landing: float
    riser: float = .125

    @property
    def high(self): return self.low+self.flights*self.count*self.riser

    @property
    def finish(self):
        return self.start-self.flights*self.count*self.tread-(self.flights-1)*self.landing

    def runs(self):
        for i in range(self.flights):
            y = self.start-i*(self.tread*self.count+self.landing)
            z = self.low+i*self.count*self.riser
            yield y,y-self.tread*self.count,z,z+self.count*self.riser

    def profile(self, detailed=True):
        for y,v,z,h in self.runs():
            yield y,z
            if detailed:
                for i in range(self.count):
                    yield y-i*self.tread,z+(i+1)*self.riser
                    yield y-(i+1)*self.tread,z+(i+1)*self.riser
            else:
                yield v,h


RISES = [Rise("桥北初陛",-580,BRZ,8,11,.36,2.16),
         Rise("柱史至女史",-638,pt("A_ZHU")[2],4,16,.36,4),
         Rise("女史上坪",-687,pt("A_NV")[2],2,16,.36,2.48),
         Rise("南礼阶",-707,IMP[6][2],6,16,.33,.92),
         Rise("帝居正陛",-769,pt("A_FIVE")[2],6,20,.34,1.24)]
FLIGHTS = {}
for j,r in enumerate(RISES):
    k = ("A_BR","A_ZHU","A_NV","A_FIVE","A_HOME")[j]
    for i,(a,b,z,v) in enumerate(r.runs(),1):
        name = f"{r.name} {i}"
        obj=add(k,name,(0,(a+b)/2,z),(8,a-b,v-z),"flight",
                f"{r.count} 级，踏高 {quant(r.riser)} × 踏深 {quant(r.tread)}，自南往北。",
                "base","FloorMask","STAIR")
        FLIGHTS[obj.id]=r
        if j==4:
            add(k,"御阶丹陛石 "+str(i),(0,(a+b)/2,z),(1.6,a-b,v-z),"relief",
                "中央 1600 嵌云龙浅刻，随每级折面，踏面同高，不凸出净宽。","jade","Solid","STAIR")
        if i<r.flights:
            add(k,name+"歇台",(0,b-r.landing/2,v-.3),(8,r.landing,.3),"landing",
                "前后级顶平接，禁抠洞。","base","FloorMask","STAIR")
# 分流坪、苑路、军路和内廷通廊。所有 Z 取可行走面。
FORK=(0,-573,BRZ)
ROUTES = {
    "西入宫苑": [FORK,(-12,-573,5),(-86,-577,13),(-134,-598,19),(-134,-612,19)],
    "东入六军": [FORK,(12,-573,5),(80,-578,15),(104,-594,18),(104,-620.4,18)],
    "巡天柱": [(104,-594,18),(169,-594,17),(180,-605,17),(180,-642,17)],
    "女史": [(0,-683,24),(-24,-683,24),(-24,-668,24),(-50,-668,24),(-50,-673.4,24)],
    "柱史": [(0,-631,16),(-24,-631,16),(-24,-620,16),(-50,-620,16),(-50,-625.4,16)],
    "四辅": [(0,-745,40),(-108,-745,40),(-108,-756.6,40)],
    "六甲": [(0,-745,40),(100,-745,40),(100,-758.6,40)],
    "西街": [(0,-390,4),(-125,-390,4),(-125,-396.6,4)],
    "廊门内接": [(-125,-390,4),(-189,-390,4),(-189,-463,24),(-205,-474,25),(-236,-474,25)],
    "两院横街": [(0,-424,4+25/53),(48,-424,4),(88,-424,4),(99,-424,4),(99,-428.8,4)],
    "大理院": [(88,-424,4),(88,-419.4,4)],
    "天厨出门": [(222,-745.1,35),(222,-744,35),CHEF[0]]
}
# 近湖院经西折穿过各院门前留白，军营在两排之间集合。支路标高独立于地标包络。
LANES = [
    [(-134,-630,19),(-134,-641,21),(-151,-641,21),(-151,-654,22),
     (-140,-668,26),(-141,-676,26)],
    [(-151,-641,21),(-154,-641,21),(-154,-624,21),(-175,-624,21),(-175,-630,21)],
    [(-151,-654,22),(-177,-660,25),(-177,-669,25)],
    [(-134,-641,21),(-112,-641,23),(-112,-649,23)],
    [(104,-639.6,18),(104,-650,19),(104,-668.4,20)],
    [(70,-650,19),(104,-650,19),(138,-650,19)],
    *[[(x,-639.6,18),(x,-650,19),(x,-668.4,20)] for x in (70,138)]]
# 手册明确为步行支路的工作坡面。内厨只走墙外公共前场，不新增膳道。
PUBLIC = [(-195,-345,7),(-195,-343.5,7),(-160,-343.5,7),(-120,-343.5,4),(-20,-343.5,4),(0,-343.5,4)]
SIGHT = [((176.6,-644.6,42.8),(0,-568,6.6)),
         ((183.4,-644.6,42.8),(206,-593,26))]



# 园林与营前作业点分别落到所属院落，水岸不另引支流。
YARDS=[]
for k,points in [
    ("A_GARDEN",[(-190,-654,24),(-191,-623,21),(-180,-614,20),(-160,-608,19),
                 (-112,-620,20),(-103,-611,19),(-113,-678,25),(-194,-692,25)]),
    ("A_ARMY",[(61,-607,18),(83,-607,18),(125,-607,18),(149,-607,18)])]:
    for j,xyz in enumerate(points,1):
        tree=k=="A_GARDEN"
        YARDS.append(add(k,("临苑松" if tree else "列阵旗座")+str(j),xyz,
                  (5.4,5.4,7.2) if tree else (1.3,1.3,5.5),"tree" if tree else "oct",
                  "树冠与前景局部淡出，树干不跨门道。" if tree else "石座插旗，场边列阵。",
                  "soil" if tree else "gilt","Cutout","YARD",block=k+"_COURT"))
for i,(x,y,z) in enumerate([(-183,-610,20),(-161,-615,20),(-106,-631,21)],1):
    YARDS.append(add("A_GARDEN","临水望湖石榻 "+str(i),(x,y,z),(3.4,1.4,.52),"bed",
                     "石榻朝南，沿坡停歇。","base","Solid","YARD",block="A_GARDEN_COURT"))
for i,x in enumerate((72,136),1):
    YARDS.append(add("A_ARMY","队列点验台 "+str(i),(x,-613,18),(9,4,.6),"dias",
                     "临集结坪，正面面向南侧队列。","base","Solid","YARD",block="A_ARMY_COURT"))
    YARDS.append(add("A_ARMY","换防军鼓 "+str(i),(x+2.6,-613,18.6),(1.7,1.7,1.65),"drum",
                     "鼓架落点验台东端。","gilt","Cutout","YARD",block="A_ARMY_COURT"))


# ---------- 正向与反例共享的检查函数，故障码精确匹配 ----------
def check_objects(rows):
    schema=C["object_schema"]
    need(not schema["additionalProperties"] and len(rows)==len(PIECES)>=90,"SCHEMA_COUNT")
    used=set()
    for o,p in zip(rows,PIECES):
        need(set(o)==set(schema["required"]),"FIELDS",o.get("id"))
        for k,spec in schema["properties"].items():
            v=o[k]
            if "enum" in spec:
                need(v in spec["enum"],"ENUM",k)
            if spec.get("type")=="string":
                need(isinstance(v,str) and v.strip() and re.fullmatch(spec.get("pattern",".+"),v),"STRING",k)
            if spec.get("type")=="array":
                need(type(v)==list and len(v)==3 and all(type(x) in (int,float) and math.isfinite(x) for x in v),
                     "ARRAY",k)
        oid=o["id"]
        need(oid not in used and oid==p.id and oid.startswith(f"TG-A-{p.key[2:]}-"),"ID",oid)
        used.add(oid)
        parent=LM[p.key]
        need(o["building"]==p.key and o["arch_style"]==parent["arch_style"]=="PAL" and
             o["sublevel"]==parent["sublevel"]==LEVEL and o["zone"]==ZONE and o["sheet"] in PAPER_IDS,"OWNER",oid)
        need(all(type(x)==int and x>0 for x in o["size_mm"]) and 0<=o["yaw_deg"]<360,"SIZE",oid)
        target = parent["fade_group"]+p.block[len(p.key):]+"_01_"
        need(o["fade_group"].startswith(target) and o["fade_group"]==p.row["fade_group"],"GROUP",oid)
        need((o["camera_rule"]=="RoofShadow")==o["fade_group"].endswith("_ROOF"),"CAMERA",oid)
        for world,origin,loc in zip(o["world_cm"],parent["world_cm"],o["local_m"]):
            need(quant(world,10)==quant(origin,10)+quant(loc),"COORD",oid)
        need(o==p.row,"ROW_DRIFT",oid)
        # 旋转后沿局部两轴反投影，带斜口的扇也要检查外接矩形与底心。
        t=radians(o["yaw_deg"])
        xy=[(x-p.pos[0],y-p.pos[1]) for x,y in p.xy]
        x,y,u,v=bounds([(a*cos(t)+b*sin(t),b*cos(t)-a*sin(t)) for a,b in xy])
        need(max(abs(a-b) for a,b in zip([x,y,u,v],box(0,0,*[q/1000 for q in o["size_mm"][:2]])))<.000005,
             "TRUE_EXTENT",oid)
        need(inside(p.rect,TILE) and C["sublevels"][LEVEL]["bounds_m"][0][2] <= p.z < p.top <=
             C["sublevels"][LEVEL]["bounds_m"][1][2],"OBJECT_BOUNDS",oid)
        if p.block in HALLS and o["sheet"]!="TG-A-001" and not o["fade_group"].endswith("_STAIR"):
            h=HALLS[p.block]
            need(inside(p.rect,h.ext) and inside(h.ext,env(p.key)) and
                 p.top<=pt(p.key)[2]+LM[p.key]["size_m"][2]+EPS,"PARENT_EXTENT",oid)
    need(set(BY_KEY)==set(LM) and len(used)==len(rows),"MISSING_LANDMARK")
    return len(used)


@dataclass
class Face:
    xyz: tuple
    right: tuple
    base: int
    top: int
    slope: float

    def points(self):
        x,y,z=self.xyz
        u,v=self.right
        return [(x,y,z),(x-u,y-v,self.base),(x+u,y+v,self.base),
                (x+u,y+v,self.top),(x-u,y-v,self.top)]


def site_faces():
    # 用本区施工轴线反建接面。西入水口接 D 侧来向，过断面后才折东。
    f={}
    for k,route,seq,i in [("I01","KING",KING,0),("I04","KITCHEN",CHEF,-1),
                          ("I05","GALLERY",GAL,-1),("I56","A_STOP",STOP,0),
                          ("H06",None,[pt("GAL_IN"),pt("H06")],-1),
                          ("H07",None,[pt("OUTLET"),pt("H07")],-1)]:
        a,b=seq[:2] if i==0 else seq[-2:]
        q=tuple(map(quant,seq[i]))
        norm=distance(a,b)
        if route:
            w,h=ROAD[route]["width_m"],ROAD[route]["clear_m"]
            base=q[2]
        else:
            w=WET[k]["width_m"]
            base=quant(WET[k]["bed_m"])
            h=WET[k]["flood_m"]-WET[k]["bed_m"]+.80
        d=(round((a[1]-b[1])*500*w/norm),round((b[0]-a[0])*500*w/norm))
        slope=abs(a[2]-b[2])*100/norm
        if k=="H06":
            slope=max(slope,abs(pt("INTAKE")[2]-pt(k)[2])*100/distance(pt("INTAKE"),pt(k)))
        f[k]=Face(q,d,base,base+quant(round(h,6)),slope)
    return f


FACES=site_faces()


def check_ports(faces):
    worst=0
    for k,p in PORT.items():
        q=faces[k]
        need(q.xyz==tuple(map(quant,p["world_m"])),"PORT_CENTRE",k)
        need(q.slope<=p["grade_max_pct"]+EPS and q.top-q.base==quant(p["clear_m"]),"PORT_PROFILE",k)
        a,b=map(pt,p["direction_refs"])
        half=500*p["width_m"]/distance(a,b)
        normal=round((a[1]-b[1])*half),round((b[0]-a[0])*half)
        need(q.right==normal,"PORT_TANGENT",k)
        for side in p["ends"]:
            org=[quant(v) for v in C["sublevels"][side["sublevel"]]["origin_m"]]
            vectors=[side["local_mm"]]+side["section_local_mm"]
            need(len(vectors)==5 and all(len(l)==3 for l in vectors),"PORT_COUNT",k)
            err=max(abs(x+o-w) for vec,ref in zip(vectors,q.points()) for x,o,w in zip(vec,org,ref))
            need(err==0,"PORT_MM",(k,err))
            worst=max(worst,err)
    return worst/1000


def underside(p, rect):
    h=HALLS.get(p.block)
    if p.shape=="roof" and h and h.wide and max(abs(rect[i]-h.x) for i in (0,2))<=5.2:
        return h.z+6.56
    return p.z


def check_doors():
    for block,doors in DOORS.items():
        for d in doors:
            r=d.raw/2
            need(d.net>=2.8 and (r-d.rebate)**2+d.thick**2<=r*r+EPS,"MEETING",block)
            for side,p in zip((-1,1),d.leaves):
                swept=d.sector(side)
                need(p.xy==d.leaf(side,pi/2),"LEAF",p.id)
                # 扇区之外靠门框的薄片完全落在闭合门的整矩形内。
                closed=corners(bounds(d.leaf(side,0)))
                for ob in BY_BLOCK[block]:
                    if ob in d.leaves or ob.shape in ("floor","landing","flight","relief","citywall"):
                        continue
                    if underside(ob,bounds(swept))>=p.top or ob.top<=p.z or not overlap(bounds(swept+closed),ob.rect):
                        continue
                    # 扇厚收口在门洞内，开启一侧以完整外接扇区复核。
                    need(convex_clear(swept,ob.xy),"LEAF_HIT",(p.id,ob.id))
                    need(convex_clear(closed,ob.xy),"CLOSED_HIT",(p.id,ob.id))
    return sum(len(v)*2 for v in DOORS.values())


def furniture_access(halls, changed=None):
    """0.9 m 人物的保守水平净带。阻挡外扩半径及半个网格，四连通禁止斜穿角点。

    这里只证明有一条可达径。离开覆盖的格子不等于不可达，指标为手边站位而非交互判定。
    """
    result={}
    changed=changed or {}
    step=.25
    shoulder=.45
    for h in halls:
        x0,y0,x1,y1=pad(h.ext,-shoulder)
        nx,ny=math.floor((x1-x0)/step)+1,math.floor((y1-y0)/step)+1
        mask=[bytearray(nx) for _ in range(ny)]
        def grid(b):
            i,j,u,v=b
            return (max(0,math.ceil((i-x0)/step)),max(0,math.ceil((j-y0)/step)),
                    min(nx-1,math.floor((u-x0)/step)),min(ny-1,math.floor((v-y0)/step)))
        for p in h.items:
            if p.z>=h.z+2.1 or p.top<=h.z+EPS:
                continue
            if p.shape in ("flight","landing","relief"):
                continue
            i,j,u,v=grid(pad(changed.get(p.id,p.rect),shoulder+step/2))
            if i<=u:
                for yy in range(j,v+1):
                    mask[yy][i:u+1]=b"\1"*(u-i+1)
        start=(round((h.x-x0)/step),ny-1)
        need(not mask[start[1]][start[0]],"ENTRY_BLOCKED",h.block)
        stack=collections.deque([start])
        mask[start[1]][start[0]]=2
        while stack:
            i,j=stack.popleft()
            for a,b in ((i+1,j),(i-1,j),(i,j-1),(i,j+1)):
                if 0<=a<nx and 0<=b<ny and not mask[b][a]:
                    mask[b][a]=2
                    stack.append((a,b))
        targets=[p for p in h.furnishings if p.shape in ("desk","stove","bed","rack","clock","basin","altar")
                 and p.z==h.z]
        maxdist=0.
        for p in targets:
            x,y,r,b=changed.get(p.id,p.rect)
            i,j,u,v=grid(pad((x,y,r,b),1.25))
            ds=[hypot(max(x-(x0+ix*step),x0+ix*step-r,0),max(y-(y0+iy*step),y0+iy*step-b,0))
                for iy in range(j,v+1) for ix in range(i,u+1) if mask[iy][ix]==2]
            need(ds and min(ds)<=1.25,"USE_EDGE",p.id)
            maxdist=max(maxdist,min(ds))
        need(len(h.doors)==1 or mask[0][start[0]]==2,"EXIT_BLOCKED",h.block)
        result[h.block]=(len(targets),maxdist)
    return result


def check_rings(halls):
    # 沿墙的四条矩形净带含四角并集，取到外柱最大方础。相机可见的灯不当作障碍删掉。
    minimum=math.inf
    for h in halls:
        l,u,r,b=pad(h.core,.24)
        outside=pad(box(h.x,h.y,h.xs[-1]*2,h.ys[-1]*2),-.42)
        x,y,v,z=outside
        strips=[(x,y,v,u),(x,b,v,z),(x,y,l,z),(r,y,v,z)]
        minimum=min(minimum,l-x,v-r,u-y,z-b)
        for p in h.items:
            if p.top<=h.z or p.z>=h.z+2.4 or p.shape in ("flight","relief","landing"):
                continue
            need(all(not overlap(p.rect,q) for q in strips),"RING_BLOCKED",(p.id,p.rect))
        for d in h.doors:
            for side in (-1,1):
                need(all(convex_clear(d.sector(side),corners(q)) for q in strips),"SWING_RING",h.block)
    return minimum


def check_ritual(doors):
    n,s=sorted(doors,key=lambda d:d.centre[1])
    north_tip=max(p.rect[3] for p in n.leaves)
    south_tip=min(p.rect[1] for p in s.leaves)
    # 精算开扇后中轴交叉口。两边自明间至东西礼台内缘，端点可供立足。
    gap=south_tip-north_tip
    need(gap>=2.8,"RITE_CROSS",gap)
    rect=(-7.8,north_tip,7.8,south_tip)
    for p in F.items:
        if p.top>F.z+EPS and p.z<F.z+2.4:
            need(not overlap(p.rect,rect),"RITE_OBSTACLE",p.id)
    return gap


def throne_lanes():
    # 到达中轴终点后分两股，绕案至坛阶中线。最后一段的前边缘正接首级。
    y=H.y
    for sign in (-1,1):
        yield [(0,pt("A_HOME")[1]),(sign*4.5,pt("A_HOME")[1]),
               (sign*4.5,y-.625),(0,y-.625),(0,y-2.1)]


def check_throne(desk_north=None):
    podium,seat,step,desk=(next(p for p in H.furnishings if p.shape==k)
                           for k in ("dias","throne","step","desk"))
    toe=step.rect[3]
    needed=2.8
    gap=(desk.rect[1] if desk_north is None else desk_north)-toe
    need(gap>=needed,"THRONE_ENTRY",gap)
    need(abs(podium.rect[3]-step.rect[1])<EPS and podium.top==step.top==seat.z==H.z+5*.15 and
         step.rect[3]-step.rect[1]==5*.4 and inside(seat.rect,podium.rect)
         and podium.rect[3]-seat.rect[3]>=.9,"DAIS",step.id)
    for lane in throne_lanes():
        need(lane[-1][1]==toe and step.row["size_mm"][0]>=needed*1000,"TOE",lane)
        # 一段全宽外包，加方形转角覆盖换向。不得从御案短端或灯架底下穿过。
        strips=[bounds(corridor(a,b,needed)) for a,b in pairwise(lane)]
        strips.extend(box(*p,needed,needed) for p in lane[:-1])
        for b in strips:
            for p in H.items:
                if p.top>H.z+EPS and p.z<H.z+2.4:
                    need(not overlap(p.rect,b),"DAIS_APPROACH",(p.id,b))
    return gap


def check_rooms():
    for h in HALLS.values():
        for c in [p for p in h.items if p.shape=="goldpost"]:
            for other in h.furnishings:
                need(not overlap(c.rect,other.rect,.5),"INNER_POST",(c.id,other.id))
        need(h.aisle>=max(2.80,3*.9) and 5.0<=h.clear<=6 and h.cap<h.clear and
             min(b-a for a,b in pairwise(h.xs))-.84>=2.8,"GALLERY_WIDTH",h.block)
        for p in h.furnishings:
            need(inside(p.rect,pad(h.core,-.24)) and p.top<=h.z+h.cap,"CORE",p.id)
        for a,b in combinations(h.furnishings,2):
            if min(a.top,b.top)>max(a.z,b.z)+EPS:
                need(not overlap(a.rect,b.rect),"PROP_CLASH",(a.id,b.id))
        for p in h.items:
            if p.shape=="pendant":
                need(p.z-h.z>=4.6-EPS,"LANTERN",p.id)
        for a,b in zip(h.xs,h.xs[1:]):
            need(b>a,"AXES",h.block)
    for a,b in combinations(HALLS.values(),2):
        need(not overlap(a.ext,b.ext),"EAVES_CLASH",(a.block,b.block))
    for a,b,wall in WALLS:
        for h in HALLS.values():
            need(convex_clear(wall.xy,corners(env(h.key))),"WALL_HIT",(wall.id,h.key))
    return check_rings(HALLS.values())


def check_north(wall, doors):
    end=STOP[-1]
    need(not doors and wall.row["camera_rule"]=="Solid" and wall.rect[1]==end[1] and
         wall.rect[0]<=-1.2 and wall.rect[2]>=1.2 and wall.z<=end[2] and wall.top>=end[2]+PORT["I56"]["clear_m"]
         and end[1]<env("A_HOME")[1],"NORTH_BREACH",end)
    return wall.rect[1]-STOP[0][1]


def check_steps(rises):
    targets = [IMP[5],pt("A_NV"),IMP[6],IMP[7],IMP[8]]
    prev = IMP[4]
    for r,(x,y,z) in zip(rises,targets):
        need(r.low==prev[2] and r.high==z and prev[1]>=r.start>r.finish>=y and
             r.riser/r.tread*100<=ROAD["IMPERIAL"]["grade_max_pct"] and r.landing>=.9,"RISER",r.name)
        prev=x,y,z
    need(RISES[-1].finish>=H.ext[3] and RISES[-1].start<=F.ext[1] and RISES[-2].finish>=F.ext[3],
         "STAIR_LANDING")
    # 挑空礼堂与帝居入口要让出真实的 8 × 6 m 中轴。地嵌石上皮齐平。
    for h in (F,H):
        route=(-4,pt(h.key)[1] if h==H else h.ext[1],4,h.ext[3])
        need(all(d.net>=8 and d.clear>=6 for d in h.doors),"HIGH_DOOR",h.block)
        for p in h.items:
            if underside(p,route)>=h.z+6 or p.top<=h.z+EPS:
                continue
            need(not overlap(p.rect,route),"RITE_AISLE",p.id)
    return sum(r.count*r.flights for r in rises),max(r.riser/r.tread*100 for r in rises)



def check_drive(opening=GATE, beam=None, block=None):
    """不将双向通行偷换成同时会车。直线的连续包络是前后端区间的并。"""
    v=VEH
    front,rear,half=v["front_m"],v["rear_m"],v["width_m"]/2
    need((front,rear,half,v["height_m"],v["turn_radius_m"])==(5.5,3.5,1.6,4.8,12),"RIG")
    need(all(a[0]==b[0]==0 and a[1]>b[1] for a,b in pairwise(AXIS)),"CURVATURE",AXIS)
    header=next(p for p in BY_KEY["A_GATE"] if p.shape=="header")
    jambs=sorted((p for p in BY_KEY["A_GATE"] if p.shape=="abut"),key=lambda p:p.pos[0])
    roof=next(p for p in BY_KEY["A_GATE"] if p.shape=="roof")
    need(len(GATE_UPPER)==8 and all(inside(p.rect,header.rect) and p.z==header.top and
         abs(p.top-roof.z)<EPS for p in GATE_UPPER) and roof.top==pt("A_GATE")[2]+LM["A_GATE"]["size_m"][2],
         "GATE_SUPPORT")
    lane=sorted((p for p in BY_KEY["A_BR"] if p.shape=="rail"),key=lambda p:p.pos[0])
    width = min(opening.net,jambs[1].rect[0]-jambs[0].rect[2]-2*opening.thick)
    need(width/2-half>=v["margin_m"],"CAR_SIDE",width)
    need(abs(width-GATE_W)<EPS and abs(width/2-min(abs(p.pos[0])-opening.thick/2
         for p in opening.leaves))<EPS,"CAR_DOOR",width)
    deck_width = lane[1].rect[0]-lane[0].rect[2]
    need(deck_width==BRW==10 and SLAB.top==BRZ and (SLAB.rect[1],SLAB.rect[3])==
         (AXIS[-1][1],AXIS[-3][1]),"BRIDGE_RAIL")
    height = header.z-pt("A_GATE")[2] if beam is None else beam
    slope=max(abs(a[2]-b[2])/distance(a,b) for a,b in pairwise(AXIS))
    need(slope*100<=v["max_grade_pct"] and slope*max(front,rear)<=v["pitch_allowance_m"],"CAR_GRADE")
    head=min(height,PORT["I01"]["clear_m"])-v["height_m"]-v["pitch_allowance_m"]
    need(head>=v["headroom_m"],"CAR_TOP",head)
    need(height>=GATE_H,"GATE_DATUM",height)
    sectors=[(-399,-340,ROAD["KING"]["width_m"],"御道"),
             (jambs[0].rect[1],jambs[0].rect[3],width,"门洞"),
             (-452,-399,ROAD["IMPERIAL"]["width_m"],"长街"),
             (-568,-452,deck_width,"湖桥"),(-580,-568,12,"分流坪")]
    # 控制缝南侧的车尾仍落在 B 层同一 KING 直段上。
    approach=path("KING")[ROAD["KING"]["points"].index("I01")-1]
    need(approach[1]-AXIS[0][1]>front and approach[0]==0 and approach[2]==4,"ENTRY")
    sectors.append((-340,approach[1],ROAD["KING"]["width_m"],"中台来向"))
    obstacles=[ob for ob in PIECES if ob.shape not in ("floor","deck","pier","smallbridge")
               and ob.top>4 and ob.z<5+v["height_m"]+v["pitch_allowance_m"]
               and ob.rect[1]<=-334.5 and ob.rect[3]>=-573.5]
    obstacles += [block] if block else []
    ans=[]
    for heading in (-1,1):
        seq=AXIS if heading<0 else AXIS[::-1]
        poses=0
        worst=100
        for a,b in pairwise(seq):
            n=math.ceil(distance(a,b)/v["step_m"])
            for i in range(n+1):
                if poses and i==0:
                    continue
                centre=mix(a,b,i/n)
                poses+=1
                lo,hi=sorted((centre[1]+heading*front,centre[1]-heading*rear))
                here=min(w/2-half for l,r,w,_ in sectors if lo<=r and hi>=l)
                worst=min(worst,here)
            # 对每段用解析并集补齐两个采样间的所有姿态，横向速度为 0，无弦差。
            lo,hi=sorted((a[1]-heading*rear,b[1]+heading*front))
            sweep=(-half,lo,half,hi)
            for p in obstacles:
                if p.rect[3]<lo or p.rect[1]>hi:
                    continue
                side=max(p.rect[0]-half,-p.rect[2]-half)
                need(side>=v["margin_m"]-EPS,"CAR_HIT",(p.id,sweep,side))
                worst=min(worst,side)
        need(worst>=v["margin_m"],"CAR_WIDTH",worst)
        ans.append((poses,worst))
    need(min(a[1] for a in AXIS)-front>RISES[0].start,"OVERRUN")
    return dict(poses=ans[0][0],north=ans[0][1],south=ans[1][1],grade=100*slope,head=head,
                width=width,rise=front*slope,bridge=deck_width/2-half,turn=2*hypot(v["turn_radius_m"]+half,front),
                gap=AXIS[-1][1]-front-RISES[0].start)


def wet_value(k, field):
    return pt(k)[2] if field=="normal" else WET[k][field]


def water_at(x, field):
    for a,b in pairwise(STATIONS):
        ax,bx=pt(a)[0],pt(b)[0]
        if ax<=x<=bx:
            t=(x-ax)/(bx-ax)
            return wet_value(a,field)*(1-t)+wet_value(b,field)*t
    raise ValueError(x)


def channel_faces():
    # 第一处转折保留上游斜接断面，不把 9 m 拉成正投影宽度。
    p,q=FACES["H06"].points()[1:3]
    return [[tuple(v/1000 for v in p[:2]),tuple(v/1000 for v in q[:2])],
            [(-264,-514.5),(-264,-505.5)]]+[
        [(pt(k)[0],pt(k)[1]+s*WET[k]["width_m"]/2) for s in (-1,1)] for k in STATIONS[1:]]


def channel_panels():
    for (a,b),(c,d) in pairwise(channel_faces()):
        yield [a,c,d,b]


def check_water(soffit=None, islands=ISLANDS, extra=None, normal=None, flood=None, beds=None):
    normal = normal or {k:pt(k)[2] for k in FLOW}
    flood = flood or {k:WET[k]["flood_m"] for k in FLOW}
    beds = beds or {k:WET[k]["bed_m"] for k in FLOW}
    need(extra is None and FLOW[0]=="SPLIT" and FLOW[-1]=="JOIN" and
         set(FLOW).intersection(C["water_systems"]["W1"]["nodes"])==set(C["isolation"]["allowed_junctions"]["W1/W2"]),
         "WATER_LINK",extra)
    for a,b in pairwise(FLOW):
        need(normal[a]>normal[b] and flood[a]>flood[b],"REVERSE",(a,b))
        for k in (a,b):
            need(beds[k]<normal[k]<flood[k],"DRY",k)
    thickness,reserve,_=C["hydraulic_crossings"]["IMPERIAL/ZI_LAKE"]
    need(SLAB.top-SLAB.z==thickness and BRL==116,"DECK_THICKNESS")
    soffit=SLAB.z if soffit is None else soffit
    # 还检查桥板西缘和东缘。高水面沿东西线性插值，桥心不一定最不利。
    min_free=min(soffit-water_at(x,"flood_m") for x in (SLAB.rect[0],BRX,SLAB.rect[2]))
    need(min_free>=reserve,"BRIDGE_WET",min_free)
    # 最窄明槽按连续 9 m 条带检查。斜口处再以宽 4 m 内接带逐断面证明连通。
    band=[(-264,-514.5),(240,-514.5),(240,-505.5),(-264,-505.5)]
    faces=channel_faces()
    for (p,q),(u,v) in pairwise(faces):
        need(p[1]<=-512 and q[1]>=-508 and u[1]<=-512 and v[1]>=-508 and max(p[0],q[0])<min(u[0],v[0]),
             "WET_CHAIN",(p,q,u,v))
    need(len(islands)==2 and convex_clear(*islands),"ISLE_MERGE")
    for ps in islands:
        need(convex_clear(ps,band,1),"ISLE_CUT",bounds(ps))
        for x,y in ps:
            need(all((b[0]-a[0])*(y-a[1])-(b[1]-a[1])*(x-a[0])>0 for a,b in ring(POOL)),
                 "ISLE_SHORE",(x,y))
        need(convex_clear(ps,corners(SLAB.rect),1),"ISLE_PIER")
    for p in PIERS+ABUTMENTS:
        need(convex_clear(p.xy,band,1) and p.top==SLAB.z and p.z<=water_at(0,"bed_m")
             and inside(p.rect,SLAB.rect),"PIER_CUT",p.id)
    north,south=ABUTMENTS
    need(north.rect[1]==SLAB.rect[1] and south.rect[3]==SLAB.rect[3]
         and north.rect[3]<=bounds(POOL)[1] and south.rect[1]>=bounds(POOL)[3]
         and all(not overlap(p.rect,q.rect) for p in PIERS for q in ABUTMENTS),"ABUT_BANK")
    central=min(p.rect[1] for p in PIERS if p.pos[1]>BRY)-max(p.rect[3] for p in PIERS if p.pos[1]<BRY)
    for a,b,p in WALLS:
        need(all(convex_clear(p.xy,chan) for chan in channel_panels()),"WALL_WET",p.id)
    for k,tower in (("INTAKE","A_W4"),("OUTLET","A_E5")):
        lintel=next(p for p in BY_KEY[tower] if p.shape=="culvert")
        need(lintel.z-flood[k]>=1 and lintel.row["size_mm"][1]>=quant(WET[k]["width_m"]),"WATER_GATE",k)
    slab,res,_=C["hydraulic_crossings"]["KITCHEN/OUTLET"]
    low=min(mix(CHEF[2],CHEF[3],5/(CHEF[3][1]-CHEF[2][1]))[2],CHEF[2][2])
    food=low-slab-water_at(CHEF[2][0]-2,"flood_m")
    need(food>=res,"FOOD_WET",food)
    for p in FOOD_BEARINGS:
        need(abs(p.top-(chef_deck(p.rect[1])-slab))<=.000501 and
             abs(p.pos[1]-CHEF[2][1])-.7>=5.3-EPS,"BRIDGE_BEARING",p.id)
    return dict(free=min_free,centre=soffit-flood["ZI_LAKE"],head=normal["H06"]-normal["H07"],
                flood=flood["H06"]-flood["H07"],depth=min(normal[k]-beds[k] for k in STATIONS),
                gap=central,food=food,isle=min(-514.5-bounds(islands[1])[3],bounds(islands[0])[1]+505.5))



NORTH_WALL=next(o for a,b,o in WALLS if [a,b]==N_CAP)


def check_paths(routes, closed=False):
    need(routes["西入宫苑"][0]==routes["东入六军"][0]==FORK and
         FORK[1]>RISES[0].start and FORK[1]<AXIS[-1][1] and routes["西入宫苑"][1][0]<0<
         routes["东入六军"][1][0] and routes["巡天柱"][0] in routes["东入六军"],"FORK")
    need(ROAD["KITCHEN"]["points"][0][0]>pt("A_E1")[0] and routes["天厨出门"][-1]==CHEF[0]
         and CHEF[-1]==pt("I04") and GAL[-1]==pt("I05"),"SIDE_SEAM")
    need("内厨膳道" not in routes and PUBLIC[-1][1]>pt("A_GATE")[1],"KITCHEN_SHORTCUT")
    # 净带也查转折处的方形外包。按纵坡在每个障碍投影前后端取路面值。
    blockers=[p for p in PIECES if p.shape not in ("floor","deck","smallbridge","flight","landing","relief")]
    def clear_strip(poly,k,a,b,clearance):
        bb=bounds(poly)
        dx,dy=b[0]-a[0],b[1]-a[1]
        length2=dx**2+dy**2
        for p in blockers:
            if not overlap(bb,p.rect):
                continue
            if length2:
                stations=[((x-a[0])*dx+(y-a[1])*dy)/length2 for x,y in p.xy]
                zs=[a[2]+(b[2]-a[2])*max(0,min(1,u)) for u in (min(stations),max(stations))]
            else:
                zs=[a[2]]
            if p.top>min(zs)+EPS and p.z<max(zs)+clearance-EPS:
                need(convex_clear(p.xy,poly),"SIDE_HIT",(k,a,b,p.id))
    maximum=0
    for k,route in list(routes.items())+list(enumerate(LANES))+[("I05",GAL),("I04",CHEF),("前场",PUBLIC)]:
        w=4 if k in ("I04","I05") else 3.2
        clearance=PORT[k]["clear_m"] if k in ("I04","I05") else 2.4
        for joint in route[1:-1]:
            clear_strip(corners(box(*joint[:2],w,w)),k,joint,joint,clearance)
        for a,b in pairwise(route):
            outline=corridor(a,b,w)
            grade=100*abs(a[2]-b[2])/distance(a,b)
            limit=PORT[k]["grade_max_pct"] if k in ("I04","I05") else 38
            need(grade<=limit,"SIDE_GRADE",(k,grade))
            maximum=max(grade,maximum)
            clear_strip(outline,k,a,b,clearance)
    # 柱史与女史都接在御阶歇坪，不在斜踏面上开口。
    for tag,r in [("柱史",0),("女史",1),("四辅",3),("六甲",3)]:
        _,y,z=routes[tag][0]
        need(y+1.6<=RISES[r].finish+EPS and y-1.6>=RISES[r+1].start and z==RISES[r].high,
             "SIDE_LANDING",tag)
    # 闭锁测试实际封住御道。宫内仍有一条步行线可经西街到廊门，车驾不能借宽 4 m 的阁道。
    if closed:
        closed_polys=[GATE.leaf(i,0) for i in (-1,1)]
        need(all(not convex_clear(corners(box(0,pt("A_GATE")[1],3.2,9)),q) for q in closed_polys)
             and routes["西街"][1]==routes["廊门内接"][0] and routes["廊门内接"][-1]==GAL[0] and
             PORT["I05"]["width_m"]<VEH["width_m"]+2*VEH["margin_m"],"LOCK_DETOUR")
        raise Fault("GATE_LOCKED","车候门外，内廷步行可退西街入廊门")
    return maximum


def check_sight(rays):
    out=[]
    tower=BY_KEY["A_PILLAR"]
    need(bounds([q for p in tower for q in p.xy])==env("A_PILLAR") and
         max(o.top for o in tower)-min(o.z for o in tower)==LM["A_PILLAR"]["size_m"][2],"LOOKOUT")
    for a,b in rays:
        gaps=[]
        for h in HALLS.values():
            t=clip(a,b,h.ext)
            if t:
                gaps.append(min(mix(a,b,s)[2] for s in t)-h.z-h.peak)
        for p in YARDS:
            t=clip(a,b,p.rect)
            if t:
                gaps.append(min(mix(a,b,s)[2] for s in t)-p.top)
        need(all(g>0 for g in gaps),"RAY_HIT",gaps)
        out.append(min(gaps) if gaps else None)
    return out


def negatives(rows):
    result=[]
    def reject(code, desc, fn, *args):
        try:
            fn(*args)
        except Fault as exc:
            need(exc.code==code,"WRONG_FAULT",(code,exc))
            result.append((code,desc))
        else:
            raise Fault("FALSE_PASS",desc)
    a=copy.deepcopy(FACES)
    a["H06"].xyz=tuple(v+(i==0) for i,v in enumerate(a["H06"].xyz))
    reject("PORT_CENTRE","西接面中心东移 1 mm",check_ports,a)
    a=copy.deepcopy(FACES)
    a["I05"].right=(a["I05"].right[0],a["I05"].right[1]-1)
    reject("PORT_TANGENT","斜接面边缘少 1 mm",check_ports,a)
    reject("NORTH_BREACH","在北墙中线开 2.4 m 暗门",check_north,NORTH_WALL,[(0,2.4)])
    d=copy.copy(GATE)
    d.raw=3.6
    reject("CAR_SIDE","门洞收至 3.6 m，扣双扇后车体各侵入 0.10 m",check_drive,d)
    reject("CAR_TOP","压门梁至 5.70 m，俯仰后仅余 0.45 m",check_drive,GATE,5.7)
    ob=copy.deepcopy(BY_KEY["A_BED"][2])
    ob.xy=corners(box(1.8,-434.025,1.15,1.15))
    reject("CAR_HIT","将天床灯柱移入南街，侵入扫掠带",check_drive,GATE,None,ob)
    reject("GATE_LOCKED","闭门拒车，另实查西街步行可退廊门",check_paths,ROUTES,True)
    r=copy.deepcopy(RISES)
    r[-1].tread=.32
    reject("RISER","正陛踏深缩至 320 mm，坡度 39.063%",check_steps,r)
    doors=copy.deepcopy(F.doors)
    for p in doors[0].leaves:
        p.xy=[(x,y-.4) for x,y in p.xy]
    reject("RITE_CROSS","南扇尖前移 400 mm，内座横路余 2.720 m",check_ritual,doors)
    reject("THRONE_ENTRY","御案回退 2.5 m，坛阶前仅余 0.450 m",check_throne,H.y-1.65)
    desk=next(p for p in GARDENS[0].furnishings if p.label=="星案")
    reject("USE_EDGE","西阁星籍案东移 1.2 m，挤占藏卷柜旁的可达站位",furniture_access,GARDENS[:1],
           {desk.id:box(desk.pos[0]+1.2,desk.pos[1],3,1)})
    q=copy.deepcopy(ROUTES)
    q["东入六军"][0]=(0,-572,BRZ)
    reject("FORK","东支脱离北桥头分流坪基点 1 m",check_paths,q)
    reject("BRIDGE_WET","梁底降至 −1.100，压入桥心汛水 0.100 m",check_water,-1.1)
    reject("ISLE_CUT","西洲北移 8 m，侵入连续水带",check_water,None,
           [[(x,y-8) for x,y in ISLANDS[0]],ISLANDS[1]])
    reject("WATER_LINK","内湖向南直串天河，绕开出水口",check_water,None,ISLANDS,("ZI_LAKE","TJ"))
    z={k:pt(k)[2] for k in FLOW}
    z["OUTLET"]=-1.21
    reject("REVERSE","东出水面抬至 −1.210，东西倒坡",check_water,None,ISLANDS,None,z)
    for name,field,value,desc in [
        ("GROUP","fade_group","FG_TG_A_FIVE_01_FLOOR","帝居台面错挂五帝内座"),
        ("COORD","world_cm",[rows[0]["world_cm"][0]+.1,*rows[0]["world_cm"][1:]],"物件 X 单移 1 mm"),
        ("CAMERA","camera_rule","RoofShadow","承重地面随顶消隐")]:
        reject(name,desc,check_objects,[dict(rows[0],**{field:value})]+rows[1:])
    return result


def validate(rows):
    stats=dict(objects=check_objects(rows),error=check_ports(FACES),aisle=check_rooms(),
               doors=check_doors(),stop=check_north(NORTH_WALL,[]),steps=check_steps(RISES),
               vehicle=check_drive(),water=check_water(),slope=check_paths(ROUTES),ritual=check_ritual(F.doors),
               sight=check_sight(SIGHT),throne=check_throne())
    stats["access"]=furniture_access(HALLS.values())
    stats["negatives"]=negatives(rows)
    return stats



# ---------- SVG 绘图。坐标、字高、线宽均为纸面 mm，禁用视图变换和遮字白底 ----------
INK="#183946"
DARK="#0c3040"
SAGE="#456b66"
TEAL="#11685e"
MINT="#d8e9de"
GOLD="#9c6b28"
SAND="#f4e6c8"
RUST="#a23f30"
PINK="#f3ddd1"
WATER="#bddfe4"
BLUE="#166783"
PALE="#e9f0ed"
LINE="#a4b6af"
PAPER="#f5f4ec"
WHITE="#fffefa"
FAINT="#c3ceca"
PURPLE="#605278"
TILE_INK="#244d52"
ESC=html.escape


def number(x):
    return fmt(x,6)


def xystr(p):
    return " ".join(number(a) for a in p)


def estimate(t,size):
    return size*sum(.71 if c.isascii() and c!=" " else .38 if c==" " else 1.06 for c in str(t))


def around(r):
    ix,iy,ex,ey=[math.floor(v/30) for v in r]
    for i in range(ix,ex+1):
        for j in range(iy,ey+1):
            yield i,j


class Plot:
    """只使用两种等距映射。turn 沿桥纵轴展开，北朝纸左，东朝纸上。"""
    def __init__(self, scale, point, anchor, turn=False):
        self.s=scale
        self.turn=turn
        a,b=self.orient(point)
        self.tx,self.ty=anchor[0]-a*scale,anchor[1]-b*scale

    def orient(self,p):
        return (p[1],-p[0]) if self.turn else (p[0],p[1])

    def __call__(self,p):
        a,b=self.orient(p)
        return self.tx+a*self.s,self.ty+b*self.s

    def path(self,pts):
        return [self(p) for p in pts]

    def rect(self,bb):
        return bounds(self.path(corners(bb)))

    def attr(self,p):
        return (f' data-object="{p.id}" data-map="{xystr((self.s,self.tx,self.ty,int(self.turn)))}"'
                f' data-parent="{p.key}" data-kind="{p.shape}"')


class Plate:
    def __init__(self, no, w, h, title, subtitle, index):
        self.no=no
        self.w,self.h=w,h
        self.sid=PAPER_IDS[no-1]
        self.ids=set()
        self.n=0
        self.active=False
        self.out=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}mm" height="{h}mm" '
                  f'viewBox="0 0 {w} {h}" role="img" lang="zh-CN" aria-labelledby="ti de">',
                  f'<title id="ti">{self.sid}　{ESC(title)}</title>',
                  f'<desc id="de">{ESC(subtitle)}。{ESC(index)}。图签每单位一毫米，放样表 {DIGEST[:12]}。</desc>',
                  '<style>text{font-family:"Microsoft YaHei","SimHei",sans-serif}'
                  'polygon,polyline,rect{stroke-linejoin:round;stroke-linecap:round}</style>']
        self.start("sheet",(0,0,w,h))
        self.rect((0,0,w,h),PAPER)
        self.rect((0,0,w,70),DARK)
        self.rect((17,15,21,55),"#d5a259")
        self.text(33,33,title,21,WHITE,"start",True)
        self.text(34,55,subtitle,8.2,"#c4dfda","start")
        self.text(w-306,30,index,8.4,"#e9c781","end",True)
        self.text(w-306,54,f"K8    /    天宫   ·   紫微宫与内湖       PAL    /    {w} × {h} mm       {DIGEST[:12]}",7.2,WHITE,"end")
        self.rect((w-276,11,w-20,59),"#194654","#69898a",.45)
        self.text(w-148,43,self.sid,20,"#ffde9c","middle",True)
        self.rect((0,h-30,w,h),DARK)
        self.text(19,h-11,"北 ↑    +X 东   /   +Y 南   /   +Z 上        标高与世界坐标 m    ·    构件及分段 mm    ·    原幅 100% 量取",7.2,WHITE,"start",True)
        self.text(w-20,h-11,f"L_TG_ZiWei     /     施工放样   ·   单件取底心     /     {self.sid}     /     0{no}   OF   04",7.2,"#efd094","end",True)

    def start(self, name, bb):
        if self.active:
            self.finish()
        self.bb=bb
        self.pending=[]
        self.obstacles=collections.defaultdict(list)
        self.taken=[]
        self.out.append(f'<g id="{name}" data-panel="{xystr(bb)}">')
        self.active=True

    def panel(self,x,y,w,h,title,right="",accent=TEAL):
        self.n+=1
        self.start("panel"+str(self.n),(x,y,x+w,y+h))
        self.rect(self.bb,WHITE,LINE,.55,"frame")
        self.rect((x+.4,y+.4,x+w-.4,y+25),PALE)
        self.rect((x+.4,y+.4,x+4.4,y+25),accent)
        self.text(x+12,y+17.2,f"{self.n:02}",9,accent,"start",True)
        self.text(x+33,y+17.5,title,9.2,INK,"start",True)
        if right:
            self.text(x+w-10,y+17,right,6.2,accent,"end",True)
        return self.bb

    def finish(self):
        for item in self.pending:
            self.locate(*item)
        self.out.append("</g>")
        self.active=False

    def svg(self):
        self.finish()
        expected={p.id for p in PIECES if p.row["sheet"]==self.sid}
        need(expected==self.ids,"NOT_DRAWN",sorted(expected^self.ids)[:30])
        return "\n".join(self.out+["</svg>",""])

    def mark(self,a,b,width):
        for t in around(pad(bounds([a,b]),width/2)):
            self.obstacles[t].append((a,b,width/2))

    def style(self,points,ink,sw,role,dash):
        if not ink or ink=="none":
            return ' stroke="none"'
        for a,b in pairwise(points):
            self.mark(a,b,sw)
        d=f' stroke-dasharray="{dash}"' if dash else ''
        return f' stroke="{ink}" stroke-width="{number(sw)}" data-check="{role}"'+d

    def rect(self,bb,fill="none",ink=None,sw=.45,role="frame",dash=""):
        x,y,u,v=bb
        need(u>=x and v>=y,"NEG_RECT",bb)
        sty=self.style(corners(bb)+[(x,y)],ink,sw,role,dash)
        self.out.append(f'<rect x="{number(x)}" y="{number(y)}" width="{number(u-x)}" '
                        f'height="{number(v-y)}" fill="{fill}"{sty}/>')

    def poly(self,pts,fill="none",ink=INK,sw=.45,role="building",dash="",piece=None,plot=None):
        pts=list(pts)
        sty=self.style(pts+[pts[0]],ink,sw,role,dash)
        meta=caption=""
        if piece:
            need(piece.id not in self.ids and piece.row["sheet"]==self.sid,"DRAW_ID",piece.id)
            self.ids.add(piece.id)
            meta=plot.attr(piece)
            caption=f'<title>{piece.id}　{ESC(piece.row["name"])}　{cat(piece.row["size_mm"],"×")} mm</title>'
        coords=" ".join(number(x)+","+number(y) for x,y in pts)
        self.out.append(f'<polygon points="{coords}" fill="{fill}"{sty}{meta}>{caption}</polygon>')

    def line(self,pts,col=INK,sw=.45,role="visible",dash=""):
        pts=list(pts)
        sty=self.style(pts,col,sw,role,dash)
        coords=" ".join(number(x)+","+number(y) for x,y in pts)
        self.out.append(f'<polyline points="{coords}" fill="none"{sty}/>')

    def seg(self,a,b,*args):
        self.line([a,b],*args)

    def circle(self,x,y,r,fill,ink=INK,sw=.4,role="symbol"):
        self.poly(ellipse(x,y,r*2,r*2),fill,ink,sw,role)

    def arrow(self,a,b,col=TEAL,sw=.7,size=3,role="flow"):
        self.seg(a,b,col,sw,role)
        self.tip(a,b,col,size)

    def tip(self,a,b,col=TEAL,size=3):
        d=distance(a,b)
        dx,dy=[(b[i]-a[i])/d*size for i in (0,1)]
        x,y=b
        self.poly([b,(x-dx+.42*dy,y-dy-.42*dx),(x-dx-.42*dy,y-dy+.42*dx)],col,col,.16,"tip")

    def text(self,x,y,value,size=5.6,col=INK,anchor="middle",bold=False):
        t=str(value)
        need(t and t.strip(),"BLANK")
        self.out.append(f'<text x="{number(x)}" y="{number(y)}" font-size="{number(size)}" fill="{col}" '
                        f'text-anchor="{anchor}" font-weight="{700 if bold else 400}">{ESC(t)}</text>')
        width=estimate(t,size)
        a=x-{"middle":.5,"end":1,"start":0}[anchor]*width
        self.taken.append((a-1,y-1.20*size-1,a+width+1,y+.42*size+1))

    def tag(self,point,text,size=5.1,col=RUST,offsets=(),limit=50,leader=True):
        self.pending.append((point,text,size,col,offsets,limit,leader))

    def locate(self,point,text,size,col,offsets,limit,leader):
        # 仅在空白处放字，不遮线。引线允许跨细轴线，不能穿过先放的字。
        w=estimate(text,size)+1.5
        def choices():
            yield from offsets
            if not offsets:
                yield (0,0)
            for radius in range(5,limit+1,3):
                for theta in (-90,90,0,180,-45,-135,45,135,-65,65,-115,115,-25,25,-155,155):
                    yield (cos(radians(theta))*radius,sin(radians(theta))*radius)
        for dx,dy in choices():
            x,y=point[0]+dx,point[1]+dy
            r=box(x,y,w+1.2,size*1.65+2)
            if not inside(r,pad(self.bb,-1.5)) or any(overlap(r,q) for q in self.taken):
                continue
            if any(clip(a,b,pad(r,sw)) for cell in around(r) for a,b,sw in self.obstacles[cell]):
                continue
            if leader and hypot(dx,dy)>4:
                t=clip(point,(x,y),r)
                if t and t[0]>.04:
                    end=mix(point,(x,y),t[0])
                    if any(clip(point,end,r) for r in self.taken):
                        continue
                    self.seg(point,end,col,.28,"leader")
                    self.circle(*point,.55,col,col,.12)
            self.text(x,y+size*.35,text,size,col,"middle",True)
            return
        raise Fault("NO_LABEL_SLOT",(self.sid,self.n,text,point))

    def notes(self,x,y,lines,dy=12,size=5.8,col=INK):
        for i,v in enumerate(lines):
            self.text(x,y+i*dy,v,size,col,"start")

    def table(self,x,y,widths,rows,pitch=14,size=5.5,accent=TEAL):
        span=sum(widths)
        for i,row in enumerate(rows):
            need(len(row)==len(widths),"TABLE",row)
            y0=y+i*pitch
            self.rect((x,y0,x+span,y0+pitch),accent if not i else (PALE if i%2==0 else "#faf8f0"))
            a=x
            for j,(w,v) in enumerate(zip(widths,row)):
                color=WHITE if not i else (accent if j==0 else INK)
                self.text(a+3,y0+pitch/2+size*.35,str(v),size,color,"start",i==0 or j==0)
                a+=w

    def bar(self,x,y,s,m=10):
        for i in range(4):
            self.rect((x+i*s*m/4,y,x+(i+1)*s*m/4,y+2.5),INK if i%2==0 else WHITE,INK,.32,"scale")
        for i in (0,2,4):
            self.text(x+i*s*m/4,y-2.5,fmt(m*i/4)+(" m" if i==4 else ""),4.4,INK,"middle",True)

    def north(self,x,y):
        self.text(x,y-14,"N",6.5,TEAL,"middle",True)
        self.poly([(x-5,y+8),(x,y-10),(x+5,y+8),(x,y+5)],WHITE,TEAL,.5,"north")
        self.poly([(x-5,y+8),(x,y-10),(x,y+5)],TEAL,TEAL,.25,"north")



    def dimh(self,x1,x2,y,label,col=GOLD,size=4.8,offset=0):
        self.seg((x1-1.8,y),(x2+1.8,y),col,.27,"dim")
        for x in (x1,x2):
            self.seg((x-1.2,y+1.5),(x+1.2,y-1.5),col,.55,"dim")
        self.text((x1+x2)/2+offset,y-2.15,label,size,col,"middle",True)

    def dimv(self,y1,y2,x,label,col=GOLD,size=4.8,side=-1):
        self.seg((x,y1-1.8),(x,y2+1.8),col,.27,"dim")
        for y in (y1,y2):
            self.seg((x-1.3,y+1.5),(x+1.3,y-1.5),col,.55,"dim")
        self.text(x+2.5*side,(y1+y2)/2+size*.35,label,size,col,"end" if side<0 else "start",True)

    def bubble(self,x,y,label):
        self.circle(x,y,5.2,WHITE,RUST,.38,"axis")
        self.text(x,y+1.53,label,4.4,RUST,"middle",True)


def make_axes(s,t,h,compact=False):
    l,u,r,b=t.rect(h.ext)
    xs=[t((h.x+x,h.y))[0] for x in h.xs]
    ys=[t((h.x,h.y+y))[1] for y in h.ys]
    for i,x in enumerate(xs):
        s.seg((x,u-3),(x,b+3),"#b6a68b",.24,"axis","4 1.5 .7 1.5")
        s.seg((x,u-14),(x,u-22),GOLD,.24,"dim")
        s.bubble(x,u-8.6,i+1)
    for j,y in enumerate(ys):
        s.seg((l-3,y),(r+3,y),"#b6a68b",.24,"axis","4 1.5 .7 1.5")
        s.seg((l-14,y),(l-20,y),GOLD,.24,"dim")
        s.bubble(l-8.6,y,chr(65+j))
    for a,d in pairwise(xs):
        s.dimh(a,d,u-20,str(round((d-a)*1000/t.s)),size=4.1 if compact else 4.6,
               offset=-8 if compact and a<t(h.centre)[0]<d else 0)
    for a,d in pairwise(ys):
        s.dimv(a,d,l-19,str(round((d-a)*1000/t.s)),size=4.1 if compact else 4.6)
    if not compact:
        for x in (l,r):
            s.seg((x,u-34),(x,u-3),GOLD,.24,"dim")
        for y in (u,b):
            s.seg((l-41,y),(l-3,y),GOLD,.24,"dim")
        s.dimh(l,r,u-32,"檐外  "+str(quant(round(h.l,5))))
        s.dimv(u,b,l-40,str(quant(round(h.w,5))))
        # 剖切符号置于两端，室内不拉断面线穿过物件。
        x,y=t(h.centre)
        for sign,edge in ((1,r),(-1,l)):
            s.seg((edge+5*sign,y),(edge+11*sign,y),RUST,.75,"cut")
            s.arrow((edge+11*sign,y),(edge+11*sign,y-7),RUST,.61,2.6,"cut")
            s.text(edge+11*sign,y+7,"A",4.7,RUST,"middle",True)
        for sign,edge in ((1,b),(-1,u)):
            s.seg((x,edge+sign*2),(x,edge+sign*10),RUST,.7,"cut")
            s.arrow((x,edge+sign*10),(x+7,edge+sign*10),RUST,.6,2.5,"cut")
            s.text(x-6,edge+sign*10+1.7,"B",4.7,RUST,"middle",True)


def blend_poly(pts,f):
    l,u,r,b=bounds(pts)
    return [mix(((l+r)/2,(u+b)/2),p,f) for p in pts]


def footprint(s,t,p,detail=True):
    """图上主轮廓与放样单件一一对应。无描边空占位。"""
    k=p.shape
    q=t.path(p.xy)
    x,y=t(p.pos)
    l,u,r,b=bounds(q)
    w,h=r-l,b-u
    fill,ink,sw,dash=SAND,GOLD,.48,""
    role="building"
    if k in ("floor","deck"):
        fill,ink,sw="#f2ebd9",SAGE,.66
    elif k=="roof":
        fill,ink,sw,dash="none",PURPLE,.52,"4 2 1 2"
        role="projection"
    elif k in ("lintel","header"):
        fill,ink,sw,dash="none",PURPLE,.35,"2 1"
        role="projection"
    elif k in ("wall","abut","tower","citywall","pier","bearing"):
        fill,ink,sw=("#49665f" if k!="pier" else "#77908c"),INK,.72
        role="cut"
    elif k in ("sill","landing","smallbridge","step","flight"):
        fill,ink,sw="#ecdfc3",GOLD,.35
    elif k in ("window","basin","clock"):
        fill,ink=WATER,BLUE
    elif k in ("post","goldpost","screen","seat","bed","rack","watch"):
        fill,ink="#ddc29c","#704529"
    elif k in ("leaf","rail"):
        fill,ink="#bc5942","#7f3324"
    elif k in ("throne","stove","drum","incense"):
        fill,ink,sw=PINK,RUST,.59
    elif k in ("dias","oct","altar","flush","relief"):
        fill,ink,sw="#cde3db",TEAL,.5
    elif k in ("lamp","pendant","urn"):
        fill,ink="#f3c871","#7a4b13"
    elif k in ("island","tree"):
        fill,ink=MINT,TEAL
    elif k=="culvert":
        fill,ink,dash="none",BLUE,"3 1"
    s.poly(q,fill,ink,sw,role,dash,p,t)
    if not detail:
        return
    # 低尺度时保留外廓，放大图再分肩、台口、格眼和火眼。
    if k in ("post","goldpost"):
        if k=="goldpost":
            s.circle(x,y,.455*t.s,SAND,GOLD,.34,"column")
        s.circle(x,y,(.26 if k=="post" else .32)*t.s,RUST,INK,.35,"column")
        s.circle(x,y,.095*t.s,"#f8de9d",RUST,.15,"column")
    elif k=="tree":
        for a in range(0,360,60):
            s.circle(x+w*.19*cos(radians(a)),y+h*.19*sin(radians(a)),w*.24,"#b5d4bc",SAGE,.29,"garden")
        s.circle(x,y,w*.15,"#779d88",SAGE,.32,"garden")
    elif k=="window":
        for i in range(1,9):
            v=l+i*w/9
            s.seg((v,u),(v,b),BLUE,.28,"mullion")
    elif k in ("desk","bed","seat","screen","rack"):
        s.rect(pad((l,u,r,b),-min(w,h)*.13),"none",ink,.26,"detail")
        if k=="rack":
            n=max(3,round(max(w,h)/t.s/.64))
            for i in range(1,n):
                a=l+i*w/n
                c=u+i*h/n
                s.seg(*(((a,u),(a,b)) if w>h else ((l,c),(r,c))),ink,.26,"detail")
        elif k=="bed":
            s.rect((l+w*.09,u+h*.16,l+w*.27,b-h*.16),WHITE,ink,.27,"detail")
        elif k=="desk":
            for a in (l+w*.12,r-w*.12):
                for v in (u+h*.27,b-h*.27):
                    s.circle(a,v,min(w,h)*.055,ink,ink,.16,"detail")
    elif k=="stove":
        for a,v in ((l+.27*w,y),(r-.27*w,y)) if w>h else ((x,u+.27*h),(x,b-.27*h)):
            s.circle(a,v,min(w,h)*.39,INK,RUST,.5,"detail")
            s.circle(a,v,min(w,h)*.29,"#ba9173",INK,.35,"detail")
    elif k in ("incense","drum","lamp","pendant","urn","clock"):
        s.circle(x,y,min(w,h)*.32,WHITE,ink,.34,"detail")
        s.circle(x,y,min(w,h)*.16,ink,ink,.18,"detail")
        if k=="incense":
            for a in (-90,30,150):
                s.circle(x+w*.36*cos(radians(a)),y+h*.36*sin(radians(a)),w*.058,ink,ink,.12)
    elif k in ("dias","altar","flush","throne","oct","basin"):
        for a in (.84,.68):
            s.poly(blend_poly(q,a),"none",ink,.33,"detail")
    elif k in ("step","flight","relief"):
        n=FLIGHTS[p.id].count if k=="flight" else (20 if k=="relief" else 5 if p.key=="A_HOME" else 4)
        for i in range(1,n):
            if t.turn:
                s.seg((l+i*w/n,u),(l+i*w/n,b),ink,.22,"stair")
            else:
                s.seg((l,u+i*h/n),(r,u+i*h/n),ink,.22,"stair")
    elif k=="rail":
        for i in range(59):
            if t.turn:
                s.seg((l+i*w/58,u),(l+i*w/58,b),GOLD,.34,"detail")
            else:
                s.seg((l,u+i*h/58),(r,u+i*h/58),GOLD,.34,"detail")
    elif k=="deck":
        for i in range(1,58):
            s.seg((l+i*w/58,u),(l+i*w/58,b),LINE,.26,"paving")


def swings(s,t,d):
    for side in (-1,1):
        axis=t(d.leaf(side,0)[0])
        s.poly(t.path(d.leaf(side,0)),"none",RUST,.38,"leaf","2 1")
        s.line([t(d.leaf(side,radians(i))[1]) for i in range(0,91,2)],RUST,.47,"leaf","2 1")
        s.circle(*axis,.06*t.s,RUST,INK,.22)
        s.tip(t(d.leaf(side,radians(83))[1]),t(d.leaf(side,pi/2)[1]),RUST,1.8 if t.s<=10 else 3)


def hall_plan(s,h,t,compact=False):
    items=[p for p in h.items if not p.row["fade_group"].endswith("_STAIR") and p.row["sheet"]==s.sid]
    floor=next(p for p in items if p.shape=="floor")
    footprint(s,t,floor)
    s.rect(t.rect(h.core),"#fffbef")
    if h.wide:
        s.rect(t.rect((h.x-4,h.y-h.b,h.x+4,h.y+h.b)),"#e4efe6")
    if h is H:
        for lane in throne_lanes():
            for p,q in pairwise(lane):
                s.poly(t.path(corridor(p,q,2.8)),"#cfe6dd",None)
            for p in lane[:-1]:
                s.rect(t.rect(box(*p,2.8,2.8)),"#cfe6dd")
    make_axes(s,t,h,compact)
    order={"floor":0,"wall":1,"sill":2,"window":3,"lintel":4,"leaf":6,"roof":12}
    for p in sorted(items,key=lambda v:(order.get(v.shape,8),v.z)):
        if p is not floor:
            footprint(s,t,p)
    if h is H:
        for lane in throne_lanes():
            s.line(t.path(lane),TEAL,.49,"walk","4 2")
        s.tip(t((0,h.y-.625)),t((0,h.y-2.1)),TEAL,3.2)
        a,b=t((0,h.y-2.1))[1],t((0,h.y+.85))[1]
        x=t((5.15,h.y))[0]
        for yy in (a,b):
            s.seg((t((2.65,h.y))[0],yy),(x+2,yy),GOLD,.32,"dimension")
        s.dimv(a,b,x,str(round(check_throne()*1000)),RUST,5.3,1)
    for d in h.doors:
        swings(s,t,d)
        pos=t(d.centre)
        sign=d.normal[1]
        s.tag(pos,d.code,4.3 if compact else 5.3,RUST,[(0,sign*t.s*(d.raw*.5+1.0)),(0,sign*7)],45)
    for p in items:
        if p.shape=="window":
            v=1 if p.pos[1]>h.y else -1
            s.tag(t(p.pos),p.label,4.1 if compact else 4.8,BLUE,[(0,v*12),(0,v*20)],42)
        elif p.label and p.shape!="leaf" and p.shape!="window" and (not compact or p.shape=="desk"):
            s.tag(t((p.pos[0]-3.25,p.pos[1]) if p.shape=="dias" else p.pos),p.label,4.5 if compact else (6.4 if t.s>=18 else 5.1),TEAL,limit=100)
    if h is F:
        south,north=h.doors
        a,b=north.leaves[1].rect[3],south.leaves[1].rect[1]
        s.dimv(t((h.x,a))[1],t((h.x,b))[1],t((h.x+5.1,h.y))[0],str(round((b-a)*1000)),RUST,4.2,1)
    for p in h.furnishings:
        if p.label or compact:
            continue
        nm=p.row["name"]
        if nm in ("西寝榻","东读书榻","玄纹御屏","当值告牌","换班铜鼓","报时铜钟","检档梯",
                  "尚书批红官印座","当庭核证长凳","封账屏","洗釜槽","清水瓮"):
            s.tag(t(p.pos),nm,5.1,SAGE,limit=82)
        elif nm in ("诏令封发台","平刑核卷玉简台","赈粮契勾稽台","收文勘印案","退文匣案","公牍交割案"):
            s.tag(t(p.pos),nm,4.7,SAGE,limit=72)
        elif any(a in nm for a in ("双釜灶 1","切配案 1","调羹料架 1","架 西1","柜 西1")):
            s.tag(t(p.pos),nm.replace(" 西1","").replace(" 1",""),4.8,SAGE,limit=76)
    if not compact:
        where=t((h.x-(h.a-1.8),h.y+h.b+2.1))
        s.tag(where,f"廊净 {round(h.aisle*1000)}",4.7,TEAL,limit=60,leader=False)
        s.tag(t((h.x,h.y+1.3)),"明间挑空",5.2 if t.s<18 else 8.2,TEAL,limit=115,leader=False)



# ---------- 立剖。下檐梁底、抬梁、剖切顶面在各自的实际标高 ----------
def roof_form(s,x,y,span,rise,scale,cut=False,over=0,hip=.56):
    """y 为檐口下缘，轮廓按左右两坡举折，屋架不以矩形包络代替。"""
    half=span/2
    e=scale
    ridge=y-rise
    q=half*hip
    left=[(x-half,y-e*.62),(x-half*.85,y-e*.69),(x-(q+half)*.5,ridge+rise*.65),
          (x-q,ridge+e*.31)]
    outline=left+[(2*x-u,v) for u,v in reversed(left)]+[(x+half-.5*e,y)]
    if over:
        outline+=[(x+over,y),(x+over,y-.96*e),(x-over,y-.96*e),(x-over,y)]
    outline+=[(x-half+.5*e,y)]
    s.poly(outline,"#e4e9df" if cut else TILE_INK,INK,.7,"cut" if cut else "building")
    for k in (-1,1):
        s.line([(x+k*(q-.2*e),ridge+.33*e),(x+k*(q+.5*e),ridge+.19*e),
                (x+k*(q+.57*e),ridge),(x+k*(q-.3*e),ridge+.07*e)],GOLD,.72,"ridge")
    s.rect((x-q,ridge+.07*e,x+q,ridge+.34*e),GOLD,INK,.36,"ridge")
    # 每条瓦垄截止于实际举折坡面，不能伸到悬山外。
    for i in range(1,7):
        t=i/7
        level=ridge+.32*e+(rise-1.06*e)*t
        hits=[mix(a,b,(level-a[1])/(b[1]-a[1]))[0] for a,b in pairwise(left)
              if min(a[1],b[1])<level<=max(a[1],b[1])]
        if hits:
            edge=max(hits)
            s.seg((edge,level),(2*x-edge,level),SAGE if cut else "#628080",.22,"tile")
    if cut:
        for k in (-1,1):
            s.seg((x,ridge+.40*e),(x+k*half*.87,y-.4*e),GOLD,.58,"beam")
            s.seg((x+k*half*.42,y-.3*e),(x+k*half*.42,ridge+rise*.48),INK,.57,"beam")
    else:
        for i in range(-9,10):
            a=i/10
            s.seg((x+a*q,ridge+.37*e),(x+a*half,y-e*.65),"#79908d",.2,"tile")
    for a,b in ([(-half+e*.45,-over),(over,half-e*.45)] if over else [(-half+e*.45,half-e*.45)]):
        s.seg((x+a,y-.22*e),(x+b,y-.22*e),GOLD,.48,"eave")


def upright(s,x,y,h,e,cut=False):
    s.rect((x-e*.26,y-h,x+e*.26,y),INK if cut else RUST,INK,.36,"post")
    s.rect((x-e*.42,y-e*.2,x+e*.42,y),SAND,INK,.45,"base")
    for i in range(3):
        z=y-h+e*(.2*i)
        a=e*(.8-.17*i)
        s.rect((x-a,z,x+a,z+e*.17),GOLD if i==0 else "#b88049",INK,.18,"bracket")


def projection(s,h,x,y,e,kind,caption=True):
    """南立面、A 横剖及 B 纵剖，剖到实物时按单件高度出轮廓。"""
    cross=kind=="B"
    cut=kind!="S"
    span=(h.w if cross else h.l)*e
    left,right=x-span/2,x+span/2
    axes=h.ys if cross else h.xs
    clear=h.clear*e
    raised=h.wide and not cross
    s.rect((left,y,right,y+.6*e),"#95a9a1",INK,.68,"cut")
    s.seg((left-4,y+.6*e),(right+4,y+.6*e),INK,.45,"ground")
    for j in range(round(span/(1.2*e))):
        xx=left+j*1.2*e
        s.seg((xx,y+.6*e),(xx+.47*e,y),SAGE,.24,"hatch")
    if kind=="S":
        d=h.doors[0]
        s.rect((x-h.a*e,y-h.clear*e,x+h.a*e,y-d.clear*e if not h.wide else y-h.cap*e),
               "#c49663",INK,.36,"beam")
        for sign in (-1,1):
            a=x+sign*d.raw/2*e
            stop=x+sign*(h.a+.24)*e
            s.rect((min(a,stop),y-h.cap*e,max(a,stop),y),"#f1dcb9",GOLD,.44,"building")
            pane=next(p for p in h.items if p.label==("C1" if sign<0 else "C2"))
            u=x+(pane.pos[0]-h.x)*e
            s.rect((u-1.2*e,y-3.6*e,u+1.2*e,y-e),WATER,INK,.42,"building")
            for k in range(-3,4):
                s.seg((u+k*.3*e,y-3.6*e),(u+k*.3*e,y-e),SAGE,.32,"mullion")
            s.rect((min(x,a),y-d.clear*e,max(x,a),y),RUST,INK,.44,"building")
            for j in range(3):
                s.circle(x+sign*.24*d.raw*e,y-e*(1.6+.6*j),.078*e,"#e8bd65",GOLD,.2)
        for a in axes:
            upright(s,x+a*e,y,clear,e)
        for a,b in pairwise(axes):
            if not (h.wide and a<0<b):
                s.rect((x+a*e,y-clear,x+b*e,y-clear+e*.22),GOLD,INK,.24,"beam")
        for p in h.items:
            if p.shape=="pendant":
                a=x+(p.pos[0]-h.x)*e
                s.seg((a,y-clear),(a,y-5.1*e),INK,.33,"lamp")
                s.poly(ellipse(a,y-4.91*e,.56*e,.62*e),"#eeb35e",RUST,.35,"lamp")
    else:
        for a in (axes[0],axes[-1]):
            upright(s,x+a*e,y,clear,e,True)
        if h.key in GOLDEN_POSTS:
            xs,yy=GOLDEN_POSTS[h.key]
            for a in ([-yy,yy] if cross else symmetry(xs)):
                u=x+a*e
                s.rect((u-.32*e,y-clear,u+.32*e,y),"#b39175",SAGE,.29,"projected")
                s.rect((u-.5*e,y-.24*e,u+.5*e,y),SAND,INK,.31,"projected")
                s.rect((u-.78*e,y-clear,u+.78*e,y-clear+.24*e),GOLD,SAGE,.39,"projected")
        if not cross or not h.back:
            for a in ([axes[1]] if cross else [axes[1],axes[-2]]):
                s.rect((x+(a-.24)*e,y-h.cap*e,x+(a+.24)*e,y),INK,INK,.64,"cut")
                s.rect((x+(a-.28)*e,y-h.cap*e,x+(a+.28)*e,y-(h.cap-.12)*e),GOLD)
        if cross:
            for d in h.doors:
                a=x+(d.centre[1]-h.y-.24*d.normal[1])*e
                s.rect((a-.24*e,y-max(h.clear,d.clear+.36)*e,a+.24*e,y-d.clear*e),INK,INK,.35,"beam")
        for p in h.furnishings:
            x1,y1,x2,y2=p.rect
            oncut=(x1<=h.x<=x2) if cross else (y1<=h.y<=y2)
            if not oncut:
                continue
            lo,hi=(y1-h.y,y2-h.y) if cross else (x1-h.x,x2-h.x)
            col=GOLD if p.shape not in ("dias","altar","flush") else TEAL
            if p.shape=="step":
                for i in range(5):
                    s.rect((x+(lo+.4*i)*e,y-(5-i)*.15*e,x+(lo+.4*i+.4)*e,y),SAND,col,.28,"fixture")
            else:
                s.rect((x+lo*e,y-(p.top-h.z)*e,x+hi*e,y-(p.z-h.z)*e),SAND,col,.39,"fixture")
    # B 剖位于仪门明间，直接剖到抬梁。A 剖同时画两翼低檐。
    soffit=y-clear-(.96*e if cross and h.wide else 0)
    roof_form(s,x,soffit,span,soffit-y+h.peak*e,e,cut,5.2*e if raised else 0,.12 if cross else .52)
    if cut:
        for a in (axes[0],axes[-1]):
            if cross and h.wide:
                s.rect((x+(a-.34)*e,soffit,x+(a+.34)*e,y-clear),GOLD,INK,.43,"beam")
        s.seg((left-5,y-h.cap*e),(right+5,y-h.cap*e),PURPLE,.6,"fade","5 1.5")
    s.dimv(soffit,y,left-7,"6560" if cross and h.wide else "5600",RUST,4.65)
    s.dimv(y-h.peak*e,y,right+6,str(quant(h.peak)),GOLD,4.45,1)
    if caption:
        label={"S":"南正立面","A":"A—A  东西横剖","B":"B—B  南北纵剖"}[kind]
        s.text(left,y+e*.6+11,label+"    /    Z +"+fmt(h.z)+"    脊 +"+fmt(h.z+h.peak),5.6,INK,"start",True)


def summary(s,h,x,y,w,small=False):
    tag= "  /  ".join(f"{d.code}  {quant(round(d.net,5))}×{quant(d.clear)}" for d in h.doors)
    s.notes(x,y,[f"{h.block}    地坪 +{fmt(h.z)}    梁下 5600    切顶 +{fmt(h.z+h.cap)}    四廊净 {round(h.aisle*1000)}",
                 f"{tag}    开足 90°    C1–C4  2400×2600    墙厚 480"],
            10.5 if small else 12,5.15 if small else 5.8,INK)


def altar_details(s,x,y):
    """用嵌石说明为何扇区在平面重叠却不发生三维碰撞。"""
    s.rect((x,y,x+716,y+151),"#f8f7ed",LINE,.36,"frame")
    s.text(x+10,y+16,"D1    /    南、中、北三方嵌礼石    ·    纵剖 1∶20",6.6,TEAL,"start",True)
    s.text(x+405,y+16,"D2    /    东西侧礼台    ·    横剖 1∶20",6.6,TEAL,"start",True)
    s.seg((x+389,y+9),(x+389,y+141),LINE,.3,"frame")
    sy=y+80
    s.rect((x+27,sy,x+360,sy+30),"#d8d1b7",INK,.52,"cut")
    for p in F.furnishings:
        if p.shape=="flush":
            lo=x+193+(p.rect[1]-F.y)*50
            hi=x+193+(p.rect[3]-F.y)*50
            s.rect((lo,sy,hi,sy+9),MINT,TEAL,.55,"cut")
            s.dimh(lo,hi,sy-19,"1550")
        if p.shape=="altar" and p.pos[0]>0:
            for i,off in enumerate((0,7,13)):
                s.rect((x+446+off,sy-(i+1)*7.5,x+666-off,sy-7.5*i),MINT,TEAL,.54,"cut")
            s.dimh(x+446,x+666,sy-36,str(p.row["size_mm"][0]))
    s.dimv(sy,sy+9,x+352,"180",RUST,4.7)
    s.seg((x+420,sy),(x+688,sy),INK,.7,"ground")
    s.dimv(sy-22.5,sy,x+438,"450",RUST)
    s.text(x+16,y+39,"北在左   /   每石 2800 × 1550 × 180，石间空 500",5.5,INK,"start")
    s.text(x+408,y+101,"三层各 150    ·    东西礼台上皮 +40.450",5.8,TEAL,"start",True)
    s.notes(x+12,y+127,["石面与地坪同为 +40.000。门下留 20，两排扇尖间净 3120。",
                          "浅纹刻入石面，通行带不凸起。"],13,5.6)
    s.notes(x+408,y+124,["两侧熏炉置礼台外侧，灯脚不伸入横路。",
                           "门宽 8400，双扇厚各 200，开足净 8000。"],14,5.6)


def office_details(s,x,y):
    s.rect((x,y,x+774,y+114),"#f5f5eb",LINE,.36,"frame")
    s.text(x+12,y+17,"D3    /    批红案与印座   1∶25",6.6,TEAL,"start",True)
    a=x+68
    s.rect((a,y+50,a+216,y+57),SAND,GOLD,.54,"building")
    for dx in (8,194):
        s.rect((a+dx,y+57,a+dx+14,y+90),SAND,GOLD,.54,"building")
    s.rect((a+158.4,y+43.6,a+185.6,y+50),MINT,TEAL,.51,"fixture")
    s.seg((a-16,y+90),(a+238,y+90),INK,.68,"ground")
    s.dimh(a,a+216,y+35,"5400")
    s.dimv(y+50,y+90,a-10,"1000",GOLD,4.6)
    s.text(a,y+104,"案面 +5.000，东端承印座 680 × 550 × 160",5.7,SAGE,"start")
    s.notes(x+359,y+29,["文书    横街北侧入 M1，西案勘印，堂上批红，东首封发。",
                          "分架    两侧各三架，柜背相隔 2220 供一人取卷，主路走外廊。",
                          "封顶    顶帽相对 +5400，檐灯底 +4600，门扇离地 20。",
                          "切顶    FG_TG_A_SHU_01_ROOF，仅切本院墙线上部。"],21,6.3,SAGE)


def sheet_strip(s,h,x,y,w,plh,eh,title,sc=10):
    # 柱网、立面与两剖共享一套坐标。宽向立剖分行，纵剖和开口表同排。
    s.panel(x,y,w,plh+3*eh,title,f"1∶{round(1000/sc)}   /   {h.key}")
    xc=x+w*.5+18
    yc=y+78+h.w*sc/2
    hall_plan(s,h,Plot(sc,h.centre,(xc,yc)))
    if h is F:
        altar_details(s,x+20,y+336)
    if h is SH:
        office_details(s,x+22,y+392)
    if h is LA:
        s.notes(x+28,y+470,["北门 M2 接两院横街，核验移卷后由西案收件，东案复核平刑玉简。",
                             "南侧长凳前留出问案位，复核堂中轴不作车马穿堂。"],17,6.45,SAGE)
    summary(s,h,x+15,y+plh-21,w)
    for i,k in enumerate("SAB"):
        top=y+plh+i*eh
        s.seg((x+8,top),(x+w-8,top),LINE,.36,"frame")
        projection(s,h,x+w*.5,top+eh-25,sc,k)
    s.north(x+w-26,y+58)


def steps_plan(s,t,ids):
    for p in PIECES:
        if p.id in FLIGHTS and RISES.index(FLIGHTS[p.id]) in ids:
            footprint(s,t,p)
        if p.shape in ("landing","relief") and any(p.key==("A_BR","A_ZHU","A_NV","A_FIVE","A_HOME")[i] for i in ids):
            footprint(s,t,p)


def draw_profile(s,r,x,y,e):
    pts=[(x+(r.start-a)*e,y-(z-r.low)*e) for a,z in r.profile()]
    end=pts[-1]
    s.poly(pts+[(end[0],y+4),(x,y+4)],"#e5d8bd",SAGE,.46,"cut")
    s.line(pts,INK,.58,"stair")
    s.line([(x,y-2),(end[0],end[1]-2)],RUST,.36,"grade","4 2")
    s.dimv(end[1],y,end[0]+7,str(quant(r.high-r.low)),RUST,4.5,1)
    s.dimh(x,end[0],y+16,str(round((r.start-r.finish)*1000)))
    s.text(x,y-10,"+"+fmt(r.low),5.4,TEAL,"start",True)
    s.text(end[0],end[1]-6,"+"+fmt(r.high),5.4,TEAL,"end",True)



def plate_two(stats):
    s=Plate(2,2340,2310,"北部山脊   /   帝居、五帝内座、四辅与六甲",
            "02    紫微宫    ·    盛唐高台木构    /    轴网揭顶、南立面、两向剖切与直上御阶",
            "帝居平面 1∶50     立剖与配殿 1∶100")
    s.panel(18,85,1630,850,"帝居   /   四廊围合的御前与寝读两翼","1∶50    /    A_HOME    /    北 ↑")
    hall_plan(s,H,Plot(20,H.centre,(850,514)))
    s.north(1618,144)
    summary(s,H,40,894,750)
    s.notes(740,894,["紫虚线为切顶投影    FG_TG_A_HOME_01_ROOF    ·    墙顶实封 Top Cap",
                      "明间净宽 8000    过梁下 6200    抬梁下 6560    侧廊梁下 5600"],12,5.9,PURPLE)
    s.bar(1375,911,20)
    s.panel(1662,85,660,185,"帝居   /   放样节点","本层 ±0.000 = Z +55.000",GOLD)
    s.table(1678,119,[112,140,108,268],[
        ("节点","L × W × H  mm","底标高 m","构造与搭接"),
        ("御座须弥坛","8000 × 4800 × 750","+55.000","接五级石陛，踏高 150 × 踏深 400"),
        ("昊天御座","3600 × 2100 × 2650","+55.750","收肩扶手，御屏在坛后"),
        ("龙纹御案","5200 × 1500 × 960","+55.000","案后净 2950，绿带宽 2800，绕案登坛"),
        ("诏书玉印台","2600 × 1250 × 1020","+55.000","西次间，靠近御案"),
        ("照界秘器供台","2600 × 1600 × 1160","+55.000","东次间，秘器名未定"),
        ("石础与朱柱","840 × 840 × 5600","+55.000","础高 200，柱径 520，间距见轴链"),
        ("封顶与保影","480 厚实墙","+60.400","切屋面与挂灯，墙身顶帽仍在"),
        ("门槛与拾取","双扇各厚 200","+55.000","齐平。闭门挡视，开门分室解雾")
    ],15.6,6.3)
    for i,(r,top) in enumerate(zip(RISES[3:],[282,614])):
        s.panel(1662,top,660,321,r.name+"   /   南起北上",f"1∶100    {r.flights} 段 × {r.count} 级    东 ↑",RUST)
        # 御阶平面沿 Y 递增，北在左。纵剖则随登阶方向展开。
        plot=Plot(10,(0,r.finish),(1700,top+86),True)
        steps_plan(s,plot,[3+i])
        s.text(1698,top+41,f"北 ←   平面     Y {fmt(r.finish)} 至 {fmt(r.start)}    ·    净 8000    歇台 {round(r.landing*1000)}",5.9,TEAL,"start",True)
        s.text(2310,top+68,f"{r.count*r.flights} 级",6.2,RUST,"end",True)
        s.text(2310,top+86,f"125 × {quant(r.tread)}",6.2,RUST,"end",True)
        s.text(2310,top+104,f"{r.riser/r.tread*100:.3f}%",6.2,RUST,"end",True)
        s.text(2310,top+122,"丹陛 1600" if i else "礼阶齐面",5.6,SAGE,"end")
        draw_profile(s,r,1698,top+292,10)
        s.notes(1698,top+157,["纵剖   /   南 → 北     横竖同尺 1∶100",
                               f"从 +{fmt(r.low)} 到 +{fmt(r.high)}    平距 {fmt(r.start-r.finish)} m",
                               f"踏面 {r.count} × {quant(r.tread)}    段间留 {round(r.landing*1000)}",
                               "嵌石逐级齐平，两侧不另设高门槛。" if i else "上坪横分四辅、六甲，入内座南门。"],14,5.8)
        s.bar(2186,top+301,10)
    for x,w,k,title in [(18,808,"S","帝居南正立面"),(840,808,"A","A—A  东西横剖"),
                         (1662,660,"B","B—B  南北纵剖")]:
        s.panel(x,948,w,254,title,"1∶100    /    梁下与切顶分标")
        projection(s,H,x+(w/2 if k!="B" else 212),1168,10,k)
        if k=="B":
            s.notes(x+428,1011,["北在左，南在右","正脊 +73.000","中轴抬梁 +61.560","门楣下 +61.200",
                                 "下檐梁 +60.600","紫线切顶 +60.400","坛面 +55.750","地坪 +55.000"],20,6.1,TEAL)
    for h,x,w,title in [(F,18,756,"五帝内座   /   五方礼石与通廊"),
                         (FU,788,760,"四辅   /   西坡四直"),
                         (JI,1562,760,"六甲   /   东坡六直")]:
        sheet_strip(s,h,x,1216,w,535,171,title)
    return s.svg()



# ---------- 成图验收。DOM 读取真实字形，对所有描边检查，不跳过门扇或细轴 ----------
NS="{http://www.w3.org/2000/svg}"
def xml_audit(svg,number_):
    root=ET.fromstring(svg)
    sid=PAPER_IDS[number_-1]
    w,h=map(float,root.get("viewBox").split()[2:])
    need(root.get("width")==f"{w:g}mm" and root.get("height")==f"{h:g}mm","SCALE",sid)
    placed={}
    for node in root.iter():
        if node.tag in (NS+"polygon",NS+"polyline",NS+"rect"):
            need(node.get("stroke")=="none" or node.get("data-check"),"UNTESTED_STROKE",sid)
        if "data-object" in node.attrib:
            oid=node.get("data-object")
            need(oid not in placed and node.tag==NS+"polygon","OBJECT_XML",oid)
            placed[oid]=node
    expected={p.id:p for p in PIECES if p.row["sheet"]==sid}
    need(set(placed)==set(expected),"SHEET_COVERAGE",sid)
    maximum=0
    for oid,node in placed.items():
        s,tx,ty,turn=map(float,node.get("data-map").split())
        v=[list(map(float,x.split(","))) for x in node.get("points").split()]
        q=expected[oid]
        need(len(v)==len(q.xy)>=3 and node.get("data-parent")==q.key and s>0,"OUTLINE",oid)
        for (u,vv),(x,y) in zip(v,q.xy):
            i,j=(u-tx)/s,(vv-ty)/s
            maximum=max(maximum,max(abs(a-b) for a,b in zip((-j,i) if turn else (i,j),(x,y))))
    need(maximum<.0001,"SVG_MM",(sid,maximum))
    return dict(w=int(w),h=int(h),objects=len(placed),texts=len(list(root.iter(NS+"text"))),delta_mm=maximum*1000)


DOM_QA=r"""
window.addEventListener("load",async()=>{
 await document.fonts.ready;
 const svg=document.querySelector("svg"), vb=svg.viewBox.baseVal;
 const all=Array.from(svg.querySelectorAll("text"));
 const errors={clips:[],overlaps:[],lines:[],empty:[],stray:[]}, roles={}, boxes=[];
 const inside=(r,b)=>r[0]>=b[0] && r[1]>=b[1] && r[2]<=b[2] && r[3]<=b[3];
 const overlap=(a,b)=>a[0]<b[2]&&a[2]>b[0]&&a[1]<b[3]&&a[3]>b[1];
 function hits(p,q,r,w){
   let lo=0,hi=1;
   for(let i=0;i<2;++i){
     const d=q[i]-p[i],l=r[i]-w,h=r[i+2]+w;
     if(!d){if(p[i]<l||p[i]>h)return false;continue}
     const t=(l-p[i])/d,u=(h-p[i])/d;
     lo=Math.max(lo,Math.min(t,u));hi=Math.min(hi,Math.max(t,u));
     if(lo>hi)return false;
   }
   return true;
 }
 const grid=new Map(), segments=[];
 function bins(a,fn){
   for(let x=Math.floor(a[0]/35);x<=Math.floor(a[2]/35);x++)
   for(let y=Math.floor(a[1]/35);y<=Math.floor(a[3]/35);y++)fn(10000*x+y);
 }
 for(const el of svg.querySelectorAll("polygon,polyline,rect")){
   const panel=el.closest("g[data-panel]"), b=panel.dataset.panel.split(" ").map(Number);
   const r=el.getBBox(), style=getComputedStyle(el);
   if(!inside([r.x+.03,r.y+.03,r.x+r.width-.03,r.y+r.height-.03],b))
       errors.stray.push([panel.id,el.tagName,r.x,r.y,r.width,r.height]);
   if(style.stroke==="none")continue;
   const sw=Number(el.getAttribute("stroke-width"))/2, role=el.dataset.check;
   let pts=[];
   if(el.tagName==="rect"){
     const {x,y,width:w,height:h}=r;
     pts=[[x,y],[x+w,y],[x+w,y+h],[x,y+h],[x,y]];
   }else{
     pts=Array.from(el.points,a=>[a.x,a.y]);
     if(el.tagName==="polygon")pts.push(pts[0]);
   }
   for(let j=1;j<pts.length;++j){
     let p=pts[j-1],q=pts[j],i=segments.length;
     segments.push([p,q,sw,role]);roles[role]=(roles[role]||0)+1;
     bins([Math.min(p[0],q[0])-sw,Math.min(p[1],q[1])-sw,
           Math.max(p[0],q[0])+sw,Math.max(p[1],q[1])+sw],
           k=>{if(!grid.has(k))grid.set(k,[]);grid.get(k).push(i)});
   }
 }
 for(const el of all){
   const panel=el.closest("g[data-panel]"), region=panel.dataset.panel.split(" ").map(Number);
   const {x,y,width:w,height:h}=el.getBBox(), t=el.textContent, m=.32;
   const a=[x-m,y-m,x+w+m,y+h+m], style=getComputedStyle(el);
   if(!t.trim()||el.getComputedTextLength()<=0||el.getBoundingClientRect().height<1||
      style.visibility!=="visible"||Number(style.opacity)===0)errors.empty.push(t);
   if(!inside(a,region)||!inside(a,[0,0,vb.width,vb.height]))errors.clips.push([panel.id,t,a]);
   for(let [u,b] of boxes)if(overlap(a,b))errors.overlaps.push([panel.id,t,u,a,b]);
   const ids=new Set();
   bins(a,k=>{for(let i of grid.get(k)||[])ids.add(i)});
   for(let i of ids){
     const [p,q,w,role]=segments[i];
     if(hits(p,q,a,w))errors.lines.push([panel.id,t,role,p,q,a]);
   }
   boxes.push([t,a]);
 }
 const result={texts:boxes.length,segments:segments.length,roles,ua:navigator.userAgent,
               fonts:document.fonts.status,diagnostics:{}};
 for(let [k,v] of Object.entries(errors)){
    result[k]=v.length;
    if(v.length)result.diagnostics[k]=v.slice(0,40);
 }
 const pre=document.createElement("pre");pre.id="qa";pre.textContent=JSON.stringify(result);
 document.body.replaceChildren(pre);
});
"""


def edge_path():
    exe=[os.environ.get("EDGE_PATH"),shutil.which("msedge")]
    for k in ("ProgramFiles(x86)","ProgramFiles","LOCALAPPDATA"):
        if os.environ.get(k):
            exe.append(Path(os.environ[k])/"Microsoft/Edge/Application/msedge.exe")
    for p in exe:
        if p and Path(p).is_file():
            return str(p)
    raise FileNotFoundError("Microsoft Edge 未找到，可设置 EDGE_PATH。")


def run_edge(tmp,page,*flags):
    args=[edge_path(),"--headless=new","--disable-gpu","--no-first-run","--disable-extensions",
          "--disable-background-networking","--hide-scrollbars","--force-device-scale-factor=1",
          "--user-data-dir="+str(tmp/"profile"),*flags,page.as_uri()]
    proc=subprocess.run(args,capture_output=True,timeout=150,
                        creationflags=getattr(subprocess,"CREATE_NO_WINDOW",0))
    need(proc.returncode==0,"EDGE",proc.stderr[-500:].decode("utf-8","replace"))
    return proc.stdout.decode("utf-8","replace")


def measure(tmp,source,window):
    page=tmp/"measure.html"
    page.write_text('<!doctype html><meta charset="utf-8"><style>body{margin:0}</style><body>'+source,
                    encoding="utf-8")
    dom=run_edge(tmp,page,window,"--virtual-time-budget=6500","--dump-dom")
    m=re.search(r'<pre id="qa">(.*?)</pre>',dom,re.S)
    need(m,"EDGE_DOM",dom[-400:])
    return json.loads(html.unescape(m[1]))


def edge_audit(svg,i,shot=True):
    data=xml_audit(svg,i)
    w,h=[math.ceil(data[k]*96/25.4) for k in ("w","h")]
    win=f"--window-size={w},{h}"
    with tempfile.TemporaryDirectory(prefix="K8-TGA-Edge-") as folder:
        tmp=Path(folder)
        if shot:
            source=tmp/(PAPER_IDS[i-1]+".svg")
            source.write_bytes(svg.encode())
            png=source.with_suffix(".png")
            run_edge(tmp,source,win,"--screenshot="+str(png))
            raw=png.read_bytes()
            need(raw[:8]==b"\x89PNG\r\n\x1a\n" and len(raw)>100000 and
                 struct.unpack(">II",raw[16:24])==(w,h),"PNG",source.name)
        r=measure(tmp,svg+"<script>"+DOM_QA+"</script>",win)
        need(r["texts"]==data["texts"] and r["roles"].get("building",0)>0 and r["fonts"]=="loaded"
             and "Edg/" in r["ua"],"DOM_COUNT",r)
    need(not tmp.exists(),"TEMP",folder)
    return dict(r,width=w,height=h)



# ---------- 皇城总平，附近的墙、水、路和附属图共用同一世界映射 ----------
def road_plan(s,t,route,width,color=GOLD,fill="#fff1c9",direction=False):
    for a,b in pairwise(route):
        poly=t.path(corridor(a,b,width))
        s.poly(poly,fill,color,.38,"route")
    s.line(t.path(route),color,.38,"route","3 1.7")
    if direction:
        for a,b in pairwise(route):
            if distance(a,b)*t.s>28:
                s.tip(t(a),t(mix(a,b,.62)),color,3.5)


def ref_hall(s,t,h):
    # 定位图照实画外檐、内槽和门向，不放插图。
    s.rect(t.rect(h.ext),SAND,INK,.52,"building")
    s.rect(t.rect(h.core),WHITE,SAGE,.42,"building")
    for d in h.doors:
        x,y=t(d.centre)
        s.rect(box(x,y,t.s*d.net,t.s*.64),RUST,RUST,.2,"building")
    for dx in h.xs:
        for dy in [h.ys[0],h.ys[-1]]:
            a,b=t((h.x+dx,h.y+dy))
            s.rect(box(a,b,t.s*.75,t.s*.75),RUST)


def water_plan(s,t,primary=False):
    for q in channel_panels():
        s.poly(t.path(q),WATER,BLUE,.48,"water")
    s.poly(t.path(POOL),WATER,BLUE,.74,"water")
    for p in BY_KEY["A_BR"]:
        if p.shape=="island":
            if primary:
                footprint(s,t,p)
            else:
                s.poly(t.path(p.xy),MINT,TEAL,.45,"water")
            s.poly(blend_poly(t.path(p.xy),.8),"#a8c7b0",SAGE,.3,"shore")
    for x in (-253,-193,-132,-66,28,100,167,210):
        s.arrow(t((x,-510)),t((x+12,-510)),BLUE,.85,3.3,"flow")
    for side in (-1,1):
        s.seg(t((-264,-510+4.5*side)),t((240,-510+4.5*side)),BLUE,.38,"flow","4 3")


def location_map(s):
    s.panel(18,85,1176,1254,"紫微皇城   /   单源放样与实墙边界","1∶500    /    50 m 格点    ·    图北向上")
    t=Plot(2,(-280,-900),(94,158))
    l,u,r,b=t.rect(TILE)
    s.rect((l,u,r,b),"#f7f3e6")
    for y,fill in [(-448,"#f2f0df"),(-568,"#e7eee1"),(-707,"#dce8dc"),(-802,"#cdded3")]:
        s.rect((l,u,r,t((0,y))[1]),fill)
    for x in range(-250,241,50):
        v=t((x,0))[0]
        s.text(v,u-9,f"X {x}",5.2,SAGE)
        for y in range(-850,-340,50):
            a,c=t((x,y))
            for dx,dy in [(1.6,0),(0,1.6)]:
                s.seg((a-dx,c-dy),(a+dx,c+dy),LINE,.26,"grid")
    for y in range(-900,-340,50):
        s.text(l-8,t((0,y))[1]+1.7,"Y "+str(y),5.5,SAGE,"end")
    s.rect(t.rect(TILE),"none",SAGE,.72,"boundary","8 2 1.5 2")
    s.text(l,u-28,"X −280    Y −900",5.6,INK,"start",True)
    s.text(r,b+16,"X +240    Y −340",5.6,INK,"end",True)
    s.north(1158,154)
    for k in ("A_GARDEN","A_ARMY"):
        s.rect(t.rect(env(k)),MINT if k=="A_GARDEN" else "#efe5d2",TEAL,.5,"boundary","4 2")
    water_plan(s,t,True)
    for a,c,p in WALLS:
        footprint(s,t,p,False)
    for k in WEST+EAST:
        for p in BY_KEY[k]:
            if p.shape in ("tower","watch","roof","culvert"):
                footprint(s,t,p,False)
    # 水口过墙处的过梁不截断水面，路线再按 Z 叠合。
    for route in LANES:
        road_plan(s,t,route,3.2)
    for name,route in ROUTES.items():
        road_plan(s,t,route,3.2,TEAL if name=="西入宫苑" else GOLD,direction=True)
    for route,width,color in [(STOP,2.4,RUST),(GAL,4,PURPLE),(CHEF,4,RUST),(KING,9,GOLD),(IMP,8,GOLD)]:
        road_plan(s,t,route,width,color,direction=True)
    for p in BY_KEY["A_CHEF"]:
        if p.shape in ("smallbridge","bearing"):
            footprint(s,t,p,False)
    for h in HALLS.values():
        ref_hall(s,t,h)
    for k in ("A_PILLAR","A_BED","A_GATE","A_GAL"):
        s.rect(t.rect(env(k)),SAND,INK,.55,"building")
        for p in BY_KEY[k]:
            if p.shape in ("abut","oct","bed","desk","leaf"):
                s.poly(t.path(p.xy),SAGE,INK,.36,"building")
    for p in BY_KEY["A_BR"]:
        if p.shape in ("deck","rail"):
            s.poly(t.path(p.xy),SAND if p.shape=="deck" else RUST,GOLD,.44,"building")
    for r1 in RISES:
        for yy,v,z,h in r1.runs():
            s.rect(t.rect((-4,v,4,yy)),SAND,GOLD,.3,"stair")
            for j in range(0,r1.count,3):
                s.seg(t((-4,v+j*r1.tread)),t((4,v+j*r1.tread)),GOLD,.25,"stair")
    s.line(t.path([(0,-852),(0,-568),(0,-340)]),RUST,.45,"section","9 2 1 2")
    for k in PORT_IDS:
        pts=FACES[k].points()
        a,c=[t(tuple(v/1000 for v in q[:2])) for q in pts[1:3]]
        s.seg(a,c,BLUE if k.startswith("H") else RUST,1.45,"seam")
        s.circle(*t(pt(k)),1.8,WHITE,RUST,.43)
        s.tag(t(pt(k)),k,7.5,BLUE if k[0]=="H" else RUST,
              [(0,-14),(0,15),(-17,-9),(17,-10)],75)
    s.tag(t((0,-875)),"紫微北墙  ·  止步无门",8.2,RUST,[(0,-22),(-70,-17)],85)
    s.tag(t((-236,-510)),"少辅  /  上辅    西引",6.6,BLUE,[(47,-23)],90)
    s.tag(t((206,-510)),"上弼  /  少宰    东泄",6.6,BLUE,[(-50,-21)],90)
    for k in NORTH+MIDDLE+SOUTH:
        text={"A_HOME":"天帝居所","A_GARDEN":"北极五星宫苑","A_ARMY":"勾陈六军",
              "A_NV":"女史","A_ZHU":"柱史","A_GAL":"西垣廊门"}.get(k,LM[k]["name"])
        x,y,z=pt(k)
        size=8.3 if k in ("A_HOME","A_GARDEN","A_ARMY") else 7.1
        where={"A_GATE":[(0,30)],"A_BR":[(32,36)],"A_IN":[(0,0)],"A_CHEF":[(-73,0)],
               "A_BED":[(0,-25)],"A_GAL":[(36,8)],"A_PILLAR":[(0,-29)]}
        s.tag(t((x,y)),f"{text}  +{fmt(z)}",size,TEAL if k in NORTH+MIDDLE else RUST,
              where.get(k,[(0,0),(0,-20),(0,20)]),135)
    for k in WEST+EAST:
        n=LM[k]["name"][2:4]
        sign=1 if k[2]=="E" else -1
        if k in ("A_W7","A_E8"):
            shift=[(sign*27,-19),(sign*26,16)]
        else:
            shift=[(31*sign,0),(-31*sign,0)]
        s.tag(t(pt(k)),n,6.7,INK,shift,80)
    for pos,title,offset,col in [((-82,-565),"北岸园林",(0,-14),TEAL),
             ((0,-573),"三路分流",(32,-18),RUST),((0,-720),"御阶",(28,0),GOLD),
             ((-52,-491),"内 湖   W2",(0,0),BLUE),((225,-672),"东垣外膳道",(-25,-12),RUST),
             ((0,-416),"长街",(-33,0),GOLD),((-185,-420),"西街上廊门",(-51,-9),PURPLE)]:
        s.tag(t(pos),title,6.7,col,[offset],73)
    s.bar(125,1314,2,100)
    s.text(363,1314,"色带区分山脊、山麓与平地    /    朱线为南北剖位    /    蓝虚线为洲间连续过水带    /    斜口按契约切线交接",6.3,INK,"start")
    return t


def imperial_section(s):
    s.panel(18,1352,1176,264,"纵剖  N—S   /   北墙至阊阖门","横竖 1∶500    /    X = 0    ·    北在左")
    fn=lambda y,z:(48+(y+900)*2,1564-2*z)
    land=[(-900,65),(-879,62),(-871,62),(-852,55)]
    for r in RISES[::-1]:
        land.extend(reversed(list(r.profile(False))))
    land.extend([(-568,5),(-564,3),(-564,-4),(-462,-4),(-462,3),(-452,5),(-399,4),(-340,4)])
    s.poly([fn(y,z) for y,z in land]+[fn(-340,-10),fn(-900,-10)],"#e4decb",SAGE,.56,"cut")
    s.rect((*fn(-564,-1.25),*fn(-462,-4)),WATER,BLUE,.5,"water")
    s.rect((*fn(-568,5),*fn(-452,3)),SAND,INK,.6,"building")
    for p in PIERS+ABUTMENTS:
        s.rect((*fn(p.rect[1],p.top),*fn(p.rect[3],p.z)),"#5e7470",INK,.4,"cut")
    s.rect((*fn(-879,70),*fn(-871,62)),SAGE,INK,.5,"cut")
    for h in (H,F):
        x,y=fn(h.y,h.z)
        s.rect((x-h.w+2,y-13.12,x+h.w-2,y),SAND,INK,.47,"building")
        roof_form(s,x,y-13.12,h.w*2,(h.peak-6.56)*2,2,hip=.17)
    x,y=fn(-380,4)
    s.rect((x-7.8,y-14,x+7.8,y),SAND,INK,.42,"building")
    s.rect((x-8.4,y-15.6,x+8.4,y-14),GOLD,INK,.32,"beam")
    for offset in (-3.24,3.24):
        upright(s,x+offset*2,y-15.6,11.2,2,True)
    roof_form(s,x,y-26.8,18,7.2,2,hip=.2)
    for yy,z,name,delta in [
        (-900,65,"I56   +65",(12,-25)),(-875,70,"封墙  +62",(1,32)),
        (-834,73,"帝居  +55",(0,-18)),(-759,53,"内座  +40",(0,-20)),(-707,28,"上坪  +28",(0,-24)),
        (-683,24,"女史  +24",(0,-51)),(-631,16,"柱史  +16",(0,-24)),
        (-568,5,"三岔  +5",(0,-27)),(-510,5,"湖桥  +5",(0,-43)),(-452,5,"南桥头  +5",(0,-27)),
        (-399,4,"坡脚  +4",(-18,-30)),(-380,21,"阊阖门  +4",(6,-26)),(-340,4,"I01  +4",(-8,-16))]:
        s.tag(fn(yy,z),name,6.5,RUST if z>=30 else TEAL,[delta],55)
    for y in (-900,-829,-759,-707,-631,-568,-510,-452,-399,-340):
        x,_=fn(y,0)
        s.text(x,1603,str(y),5.5,INK,"middle",True)
    s.text(1159,1404,"两史标高投影自西侧值所   /   桥面与湖底分层   /   御阶逐级见 002、003",6.3,SAGE,"end")



def w2_profile(s):
    s.panel(18,1629,1176,241,"W2  水工纵剖   /   西入东出","横 1∶500    竖 1∶40    /    标高 m    ·    水平坐标 X")
    loc=lambda x,z:(80+2*(x+280),1652-z*25)
    lines={field:[loc(pt(k)[0],wet_value(k,field)) for k in STATIONS]
           for field in ("bed_m","normal","flood_m")}
    s.poly(lines["normal"]+lines["bed_m"][::-1],WATER,BLUE,.34,"wet")
    for field,col in zip(lines,(INK,BLUE,RUST)):
        s.line(lines[field],col,.76,"profile","5 2" if field=="flood_m" else "")
    for k in STATIONS:
        x,_=loc(pt(k)[0],0)
        s.seg((x,1669),(x,1767),SAGE,.3,"station","2 1")
        for f,c in (("normal",BLUE),("flood_m",RUST),("bed_m",INK)):
            s.circle(x,loc(0,wet_value(k,f))[1],1.23,WHITE,c,.42)
    for a,b in [(-200,-134),(-64,-5),(45,115)]:
        s.arrow(loc(a,-2.28),loc(b,-2.28),BLUE,.72,3.8)
    data=[("断面","X","过水宽","渠底","常水","汛水","常水深")]
    for k in STATIONS:
        n=WET[k]
        data.append((k,fmt(pt(k)[0]),fmt(n["width_m"]),fmt(n["bed_m"]),fmt(pt(k)[2]),
                     fmt(n["flood_m"]),fmt(pt(k)[2]-n["bed_m"])))
    s.table(34,1774,[92,70,73,76,81,76,84],data,14.3,5.6,BLUE)
    s.notes(610,1786,["黑线渠底   /   蓝线常水   /   朱虚线汛水。西引口前抬底 50 mm，仍有 2440 mm 常水深。",
                      "湖内导流带 9 m，东西两洲分置于带外，最近净隔 3.500 m。桥下中孔沿 Y 留 28 m。",
                      "H06 斜接先留 4 m 内接带，至 X −264 展开。东西涵洞净宽 10 / 11 m，洞顶均 +1.600。",
                      "常水跌 430 mm，汛水跌 470 mm。东出后由 B 区南折，经下台东桥、灵台西岩回天河。"],20,6.35)
    s.text(610,1858,"水系联查    SPLIT  →  H06  →  INTAKE  →  ZI_LAKE  →  OUTLET  →  H07  →  JOIN",6.7,BLUE,"start",True)


def face_schedule(s):
    s.panel(1208,85,624,244,"接面施工索引","中心与四角   /   最大误差 0.000 m")
    rows=[("接口","来向及归属","中心 X, Y, Z    m","净宽 × 高","本侧坡度","去向")]
    for k,owner,n in zip(PORT_IDS,["B → A","A → B","A → D","F → A","D → A","A → B"],
                         ["宫门御道","三台道","西阁道","只抵北墙","引渠","下台东侧"]):
        p=PORT[k]
        rows.append((k,owner,cat(pt(k)),cat([p["width_m"],p["clear_m"]]," × "),f"{FACES[k].slope:.3f}%",n))
    s.table(1221,122,[51,86,156,97,94,114],rows,20,6.6)
    s.notes(1223,280,["湿断面从渠底起算，中心取常水。I05、H06 的斜边不向坐标网格取整。",
                       "北墙位置 Y −875，外皮 Y −879。止步道净宽 2.400，墙上无门无梯。",
                       "御道接缝 9 × 7，门洞扣 90° 双扇后为 8 × 7。膳道和阁道各留净宽 4。"],17,6.4)


def tower_schedule(s):
    s.panel(1208,342,624,454,"西七楼、东八楼   /   逐楼落位","塔基 12 × 10    高 16 m",GOLD)
    for x,keys in [(1222,WEST),(1526,EAST)]:
        rows=[("楼号","楼名","X","Y","基面")]
        for k in keys:
            rows.append((k,LM[k]["name"][2:],*(fmt(v) for v in pt(k))))
        s.table(x,380,[52,78,55,57,48],rows,19.4,6.4,GOLD)
    s.text(1225,548,"右枢    ←    阊阖门    →    左枢",6.6,RUST,"start",True)
    s.seg((1222,567),(1817,567),LINE,.4,"frame")
    # 一式十五楼，各自换算本地基面。
    x,y=1322,762
    s.rect((x-60,y-60,x+60,y),"#7b9084",INK,.6,"cut")
    for j in range(7):
        s.seg((x-60,y-8*j),(x+60,y-8*j),SAGE,.27,"masonry")
    roof_form(s,x,y-116,120,44,10)
    for i in (-48,0,48):
        upright(s,x+i,y-60,56,10)
    s.dimv(y-116,y-60,x-68,"5600",RUST)
    s.dimh(x-60,x+60,780,"12000")
    s.dimv(y-160,y,x+68,"16000",GOLD,4.8,1)
    s.text(1460,597,"十五楼同式  /  南立面与候望层平面   1∶100",7.3,INK,"start",True)
    s.rect((1471,627,1591,727),SAND,INK,.68,"building")
    s.rect((1483,639,1579,715),WHITE,SAGE,.48,"building")
    for i in (1483,1531,1579):
        for j in (639,677,715):
            if (i,j)!=(1531,677):
                s.circle(i,j,2.6,RUST,INK,.4)
    s.dimh(1483,1531,740,"4800")
    s.dimh(1531,1579,740,"4800")
    s.dimv(639,677,1599,"3800",GOLD,4.6,1)
    s.dimv(677,715,1599,"3800",GOLD,4.6,1)
    s.notes(1640,632,["台基 6000","候望层梁下 5600","瓦盖举高 4400","飞檐出 1200","沿墙转角咬合","候望层独立切顶"],19,6.4)
    s.text(1460,775,"右枢、左枢与两侧垣楼同制。金点不作新星位。",6.4,SAGE,"start")


def water_gates(s):
    s.panel(1208,809,624,236,"两垣通水洞   /   梁下剖面","1∶100    /    向东看，北在左",BLUE)
    for i,k in enumerate(("INTAKE","OUTLET")):
        n=WET[k]
        x=1352+306*i
        w=n["width_m"]*10
        top=932
        bottom=top+(1.6-n["bed_m"])*10
        for sign in (-1,1):
            s.rect(box(x+sign*(w/2+17.5),(bottom+top)/2,25,bottom-top),SAGE,INK,.48,"cut")
        s.rect((x-w/2-30,top-22,x+w/2+30,top),"#7c9089",INK,.6,"cut")
        s.rect((x-w/2,bottom-(pt(k)[2]-n["bed_m"])*10,x+w/2,bottom),WATER,BLUE,.44,"water")
        s.seg((x-w/2,bottom-(n["flood_m"]-n["bed_m"])*10),
              (x+w/2,bottom-(n["flood_m"]-n["bed_m"])*10),RUST,.5,"water","3 1")
        s.dimh(x-w/2,x+w/2,bottom+14,str(int(w*100)))
        s.dimv(top,bottom,x+w/2+36,str(round((bottom-top)*100)),GOLD,5,1)
        s.text(x,859,"少辅—上辅   /   西入" if not i else "上弼—少宰   /   东出",7.6,BLUE,"middle",True)
        s.text(x,882,f"洞宽 {round(w*100+1000)}    梁下 +1.600    汛水 {fmt(n['flood_m'])}",6.5)
        s.text(x,1027,f"洞底 {fmt(n['bed_m'])}    汛余 {1.6-n['flood_m']:.3f} m",6.5,TEAL,"middle",True)
    s.seg((1518,842),(1518,1031),LINE,.38,"frame")


def seam_detail(s):
    s.panel(1208,1058,624,281,"两道斜接   /   横断面方向","1∶200    /    断面坐标取整至毫米",PURPLE)
    for k,x in (("H06",1364),("I05",1670)):
        t=Plot(5,pt(k),(x,1184))
        a,b=FACES[k].points()[1:3]
        a,b=[t([v/1000 for v in q]) for q in (a,b)]
        p=t(pt(k))
        color=PURPLE if k=="I05" else BLUE
        dx,dy=b[0]-a[0],b[1]-a[1]
        f=1.75 if k=="H06" else 5.4
        c,d=(p[0]-dy*f,p[1]+dx*f),(p[0]+dy*f,p[1]-dx*f)
        s.seg((x,1112),(x,1252),SAGE,.65,"boundary","3 2")
        s.seg(c,d,color,.42,"portaxis","4 2")
        s.seg(a,b,color,1.24,"seam")
        s.circle(*p,2.4,WHITE,RUST,.52)
        for q in (a,b):
            s.circle(*q,1.5,color,color,.3)
        s.tip(c,d,color,5)
        s.text(x,1105,k+"    "+("西渠来向" if k=="H06" else "阁道出宫"),7,color,"middle",True)
        s.notes(x-130,1270,[f"左下   {cat(FACES[k].points()[1])}",f"右下   {cat(FACES[k].points()[2])}",
                           f"底 Z {FACES[k].base}    顶 Z {FACES[k].top}    /    世界 mm"],16,6)
    s.seg((1518,1095),(1518,1323),LINE,.38,"frame")


def plate_one(stats):
    s=Plate(1,1850,1916,"紫微皇城   /   放样总平面与内湖水工",
            "01    紫微宫    ·    山脊、临湖三路、阊阖御道    /    A 区 520 × 560 m    ·    全 33 处地标",
            "002 山脊      003 山麓与桥      004 南城及垣外")
    location_map(s)
    imperial_section(s)
    w2_profile(s)
    face_schedule(s)
    tower_schedule(s)
    water_gates(s)
    seam_detail(s)
    s.panel(1208,1352,624,264,"过东渠   /   天厨膳道顺坡接板","1∶100    /    北在左",BLUE)
    # 取 X 225，常水、汛水和床底沿 X 插值，Y 向仅表示渠宽。
    pp=lambda y,z:(1495+10*(y+510),1570-10*z)
    bank=water_at(225,"bed_m")
    for a,b in ((-530,-515),(-505,-490)):
        x,y=pp(a,bank)
        u,v=pp(b,bank)
        s.rect((x,pp(0,0)[1],u,y),"#cfceb6",SAGE,.42,"cut")
    s.rect((*pp(-515,water_at(225,"normal")),*pp(-505,bank)),WATER,BLUE,.55,"water")
    s.seg(pp(-515,water_at(225,"flood_m")),pp(-505,water_at(225,"flood_m")),RUST,.45,"water","3 2")
    line=[]
    for y in (-529,-517,-510,-503,-491):
        a,b=CHEF[1:3] if y<=-510 else CHEF[2:4]
        z=mix(a,b,(y-a[1])/(b[1]-a[1]))[2]
        line.append(pp(y,z))
    s.poly(line+[(x,y+10) for x,y in line[::-1]],SAND,INK,.61,"cut")
    for p in FOOD_BEARINGS:
        a,b=p.rect[1],p.rect[3]
        s.poly([pp(a,chef_deck(a)-1),pp(b,chef_deck(b)-1),pp(b,0),pp(a,0)],SAGE,INK,.5,"cut")
    s.text(1502,1400,"过渠段 14000    /    Y −517 至 −503    /    脊点 +15.000",6.1,TEAL,"middle",True)
    s.notes(1580,1465,["净宽 4000，竖厚 1000","北接 7.143%    南接 8.235%",
                       f"板边汛余 ≥ {stats['water']['food']:.3f} m","东垣外继续南下至 I04"],20,6.6)
    s.dimv(1430,1570,1370,"14000",GOLD,5.2)
    s.panel(1208,1629,624,241,"施工分幅与读图","PAL    /    L_TG_ZiWei")
    s.table(1222,1669,[86,145,361],[
        ("图号","主比例","分工与连接"),
        ("002","1∶50、1∶100","帝居与五帝内座经御阶相通，两坡为四辅、六甲。"),
        ("003","1∶80、1∶100","湖桥北端分三路，东西接宫苑、六军，中登御阶。"),
        ("004","1∶50、1∶100","阊阖门、三司、天床、双厨、阁道廊门。")
    ],21,6.5)
    s.notes(1222,1782,["图例    青黑粗线为剖切墙体，褐色为踏步、量尺，蓝色为水，紫色为阁道与切顶。",
                       "北墙只封山脊，严禁接出穿墙线。东垣只开出水洞，外侧膳道架桥跨越，水不南穿皇城。",
                       "层原点 (0, −510, 0) m    ·    主地图量距按坐标格点，放样以清册及详图为准。",
                       f"本册 {stats['objects']} 件    /    6 处交界    /    阊阖至湖桥 72 m    /    五帝内座至帝居上升 15 m"],19,6.4)
    return s.svg()



# ---------- 中麓 · 地势与成组单体 ----------
def fork_plan(s):
    s.panel(18,85,1740,780,"北桥头三路   /   临水分流、园路与天柱视野","定位 1∶250    /    北 ↑    ·    各院轴网见 05、06")
    t=Plot(4,(-205,-710),(57,146))
    s.rect(t.rect((-206,-710,212,-548)),"#f2f1e2")
    for y,c in [(-578,"#eaf0df"),(-627,"#e1ebdb"),(-672,"#d6e5d7")]:
        s.rect(t.rect((-206,-710,212,y)),c)
    # 只取湖岸北段，保留契约折点。
    def ycut(a,b,y):
        return mix(a,b,(y-a[1])/(b[1]-a[1]))
    s.poly(t.path([ycut(POOL[0],POOL[1],-548),POOL[1],POOL[2],ycut(POOL[2],POOL[3],-548)]),
           WATER,BLUE,.65,"water")
    s.rect(t.rect((-5,-568,5,-548)),SAND,INK,.72,"building")
    s.rect(t.rect((-12,-578,12,-568)),SAND,GOLD,.41,"route")
    for h in (NV,ZH,*GARDENS,*CAMPS):
        ref_hall(s,t,h)
    for k in ("A_GARDEN","A_ARMY"):
        s.rect(t.rect(env(k)),"none",TEAL,.5,"boundary","6 2")
    for p in YARDS:
        s.poly(t.path(p.xy),MINT if p.shape=="tree" else PINK,SAGE,.4,"yard")
    for route in LANES:
        road_plan(s,t,route,3.2)
    for k in ("西入宫苑","东入六军","巡天柱","女史","柱史"):
        road_plan(s,t,ROUTES[k],3.2,TEAL if "西" in k else GOLD,direction=True)
    s.rect(t.rect((-4,-710,4,-568)),SAND,GOLD,.52,"route")
    for ri in RISES[:3]:
        for y,v,z,h in ri.runs():
            s.rect(t.rect((-4,v,4,y)),"#d8be8c",GOLD,.43,"stair")
            for j in range(1,ri.count):
                s.seg(t((-4,v+j*ri.tread)),t((4,v+j*ri.tread)),GOLD,.19,"stair")
    for p in BY_KEY["A_PILLAR"]:
        s.poly(t.path(p.xy),TEAL if p.shape=="oct" else MINT,INK,.62,"building")
    s.seg(t((206,-710)),t((206,-548)),SAGE,12.8,"wall")
    for k in EAST[2:4]:
        s.rect(t.rect(env(k)),SAND,SAGE,.65,"building")
        s.tag(t(pt(k)),LM[k]["name"][2:],5.6,INK)
    for a,b in SIGHT:
        s.seg(t(a),t(b),RUST,.78,"sight","6 2")
        s.tip(t(a),t(b),RUST,5)
    for k,name,dx,dy,col in [
            (FORK,"北端分流坪  +5",0,0,RUST),((0,-686),"御阶  +24",52,4,GOLD),
            ((0,-631),"歇坪  +16",52,0,GOLD),((0,-703),"北上五帝内座  +28",69,0,GOLD),
            ((-72,-576),"西路  ·  沿北岸入苑",0,-29,TEAL),
            ((69,-577),"东路  ·  先至集结坪",10,-30,GOLD),
            ((0,-603),"中路  ·  直登",45,0,GOLD),((0,-557),"湖桥净 10 m",60,0,BLUE),
            ((-113,-561),"湖畔园林",0,-33,TEAL),((158,-631),"瞭台至桥头",0,0,RUST),
            ("A_PILLAR","天柱  +17",0,-44,RUST),("A_NV","女史  +24",0,0,TEAL),
            ("A_ZHU","柱史  +16",0,0,TEAL),((-141,-703),"北极五星  ·  皇室宫苑",0,0,TEAL),
            ((105,-699),"勾陈六军",0,0,RUST)]:
        s.tag(t(pt(k)),name,7.2,col,[(dx,dy)],97)
    for h in GARDENS+CAMPS:
        s.tag(t(h.centre),h.block[-2:]+f"  +{fmt(h.z)}",6.2,INK,limit=56)
    s.notes(44,835,["朱虚线为两条定点视线，低处只核桥头与少弼楼，沿途没有新增出垣门。  ｜  绿线进苑，赭线入营。  ｜  中轴踏段与园路分开核高，不能按俯视距离直接横穿。"],10,6.7)
    s.bar(1430,838,4,50)
    s.north(1740,146)


def lower_steps(s):
    for i,(top,height) in enumerate(((85,284),(380,253),(644,221))):
        r=RISES[i]
        x=1772
        s.panel(x,top,670,height,r.name+"   /   直陛展开","1∶100    北 ←    东 ↑",GOLD)
        t=Plot(10,(0,r.finish),(x+32,top+87),True)
        steps_plan(s,t,[i])
        s.text(x+20,top+40,f"上口 Y {fmt(r.finish)}   /   下口 Y {fmt(r.start)}    ·    {r.flights} 段 × {r.count} 级    ·    125 × 360    ·    净宽 8000",5.8,INK,"start",True)
        draw_profile(s,r,x+33,top+height-29,10)
        s.notes(x+524,top+66,[f"歇台 {round(r.landing*1000)}",f"共 {r.count*r.flights} 级",
                               f"升高 {fmt(r.high-r.low)} m","踏坡 34.722%","下图南 → 北"],17,6.3)
        if i==2:
            s.notes(x+246,top+161,["上坪 +28.000，至 Y −707 接南礼阶。","女史在北、柱史在南，两处分口都落在平坪。"],17,6,TEAL)


def precinct(s,k,x):
    is_garden=k=="A_GARDEN"
    halls=GARDENS if is_garden else CAMPS
    s.panel(x,878,1204,1264,"北极五星   /   五所错台" if is_garden else "勾陈六军   /   两列六营",
            k+"      1∶100    /    各栋独立轴号")
    t=Plot(10,pt(k),(x+612,1503))
    s.rect(t.rect(env(k)),"#eef3e9" if is_garden else "#f7f0df",SAGE,.52,"boundary","6 2")
    l,y,u,b=env(k)
    # 各栋以院落基点定位，外围 3.2 m 支路只画在院中。
    for lane in (LANES[:4] if is_garden else LANES[4:]):
        road_plan(s,t,lane,3.2,GOLD,WHITE,True)
    entry=[(-134,-600,19),(-134,-612,19)] if is_garden else [(104,-594,18),(104,-620.4,18)]
    road_plan(s,t,entry,3.2,GOLD,WHITE,True)
    for p in YARDS:
        if p.key==k:
            footprint(s,t,p)
    for h in halls:
        hall_plan(s,h,t,True)
        a,v,rr,bb=t.rect(h.ext)
        s.tag(((a+rr)/2,v),h.block[-2:]+"   "+h.title+"   +"+fmt(h.z),6.6,
              TEAL if is_garden else RUST,[(0,-43),(0,bb-v+14)],95,False)
    s.north(x+1175,949)
    if is_garden:
        s.table(x+64,2026,[85,158,167,153,486],[
            ("分栋","西阁 G1","正堂 G2","东榭 G3","西斋 G4   /   临湖院 G5"),
            ("地面","+25.000","+26.000","+23.000","+21.000   /   +19.000     坡台逐栋消化 7 m"),
            ("功能","等候","星籍校考","临廊交接","内歇   /   接湖畔园路，松石沿岸留隙")
        ],21,6.5)
    else:
        s.text(x+40,927,"北列 +20.000    /    B2 轮值验符    /    南列 +18.000    /    东接天柱，南面点验换防",7.2,INK,"start",True)
        s.tag(t((87,-650)),"集结横道  +19    净 3200",6.9,TEAL,[(0,30),(0,-30)],90)
        for xx in (72,136):
            s.tag(t((xx,-613)),"点验台",6.6,RUST,[(0,32),(0,-32)],60)
    s.text(x+40,2122,"各栋 M1 南开、M2 北开    净 3360 × 4200    C1–C4  2400 × 2600    墙厚 480    柱径 520    四廊最窄 3540    切顶 +5.400（相对）",6.4,INK,"start")
    s.bar(x+1040,2120,10)


def bridge_sheet(s,stats):
    s.panel(18,2155,1240,546,"湖桥   /   足尺桥面、通水中孔与两个最不利方向","1∶100    北 ←    东 ↑",BLUE)
    t=Plot(10,pt("A_BR"),(637,2271),True)
    for p in BY_KEY["A_BR"]:
        if p.shape in ("deck","rail"):
            footprint(s,t,p)
    s.dimh(57,1217,2203,"116000   /   北端 Y −568    至    南端 Y −452")
    s.dimv(2221,2321,1226,"10000",BLUE,4.3,1)
    # 面层纵缝、护缘和桥下墩投影。
    for p in PIERS+ABUTMENTS:
        s.poly(t.path(p.xy),"none",PURPLE,.48,"projection","3 1")
    s.arrow((1132,2271),(143,2271),RUST,.55,4)
    for x,txt in [(57,"北端 +5"),(637,"X 0    Y −510"),(1217,"南端 +5")]:
        s.text(x,2343,txt,6.2,TEAL,"start" if x==57 else "end" if x==1217 else "middle",True)
    xz=lambda y,z:(637+(y+510)*10,2427-z*10)
    s.rect((*xz(-462,3),*xz(-457,-4)),"#e4decb",SAGE,.46,"cut")
    s.rect((*xz(-564,-1.25),*xz(-462,-4)),WATER,BLUE,.35,"wet")
    s.seg(xz(-564,-1),xz(-462,-1),RUST,.45,"wet","4 2")
    s.rect((*xz(-568,5),*xz(-452,3)),SAND,INK,.7,"cut")
    for p in PIERS+ABUTMENTS:
        s.poly([xz(p.rect[1],p.top),xz(p.rect[3],p.top),xz(p.rect[3],p.z),xz(p.rect[1],p.z)],
               "#77908c",INK,.67,"cut")
    s.seg(xz(-568,-4),xz(-452,-4),INK,.47,"bed")
    s.dimh(xz(-524,0)[0],xz(-496,0)[0],2490,"通水中孔净 28000")
    s.dimv(2397,2437,715,"4000",RUST,5.6,1)
    for a,c in pairwise([-568,-559,-543,-525,-495,-477,-461,-452]):
        s.dimh(xz(a,0)[0],xz(c,0)[0],2367,str((c-a)*1000))
    # 墩身用独立仰视投影给出完整外廓，避免在桥面上以实墩代障碍。
    bottom=Plot(10,pt("A_BR"),(637,2588),True)
    s.rect(bottom.rect(SLAB.rect),"#f5f6ef",PURPLE,.52,"projection","4 2")
    for p in PIERS+ABUTMENTS:
        footprint(s,bottom,p)
    s.rect(bottom.rect((-5,-514.5,5,-505.5)),WATER,BLUE,.38,"water")
    s.text(1217,2516,"桥台    /    北 10000 × 4000    ·    南 10000 × 5000    ·    顶 +3.000",6.4,SAGE,"end",True)
    s.arrow((637,2668),(637,2505),BLUE,1.3,5)
    s.text(656,2524,"东泄",6.5,BLUE,"start",True)
    s.text(656,2667,"西入",6.5,BLUE,"start",True)
    s.text(56,2516,"下层平面    /    石墩 10000 × 2000    ·    圆头 R1000    ·    底 −4.400    ·    带宽 9000",6.4,SAGE,"start",True)
    s.text(55,2681,"北岸 Y −564    /    南岸 Y −462    /    桥板竖厚 2000    /    桥栏位于 X ±5.000 以外",6.4,INK,"start")
    s.text(1218,2681,f"中心汛余 4.000 m    /    西缘汛余 {stats['water']['free']:.3f} m",6.4,BLUE,"end",True)



def offices(s,h,y):
    x=1272
    s.panel(x,y,734,465,h.title+"值所    /    "+("更漏与仪程" if h is NV else "记过与封档"),
            "平立剖 1∶100")
    hall_plan(s,h,Plot(10,h.centre,(1493,y+202)))
    for i,kind in enumerate("SAB"):
        projection(s,h,1835,y+135+i*136,10,kind)
    s.notes(x+16,y+360,[f"{h.key}    基面 +{fmt(h.z)}    切顶 +{fmt(h.z+h.cap)}    梁下 +{fmt(h.z+h.clear)}",
                          "M1  开 90° 净 3360 × 4200    ·    C1–C4  2400 × 2600",
                          "外墙 480    廊净 3540    檐柱 Ø520    柱础 840",
                          "西案传漏，东设铜壶和报时钟，北侧格架收仪程。" if h is NV else
                          "西案记言动，东案封匣，北架调卷。梯不占中间走道。"],19,6.3)
    s.bar(1310,y+446,10,10)


def pillar_sheet(s,stats):
    s.panel(2020,2155,422,610,"天柱   /   瞭台与视域","1∶80")
    t=Plot(12.5,pt("A_PILLAR"),(2136,2295))
    for p in BY_KEY["A_PILLAR"]:
        footprint(s,t,p)
    s.dimh(2061,2211,2205,"12000")
    s.dimv(2220,2370,2056,"12000",GOLD,4.25)
    s.notes(2238,2214,["A_PILLAR     地坪 +17.000","下磐 12000 × 12000 × 2000",
                       "柱身收至 7200 × 7200","瞭台 11000 × 11000 × 1200",
                       "台面 +41.200    眼点 +42.800","铜标顶 +44.000"],21,6.2)
    for a,b in SIGHT:
        x,y=t(a)
        s.circle(x,y,2.4,WHITE,RUST,.6)
    px=2136
    for p in BY_KEY["A_PILLAR"]:
        w=p.row["size_mm"][0]/1000*12.5
        y1,y2=2730-(p.top-17)*12.5,2730-(p.z-17)*12.5
        s.rect((px-w/2,y1,px+w/2,y2),SAND if w>110 else MINT,INK,.68,"building")
        for i in (-1,1):
            s.seg((px+w*.31*i,y1),(px+w*.31*i,y2),SAGE,.42,"visible")
    s.dimv(2392.5,2730,2055,"27000",GOLD,4.4)
    s.notes(2236,2434,["天柱南立面   /   Z +17 → +44",
                       "取瞭台西南、东南两个观察点。",
                       "西南望北桥头，射线越过第六营。",
                       f"按完整屋脊包络，最少高出 {stats['sight'][0]:.3f} m。",
                       "东南沿垣至少弼楼，不穿营舍。",
                       "只验两条直视线。山石与树冠",
                       "随地形和终模复核，目击另判。"],23,6.3,INK)
    s.bar(2250,2711,12.5,10)
    s.text(2136,2751,"八角转角同向   /   总高 27000",5.9,TEAL,"middle",True)
    s.panel(2020,2778,422,307,"湖桥   /   桥心横剖","1∶80    /    西 → 东",BLUE)
    x,y=2226,2962
    zf=lambda x1,z1:(x+x1*12.5,y-z1*12.5)
    s.rect((*zf(-9,-1.25),*zf(9,-4)),WATER,BLUE,.5,"wet")
    s.seg(zf(-9,-1),zf(9,-1),RUST,.48,"wet","3 2")
    s.rect((*zf(-5,5),*zf(5,3)),SAND,INK,.75,"cut")
    for i in (-1,1):
        a,c=zf(5.15*i,6.18)
        s.rect((a-1.875,c,a+1.875,c+1.18*12.5),GOLD,INK,.35,"building")
    s.dimh(x-62.5,x+62.5,2855,"栏内 10000")
    s.dimv(y-37.5,y+12.5,x+79,"4000",RUST,5.2,1)
    s.dimv(y-62.5,y-37.5,x-83,"2000",GOLD,5.2)
    s.text(x,3040,"承重面 +5.000    /    桥底 +3.000    /    栏顶 +6.180",6.2,INK)
    s.text(x,3064,"Y −510   汛水 −1.000   常水 −1.250   床底 −4.000",6.3,BLUE,"middle",True)


def plate_three(stats):
    s=Plate(3,2460,3160,"中部山麓   /   北极五星、六军与湖桥",
            "03    紫微宫    ·    两史临湖值所、皇室宫苑、勾陈营地、天柱与北岸三路",
            "分流 1∶250      单体 1∶80、1∶100")
    fork_plan(s)
    lower_steps(s)
    precinct(s,"A_GARDEN",18)
    precinct(s,"A_ARMY",1238)
    bridge_sheet(s,stats)
    for h,y,name in [(GARDENS[1],2714,"宫苑 G2   /   五所同构，各台标高另换"),
                     (CAMPS[1],2906,"勾陈 B2   /   上下两列营舍同构")]:
        s.panel(18,y,1240,179,name,"1∶100    /    以栋号查轴网")
        for i,kind in enumerate("SAB"):
            projection(s,h,206+347*i,y+151,10,kind)
        s.notes(1052,y+59,["剖位 A 过栋心向北看","剖位 B 过中轴向东看",
                             "紫线 +5400，墙顶实封","梁底 +5600，灯底 +4600","厚 120 双扇对开 90°"],19,5.8)
    offices(s,NV,2155)
    offices(s,ZH,2632)
    pillar_sheet(s,stats)
    return s.svg()



# ---------- 南城 · 车驾、门、官署与两处墙外厨房 ----------
def gate_plan(s,k,t):
    items=[p for p in BY_KEY[k] if p.row["sheet"]==s.sid and p.shape!="post"]
    d=DOORS[k][0]
    for p in sorted(items,key=lambda q:{"floor":0,"abut":1,"roof":5}.get(q.shape,3)):
        footprint(s,t,p)
    swings(s,t,d)
    return t.rect(env(k))


def gateway_views(s,k,x,y,sc,section=False):
    length,depth,rise=LM[k]["size_m"]
    raw,clear=DOORS[k][0].raw,DOORS[k][0].clear
    if k=="A_GAL":
        length,depth=depth,length
    w=(depth if section else length)*sc
    a,b=x-w/2,x+w/2
    s.rect((a,y,b,y+sc*.6),SAND,INK,.66,"cut")
    if not section:
        for sign in (-1,1):
            l,r=sorted((x+sign*raw/2*sc,x+sign*w/2))
            s.rect((l,y-clear*sc,r,y),SAGE,INK,.72,"cut")
            n=max(1,round((r-l)/sc/2.4))
            for i in range(1,n):
                v=l+(r-l)*i/n
                s.seg((v,y-clear*sc),(v,y),LINE,.25,"joint")
            leaf=DOORS[k][0].thick
            edge=x+sign*(raw-leaf)/2*sc
            s.rect((edge-leaf*sc/2,y-(clear-.02)*sc,edge+leaf*sc/2,y-.02*sc),RUST,INK,.33,"leaf")
    else:
        mid=x+(1.5 if k=="A_GATE" else 1.6)*sc
        s.seg((mid,y-clear*sc),(mid,y),RUST,.44,"projection","3 2")
    s.rect((a,y-sc*(clear+.8),b,y-sc*clear),GOLD,INK,.63,"beam")
    if k=="A_GATE":
        axis=1 if section else 0
        for offset in sorted({p.pos[axis]-pt(k)[axis] for p in GATE_UPPER}):
            upright(s,x+offset*sc,y-7.8*sc,5.6*sc,sc,section)
        roof_form(s,x,y-13.4*sc,w,3.6*sc,sc,section,hip=.15 if section else .53)
    else:
        roof_form(s,x,y-6.4*sc,w,2.6*sc,sc,section,hip=.3)
    s.dimv(y-clear*sc,y,a-7,str(quant(clear)),GOLD,4.5)
    s.dimv(y-rise*sc,y,b+7,str(quant(rise)),RUST,4.5,1)


def gate_panel(s):
    s.panel(18,85,688,560,"阊阖门   /   M0 对扇启闭","平面 1∶50    ·    立剖 1∶100")
    t=Plot(20,pt("A_GATE"),(366,275))
    a,b,c,d=gate_plan(s,"A_GATE",t)
    for i,x in enumerate((a,280,452,c),1):
        s.seg((x,132),(x,149),GOLD,.31,"dim")
        s.seg((x,161),(x,b-2),GOLD,.31,"dim")
        s.bubble(x,155,i)
    for x,y in pairwise((a,280,452,c)):
        s.dimh(x,y,134,str(round((y-x)*50)))
    s.dimv(b,d,a-9,"9000")
    for idx,y in enumerate((b,275,d)):
        s.bubble(c+13,y,"ABC"[idx])
    s.dimh(286,446,386,"90°   净 8000",RUST)
    s.tag(t(GATE.centre),"M0",5.7,RUST,[(0,21)],50)
    s.notes(37,388,["门扇内开，虚线闭锁。每扇 4300 × 300 × 6960。"],11,6.2)
    s.text(682,388,"30 000 × 9 000     地面 +4.000",6.2,TEAL,"end",True)
    s.seg((32,404),(692,404),LINE,.42,"frame")
    gateway_views(s,"A_GATE",222,593,10)
    gateway_views(s,"A_GATE",534,593,10,True)
    s.text(222,621,"南正立面   /   过梁底 +11.000    门楼梁底 +17.400",6.1,INK,"middle",True)
    s.text(534,621,"纵剖    北 ←    /    地坪齐平",6.1,INK,"middle",True)


def carriage(s,x,y,scale,head,col,style=""):
    """北在左。虚、实轮廓共用车轴基点，车身按前后悬不等长放样。"""
    a,b=sorted([x-head*VEH["rear_m"]*scale,x+head*VEH["front_m"]*scale])
    d=VEH["width_m"]*scale/2
    s.rect((a,y-d,b,y+d),"none" if style else "#f5e3c0",col,.68,"rig",style)
    s.seg((x,y-d),(x,y+d),col,.5,"axle")
    for sign in (-1,1):
        s.rect(box(x,y+sign*d*.82,scale*1.25,scale*.26),col,col,.26,"rig")
    s.arrow((x,y),(x+head*scale*4.5,y),col,.66,min(scale*.68,3),"rig")


def sweep_panel(s,stats):
    s.panel(720,85,1246,560,"I01 → 阊阖 → 南街 → 湖桥北端   /   双向扫掠","北 ←     东 ↑    /    轴位逐 50 mm",RUST)
    v=stats["vehicle"]
    for j,(scale,y,start) in enumerate([(5,199,-568),(10,357,-452)]):
        t=Plot(scale,(0,start),(779,y),True)
        s.text(744,y-59 if not j else y-77,
               "全程连续外廓 1∶200    /    浅绿为全程扫掠带，朱车北行，青车南行" if not j else
               "A 区南段放大 1∶100    /    门扇 90° 后实线，量至内皮",6.7,INK,"start",True)
        for a,b,w in [(-579,-568,12),(-568,-452,10),(-452,-399,8),(-399,-340,9),(-340,-334.5,9)]:
            if b<=start and j:
                continue
            l=max(a,start-5.5)
            c=t.rect((-w/2,l,w/2,b))
            s.rect(c,"#f3ebd9",GOLD,.38,"route")
        strip=t.rect((-1.6,start-(5.5 if not j else 0),1.6,-334.5))
        s.rect(strip,"#c6e2d5",TEAL,.52,"sweep")
        for p in BY_KEY["A_GATE"]:
            if p.shape=="abut":
                l,u,r,b=t.rect(p.rect)
                s.rect((l,max(y-58,u),r,min(y+58,b)),SAGE,INK,.53,"cut")
            if p.shape=="leaf":
                s.poly(t.path(p.xy),RUST,INK,.32,"leaf")
        if j:
            swings(s,t,GATE)
        for k in ([-568,-510,-452,-399,-340] if not j else [-452,-430,-399,-380,-358,-340]):
            q=t((0,k))
            if k!=-380:
                s.seg((q[0],y-scale*5.2),(q[0],y+scale*5.2),SAGE,.25,"station","2 1")
            s.text(q[0],y+(72 if j else 44),{-568:"北端 −568",-452:"南端 −452",-399:"坡脚 −399",
                          -380:"门心 −380",-340:"I01  −340"}.get(k,str(k)),5.75,INK,"middle",True)
        for k,hd in ([(-568,-1),(-510,1),(-452,-1),(-399,1),(-380,-1),(-340,1)] if not j else
                      [(-443,-1),(-416,1),(-380,-1),(-353,1)]):
            carriage(s,*t((0,k)),scale,hd,RUST if hd<0 else TEAL)
    s.seg((738,448),(1946,448),LINE,.45,"frame")
    s.text(744,470,"纵向净空    横竖 1∶100    /    朱虚线为 4.8 m 车高加 0.45 m 俯仰预留    /    门梁下实高 7000    ·    直道无转向",6.2,INK,"start",True)
    proj=lambda y,z:(779+(y+452)*10,621-z*10)
    axis=AXIS[:4][::-1]
    for a,b in pairwise(axis):
        s.seg(proj(a[1],a[2]),proj(b[1],b[2]),INK,.87,"road")
        s.seg(proj(a[1],a[2]+5.25),proj(b[1],b[2]+5.25),RUST,.55,"sweep","5 2")
    s.rect((*proj(-384.5,11.8),*proj(-375.5,11)),SAGE,INK,.66,"beam")
    s.dimv(511,581,1565,"7000",GOLD,4.6,1)
    s.dimv(511,528.5,1425,"1750",RUST,4.6)
    s.dimh(779,1309,604,"53000   /   1.887%")
    s.dimh(1309,1499,604,"19000   /   0%")
    s.dimh(1499,1899,604,"40000   /   0%")
    s.text(744,630,f"每向 {v['poses']} 姿态    /    最小侧余 {v['north']:.3f} m    /    桥面单侧余 {v['bridge']:.3f} m    /    桥北停车时，车头至首级还余 {v['gap']:.3f} m",6.3,TEAL,"start",True)


def gate_blowup(s,stats):
    s.panel(1980,85,462,560,"门内净距   /   X 向横断面","1∶50",RUST)
    x,y=2211,325
    s.rect((x-125,y,x+125,y+8),SAND,INK,.54,"cut")
    for sign in (-1,1):
        s.rect(box(x+sign*106,y-70,40,140),SAGE,INK,.5,"cut")
        s.rect(box(x+sign*83,y-70,6,139.2),RUST,INK,.4,"leaf")
    s.rect((x-126,y-156,x+126,y-140),GOLD,INK,.6,"beam")
    s.rect((x-32,y-96,x+32,y),MINT,TEAL,.7,"rig")
    s.rect((x-32,y-105,x+32,y-96),PINK,RUST,.46,"sweep","3 1")
    for a,b in ((-80,-32),(-32,32),(32,80)):
        s.dimh(x+a,x+b,355,str((b-a)*50))
    s.dimh(x-86,x+86,145,"生口 8600")
    s.dimv(y-140,y-105,x+47,"1750",RUST,4.8,1)
    s.dimv(y-140,y,x-140,"7000",GOLD)
    s.tag((x,y-52),"车宽 3200",6.2,TEAL,leader=False)
    s.table(1993,383,[125,311], [
        ("校核","实测 m    /    双向单车分时"),
        ("车轴前后","前 5.500    后 3.500    总长 9.000"),
        ("门扇开足","8.600 − 2 × 0.300 = 8.000"),
        ("侧余","(8.000 − 3.200) / 2 = 2.400"),
        ("顶余","7.000 − 4.800 − 0.450 = 1.750"),
        ("坡折抬头","5.500 / 53 = 0.104，已含在 0.450 内"),
        ("转弯半径","R 12.000，直行曲率 0，分向验算"),
        ("原地掉头",f"外角全圆直径 {stats['vehicle']['turn']:.3f}，桥上禁掉头")
    ],23,6.4,RUST)
    s.notes(1996,593,["闭门时整车候在外侧，门扇完全归边后入洞。",
                       "北端与南端是两次独立进车工况。步行从西街退廊门。"],19,6.45)



def kitchen_block(s):
    sheet_strip(s,IN,18,1738,707,450,150,"内厨   /   日常膳食")
    s.panel(18,2651,707,209,"内厨送膳   /   借门外公共前场","1∶500    ·    无独立膳道")
    t=Plot(2,(-230,-410),(121,2702))
    # 前场只画步行复核的虚线，不加路缘、不穿西垣。
    for a,b,p in WALLS:
        if -405<=min(a[1],b[1]) and max(a[1],b[1])<=-360 and b[0]<0 and a[0]<0:
            s.poly(t.path(p.xy),SAGE,INK,.43,"wall")
    ref_hall(s,t,IN)
    for k in ("A_BED","A_GATE","A_W7"):
        s.rect(t.rect(env(k)),SAND,INK,.53,"building")
    s.seg(t((0,-340)),t((0,-393)),GOLD,.8,"route")
    s.line(t.path(PUBLIC),RUST,.66,"route","4 2")
    s.tip(t(PUBLIC[-2]),t(PUBLIC[-1]),RUST,3.6)
    s.notes(32,2692,["验膳封匣后沿公共平地到门外，入宫与车驾错时。虚线仅为步行验算，阊阖闭锁即候。"],13,6.25)
    for k,v in (("A_IN","内厨"),("A_BED","天床"),("A_GATE","阊阖门")):
        s.tag(t(pt(k)),v,6,TEAL,limit=48)
    s.panel(739,1738,730,1122,"天厨   /   典礼盛馔与南出膳道","1∶100    A_CHEF")
    t=Plot(10,CH.centre,(943,2130))
    hall_plan(s,CH,t)
    s.north(1430,1816)
    s.text(1130,1815,"东垣外   /   南北穿行",7.25,TEAL,"start",True)
    s.notes(1130,1846,[
        "北 M2 收材，西列四灶邻切配案。","东墙料架离火，东南洗釜验膳。","南端封食，M1 外接折向东的短坪。",
        "出坪后以 X +225 锁定膳道中线。","立面朝南，建筑轴心 Y −775.500。",
        "出檐留在原 28 × 62 m 包络内。"],21,6.4)
    s.table(1128,1993,[108,199],[
        ("折点","Y, Z m"),
        ("出厨","−744, +35"),
        ("东垣外","−580, +20"),
        ("过渠","−510, +15"),
        ("I04","−340, +1"),
        ("接 B 区","−300, +1")
    ],24,6.8)
    s.notes(1130,2176,["净宽 4000   /   净高 4000","最大纵坡 9.146% < 12%","引渠交叉按 001 图 08 验算。",
                         "援宴续接三台道和地面客道，","走阁道下方，不登架空廊。"],22,6.4)
    s.bar(1140,2357,10)
    summary(s,CH,758,2473,694)
    s.seg((751,2503),(1457,2503),LINE,.43,"frame")
    for i,kind in enumerate("SA"):
        projection(s,CH,919+364*i,2641,10,kind)
    s.seg((751,2676),(1457,2676),LINE,.43,"frame")
    projection(s,CH,1104,2822,10,"B")


def small_works(s):
    s.panel(1483,1738,959,348,"天床   /   阊阖门外西侧","1∶100    /    A_BED")
    t=Plot(10,pt("A_BED"),(1726,1904))
    for p in BY_KEY["A_BED"]:
        footprint(s,t,p)
        if p.shape=="desk":
            s.tag(t(p.pos),"候命案",5.5,TEAL)
    s.dimh(1546,1906,1805,"36000")
    s.dimv(1834,1974,1538,"14000")
    for i,a in enumerate((-15,-9,0,9,15)):
        s.bubble(1726+a*10,1990,i+1)
    for a,b in pairwise((-15,-9,0,9,15)):
        s.dimh(1726+a*10,1726+b*10,2014,str((b-a)*1000))
    s.notes(1510,2040,["地坪 +4.000    /    两榻各 7200 × 2600 × 650    /    灯柱独立落位",
                        "东缘 X −44.000    ·    远离御道中线，不占车道。"],17,6.35)
    for j,kind in enumerate(("南立面","南北剖面")):
        x,y=2190,1878+j*136
        s.text(1985,y-78,kind+"    /    灯顶 +8.800",6.6,INK,"start",True)
        wd=360 if not j else 140
        s.rect((x-wd/2,y,x+wd/2,y+4.8),SAGE,INK,.5,"cut")
        for i in (-1,1):
            q=x+(150 if j==0 else 52)*i
            s.rect((q-2.5,y-37,q+2.5,y),GOLD,INK,.4,"building")
            s.circle(q,y-42.25,5.75,SAND,INK,.47,"lamp")
            if not j:
                s.rect(box(x+i*90,y-3.25,72,6.5),SAND,GOLD,.48,"building")
        if j==0:
            s.rect((x-15,y-9,x+15,y),SAND,GOLD,.43,"building")
        else:
            s.rect((x-13,y-6.5,x+13,y),SAND,GOLD,.48,"building")
        s.dimv(y-48,y,x+wd/2+10,"4800",GOLD,4.8,1)
    s.panel(1483,2100,959,386,"西垣廊门   /   M3 斜接 I05","平立剖 1∶80    /    A_GAL")
    t=Plot(12.5,pt("A_GAL"),(1712,2264))
    a,b,c,d=gate_plan(s,"A_GAL",t)
    s.dimh(a,c,b-11,"10000")
    s.dimv(b,d,a-7,"8000")
    s.dimv(b+12.5,d-12.5,c+9,"6000",RUST,4.8,1)
    s.seg(t((-230.8,-474)),t((-236,-474)),PURPLE,.68,"route","4 1.6")
    s.seg(t((-236,-474)),t((-250,-474+14*16/44)),PURPLE,.68,"route","4 1.6")
    s.tag(t((-236,-474)),"M3",6,TEAL,[(0,-19)],54)
    s.notes(1505,2376,["东启 90°    洞口 6400    门扇 200    开足净 6000",
                        "净高 5600    路槽 4000    阁道走面 +25.000",
                        "斜接面从廊门向西南，水口以南、上辅以北。",
                        "阁道架空，沿途不加下文昌或驿道的楼梯。"],22,6.3)
    gateway_views(s,"A_GAL",1986,2287,12.5)
    gateway_views(s,"A_GAL",2265,2287,12.5,True)
    s.text(1986,2318,"西立面",6.3,INK,"middle",True)
    s.text(2265,2318,"东西纵剖",6.3,INK,"middle",True)
    # 交界两侧宽度为同一斜断面，图签仍在 A 区侧。
    tt=Plot(8,pt("I05"),(1970,2463))
    road_plan(s,tt,GAL,4,PURPLE,"#e8e4ed",True)
    s.seg((1970,2360),(1970,2475),RUST,.6,"boundary","5 2")
    s.text(2000,2360,"I05   /   1∶125     接 D 层",6.25,PURPLE,"start",True)
    s.text(2310,2454,"廊门 → I05     宽 4 m    平接",6.1,PURPLE,"end")
    s.panel(1483,2500,582,360,"垣外与内街   /   分段净距和交接","施工复核    ·    m")
    s.table(1498,2544,[63,133,136,220],[
        ("区段","有效边界","控制高程","施工约束"),
        ("内厨","X −220 至 −170","灶面地坪 +7.000","前场西段消高差 3 m，走宫门传膳。"),
        ("阴德库","西街 Y −390","官署 +4.000","贴西侧入账，向北不占引水低地。"),
        ("横街","Y −424","街口 +4.472 → +4.000","支线到尚书南门、大理北门，案卷绕门扇。"),
        ("阊阖","X ±4.000","净高 7.000","梁下和门扇内皮控制车道，仪卫退到墩外。"),
        ("廊门","Y −474","架空 +25.000","内接西街坡廊，过 I05 交 D 区。"),
        ("天厨","X +223 至 +227","出厨 +35.000","跨渠走板后经 I04，走东垣外地面膳道。")
    ],28,6.9)
    s.notes(1504,2780,["相机    檐灯跟随屋顶转投影。闭门挡视，门洞、格窗与墙心各自保留轮廓。",
                       "走面    院内、门槛和桥面连续，按各自楼板保留拾取与物理碰撞。远侧院落不联切。",
                       "联查    西垣廊门与两水口见 001    ·    两史、桥面与三路见 003    ·    御阶上段见 002"],24,7.1,SAGE)
    s.panel(2078,2500,364,360,"阊阖门楼   /   上架揭顶","1∶100     北 ↑",GOLD)
    upper=Plot(10,pt("A_GATE"),(2260,2666))
    s.rect(upper.rect(env("A_GATE")),"none",PURPLE,.44,"projection","3 1")
    header=next(p for p in BY_KEY["A_GATE"] if p.shape=="header")
    s.rect(upper.rect(header.rect),SAND,INK,.59,"beam")
    xs=sorted({upper(p.pos)[0] for p in GATE_UPPER})
    ys=sorted({upper(p.pos)[1] for p in GATE_UPPER})
    s.dimh(2110,2410,2553,"30000")
    chain=[2110,*xs,2410]
    for a,b in pairwise(chain):
        s.dimh(a,b,2582,str(round((b-a)*100)))
    for i,x in enumerate(xs,1):
        s.bubble(x,2602,i)
        s.seg((x,2609),(x,2716),SAGE,.32,"axis","3 1")
    for i,y in enumerate(ys):
        s.bubble(2425,y,"AB"[i])
        s.seg((2107,y),(2417,y),SAGE,.32,"axis","3 1")
    for p in GATE_UPPER:
        footprint(s,upper,p)
    s.dimv(*ys,2104,"6480",GOLD,4.4)
    s.notes(2098,2742,["柱底 +11.800    /    门楼梁底 +17.400    /    脊 +21.000",
                       "上下分层    三开间各 7200    一进 6480    梁下 5600",
                       "八柱方础 840 × 840    檐柱直径 520    端轴至檐 4200",
                       "承梁外廓 29400 × 8400    竖厚 800    不增行走层",
                       "门楼、额枋、侧灯随上盖切隐，门墩与下层通道保留。"],22,6.1,SAGE)


def plate_four(stats):
    s=Plate(4,2460,2906,"南部平地与垣外   /   阊阖门、三司、两厨",
            "04    紫微宫    ·    南街直达湖桥    /    天床、西垣廊门与宫门到发",
            "启闭 1∶50      单体 1∶80、1∶100      通行 1∶200")
    gate_panel(s)
    sweep_panel(s,stats)
    gate_blowup(s,stats)
    for h,x,w,name in [(SH,18,820,"尚书院   /   批红大堂与诏令封发"),
                       (LA,852,782,"大理院   /   平刑复核堂"),
                       (YI,1648,794,"阴德库   /   功过账库与赈粮契")]:
        sheet_strip(s,h,x,658,w,557,170,name)
    kitchen_block(s)
    small_works(s)
    return s.svg()



# ---------- 施工说明和逐件台账。分册中的图、坐标、尺寸、反证从同一批对象生成 ----------
def md_table(head,rows):
    def line(row):
        return "| "+" | ".join(str(x).replace("|","／") for x in row)+" |"
    return "\n".join([line(head),line(["---"]*len(head))]+[line(row) for row in rows])


def manual(stats,xml):
    v,w=stats["vehicle"],stats["water"]
    count=stats["objects"]
    text=[]
    write=text.append
    write(f"""# TG-A　紫微宫与内湖建筑施工说明与物件清册

[总控放样表](天宫世界UE5施工规范与放样表.md) · [TG-00 原幅](天宫UE5总控与坐标分区图.svg) · [单源坐标](../技术参考/天宫UE5放样坐标.json) · [生成与复验脚本](../技术参考/天宫施工图_TG-A.py) · [逐件 JSON](../技术参考/天宫施工物件清册_TG-A.json)

**阶段 2 · TG-A 单区施工放样**　`{C["contract_version"]}`，源文件 SHA-256 前 12 位 `{DIGEST[:12]}`。全区 33 处地标、{len(HALLS)} 栋殿堂营舍、{count} 个独立物件。分幅下方可打开原图。按图签纸幅 100% 输出，1∶50、1∶80、1∶100 的 1 m 依次量得 20、12.5、10 mm。总平定位与局部纵剖另标比例。SVG 点到物件可查标题中的单件 ID、名称和三围。

从天津沿御道北行，先遇阊阖门，穿三司之间的长街到南桥头。过内湖后，西路进皇室宫苑，东路通勾陈六军和天柱，中路登五帝内座、帝居。虚宿来路止于北墙外。天厨和内厨都在墙外，只有天厨沿东垣另接膳道。""")
    write(md_table(["图号与原幅","施工内容","纸幅 mm","物件","可见文字","轮廓反算最大差 mm"],[
        (f"[{sid}](TG-A/{sid}.svg)",name,f"{q['w']} × {q['h']}",q["objects"],q["texts"],f"{q['delta_mm']:.4f}")
        for sid,q,name in zip(PAPER_IDS,xml,["总平、纵剖、水工、交界","北部山脊四殿与上段御阶",
                             "北岸三路、两史、五院六营、天柱与湖桥","阊阖门、三司、天床、两厨和廊门"])]))
    write("""## 一　皇城定位与水工

![TG-A-001 紫微宫皇城总平、南北纵剖与内湖水工](TG-A/TG-A-001.svg)

[打开 TG-A-001 原幅](TG-A/TG-A-001.svg)　总平与南北剖均为 1∶500，水工纵剖横 1∶500、竖 1∶40。坐标沿 +X 向东、+Y 向南、+Z 向上。A 区属于 `L_TG_ZiWei`，原点 (0, −510, 0) m。层界 X [−280, 240]、Y [−900, −340]、Z [−16, 110] m。图中地色带标明山脊、山麓、平原，实际施工高度取断面及各栋地坪。

### 六个交界断面

从参考切线起点看向终点，左下、右下、右上、左上同序交接。两端分别以本层原点加 `local_mm` 和 `section_local_mm`，再与本区施工中心和按半宽反推的四角逐项比较。湿断面由床底起算，中心 Z 仍取常水面。H06 沿 D 侧引渠来向斜交，I05 沿廊门至交界方向斜交。两处不能沿 X 边界裁平，也不在邻区重复铺桥板。""")
    write(md_table(["接面","对接与去向","中心 XYZ m","宽 × 高 m","本侧最大坡 / 限值 %","误差 m"],[
        (k,name,cat(pt(k)),cat([PORT[k]["width_m"],PORT[k]["clear_m"]]," × "),
         f"{FACES[k].slope:.3f} / {fmt(PORT[k]['grade_max_pct'])}",f"{stats['error']:.3f}")
        for k,name in zip(PORT_IDS,["B 中台御道入 A","A 天厨东垣外南接 B 三台道","A 西垣廊门交 D 架空阁道",
             "F 虚宿南脊入 A 止步段","D 引渠向 A，穿少辅与上辅之间","A 经上弼与少宰之间向 B 东出"])]))
    write(md_table(["接面","左下世界 mm","右下世界 mm","右上世界 mm","左上世界 mm"],
                   [(k,*(cat(a) for a in FACES[k].points()[1:])) for k in PORT_IDS]))
    write("""I56 是交界控制面。沿南脊再行 21 m 至 (0, −879, +62) 的墙脚，墙身至 Y −871，中心 Y −875。北墙与两肩连续实封，墙顶 +70。南端右枢、左枢夹阊阖门。西垣廊门在西引水口以南、上辅楼以北，门内由西街上坡接入。西七楼、东八楼均用 12 × 10 m 基座，下台高 6 m，候望层梁下 5.6 m，盖顶再起 4.4 m。十五楼分楼切顶。

**本区取舍 B**　总控图南垣只画楼心间概线。直接加厚会切入大理院与阴德库。西南经 (−222, −384)、(−160, −384)，东南经 (153, −380) 转折，常规墙厚 3.2 m，楼心、门洞和院界保持原位。代价是南墙增加折角。移动任一院界或楼心时，重验墙身、街巷、内厨送膳和阊阖到发。

### W2 自流与桥下空隙""")
    write(md_table(["节点","位置","水带宽 m","床底 m","常水 m","汛水 m","常水深 m"],[
        (k,WET[k]["name"],fmt(WET[k]["width_m"]),fmt(WET[k]["bed_m"]),fmt(pt(k)[2]),fmt(WET[k]["flood_m"]),
         fmt(pt(k)[2]-WET[k]["bed_m"])) for k in FLOW]))
    write(f"""H06 到 H07 常水落 {w['head']:.3f} m、汛水落 {w['flood']:.3f} m，最低常水深 {w['depth']:.3f} m。西口前床底抬高 0.050 m，按常水和汛水两条水面线验流向。斜接段以 Y [−512, −508] 的内接带查连续性，至 X −264 后用 Y [−514.5, −505.5] 的 9 m 水带。两洲与水带最小间隔 {w['isle']:.3f} m。水只在 SPLIT、JOIN 与 W1 联系，东出经下台东桥和灵台西侧回河。

西洞净宽 10 m、东洞 11 m，梁底 +1.600，水道分别留宽 9 m 与 10 m。内湖桥下汛水至梁底，桥心 {w['centre']:.3f} m，整板最小 {w['free']:.4f} m，超过 1 m 控制值 {w['free']-1:.4f} m。天厨跨东渠的接板按实际坡折安放，汛期竖向净余不低于 {w['food']:.3f} m。这里核水道连通、梁下空隙和几何水头，未推算洪峰流量、冲淤或船只通航许可。""")
    write(md_table(["滩缘","折点 XY m，依次闭合"],[(f"小洲 {i+1}"," → ".join(f"({cat(p)})" for p in poly))
                                             for i,poly in enumerate(ISLANDS)]))
    write("""## 二　北部山脊与上段御阶

![TG-A-002 帝居、五帝内座、四辅、六甲建筑平立剖](TG-A/TG-A-002.svg)

[打开 TG-A-002 原幅](TG-A/TG-A-002.svg)　帝居平面 1∶50，四殿立剖、配殿平面和御阶 1∶100。御前居中，西侧寝榻、东侧读书榻以屏隔开。昊天御座坐在 +55.750 的须弥坛上，南接 5 级 150 × 400 mm 石阶。御案局部 Y +1.600 m，案后到首级净 2.950 m。图中浅绿通道宽 2.800 m，自中轴到达点向两侧绕案，在五级陛前回到中线。坛上从阶顶到座前留 1.850 m。御案以西是诏书玉印台，以东只放照界秘器供台，秘器名称和样式留待定。五帝内座是山脊便殿。常朝的凌霄殿、五帝礼座仍在太微。

**中轴取舍 B**　五帝内座的东西礼台抬高 450 mm，南、北、中礼台用 180 mm 嵌石与 +40 地坪齐平。内座南北两樘仪门向内开启，扇尖间净 3.120 m，横向可达东西礼台。两樘仪门净宽 8 m，门楣净高 6.2 m，中轴 10.4 m 范围抬梁至 6.56 m，侧廊梁下仍取 5.6 m。正陛丹陛石宽 1600，嵌在每级中央。任何改成实心高台、通长坡石或高槛的版本都要重验穿堂净距。

按地标外框之间的 33 m 空隙硬升 15 m，坡度会到 45.455%。本图将内座殿身向南收至 Y [−768.9, −746.1]，帝居殿身向北收至 Y [−851.5, −816.5]，利用两侧露天前坪布阶。地标中心、五帝内座 +40 与帝居 +55 均保留。四辅和六甲从南礼阶顶的平坪分出。""")
    write(md_table(["御阶段","起 Y → 止 Y m","Z 起 → 止 m","段数 × 每段级数","踏高 × 深 mm","段间歇台 mm","踏段坡度 %"],
        [(r.name,cat([r.start,r.finish]," → "),cat([r.low,r.high]," → "),f"{r.flights} × {r.count}",
          f"{quant(r.riser)} × {quant(r.tread)}",quant(r.landing),f"{100*r.riser/r.tread:.3f}") for r in RISES]))
    write(f"""五段共 {stats['steps'][0]} 级，净宽 8000，最大踏段坡度 {stats['steps'][1]:.3f}%，限值 38%。湖桥北端、Y −631、−707、−759、−829 的控制标高逐点对齐。踏步计一个升高配一个进深，每段上口最后一级进深计入本段。前坪和歇台另计。""")
    write("""## 三　北桥头三路与临湖诸院

![TG-A-003 北极五星宫苑、两史值所、勾陈六军、天柱与湖桥](TG-A/TG-A-003.svg)

[打开 TG-A-003 原幅](TG-A/TG-A-003.svg)　定位图 1∶250。殿舍、营地、桥面和桥下平面 1∶100，天柱、湖桥横剖 1∶80。桥首北至 Y −568，桥面 +5。栏板向外挑 300 mm，栏内 X [−5, +5]，全长 116 m。主板厚 2 m，底 +3。两岸石台承住桥板端部，北台长 4 m、南台长 5 m。六道分水墩为 R1000 圆头，底 −4.400、顶 +3.000。沿 Y 的轴距见桥面纵剖，中央水孔净宽 28 m。

- **西路**　从分流坪沿湖畔松石进 G5 临湖院，在苑内上至 G4 西斋、G3 东榭和 G1 西阁、G2 正堂。北极五星对应五个独立地坪，最低 +19，最高 +26。女史北、柱史南，均在宫苑以东、御阶以西。女史传漏用钟与铜壶，柱史记过、取档用西案和北架。
- **中路**　从 (0, −573, +5) 直行，首级 Y −580。Y −631 的 +16 平坪接柱史，Y −683 的 +24 平坪接女史。两支口均留 3.2 m 净带。
- **东路**　经集结坪入勾陈六军。B1–B3 北列地坪 +20，B4–B6 南列 +18。横道 +19，点验台和军鼓靠南。巡防路由营前向东抵天柱，天柱位于营地与东垣之间。""")
    write(f"""天柱底磐 12 × 12 m，底 +17，顶 +44。取台面上 1.6 m 为工作眼高，西南眼点至北桥头线和第六营完整屋脊包络的最小高差 {stats['sight'][0]:.4f} m。东南眼点至少弼楼的线不穿营舍。只验表中两线，雾、地形细部、终模和观察者是否认出具体人物留实装复核。""")
    write(md_table(["观测方向","眼点 XYZ m","目标 XYZ m"],[(name,cat(a),cat(b)) for name,(a,b) in
              zip(["桥北端","少弼楼"],SIGHT)]))

    write(f"""## 四　南部平地、阊阖门与两厨

![TG-A-004 阊阖门、三司、天床、内厨、天厨与西垣廊门](TG-A/TG-A-004.svg)

[打开 TG-A-004 原幅](TG-A/TG-A-004.svg)　阊阖门平面和车体断面 1∶50，廊门 1∶80，官署及厨院 1∶100。御道与长街全段 1∶200，南桥头至 I01 放大至 1∶100。

**门洞 M0**　洞口 8600，扇厚 300，每扇长 4300、高 6960，上下各留 20。门扇向北开启，铰轴在 X ±4.300、Y −378.500。门前清道后启扇，90° 实开净宽 {v['width']:.3f} m，梁底 +11.000。关闭状态的斜收对缝、开足外廓及开启中的扇区由同一铰轴计算。侧灯投影避开通道。门楼敞构另见本图右下。柱底 +11.800、梁下 +17.400、正脊 +21.000。八根檐柱承在抬梁上，上架随屋盖切隐，没有额外行走层。

**龙车凤辇**　按车轴前 5.5、后 3.5、宽 3.2、高 4.8 m。I01 至门心 40 m，过门续直 19 m 仍为 +4，至 `A_FLAT` 后以 53 m 抬升 1 m，南桥头至北桥头平行 116 m。每方向查 {v['poses']} 个姿态，每步不超过 0.05 m，再用各段的前后端解析并集查连续扫掠。全线保持 X = 0，横向采样误差为 0，曲率 0 满足 R ≥ 12 m。两次独立单车直行，未承诺桥上会车或回转。""")
    write(md_table(["工况","测值","控制与余量"],[
        ("北行 / 南行单侧",f"{v['north']:.3f} / {v['south']:.3f} m","阊阖门和 8 m 南街同为最窄处，均超 0.5 m 下限 1.9 m"),
        ("桥面单侧",f"{v['bridge']:.3f} m","以内侧栏面计"),
        ("门梁下有效顶余",f"{v['head']:.3f} m","已扣俯仰 0.450，超过 0.500 下限 1.250"),
        ("最大坡 / 车头升幅",f"{v['grade']:.3f}% / {v['rise']:.4f} m","驭轴至较长端，整段保留 0.450 m"),
        ("北端至首级",f"{v['gap']:.3f} m","车轴抵 Y −568，车头伸至 Y −573.5"),
        ("最小半径整圆外径",f"{v['turn']:.3f} m","不在桥上掉头。闭门停在门外，步行可退西街、廊门")]))
    write("""**三司**　Y −424 横街连接尚书院南口与大理院北口。尚书院西侧收退文，正堂批红，东侧封发诏令。大理院分移卷、核简和当庭核证位。阴德库由西街入内，两侧功过簿柜和后屏围出核销位。门闭后从外街看不到内账。门外西侧天床保留候驾空间。

**两厨与廊门**　西南内厨在垣外 +7 平地，切配、试毒验膳、装匣后经门外公共前场入阊阖门。图 004 的红虚线只记录走法，不开独立膳道，关门即候。东北天厨北收南发，南出至 (+225, −744, +35)，沿东垣外经 I04 接三台、太微平原。援宴时仍走地面到阁道下方。西廊门 M3 向东开，生口 6400、实开 6000。阁道走面 +25，斜出 I05，D 区接跨引渠段。""")
    write("""### 支路放样与复核

支路按折线两侧各 1.6 m 放样，膳道、阁道各 2 m。转角加同宽正方形，防止两段相接遗漏外角。把每个障碍沿路投影，在前后端分别取纵坡标高，加净高后取保守外廓，查立柱、门扇、外墙、陈设和桥栏等单件。支路取 2.4 m 工作净高，I04、I05 取各自交界限值。""")
    write(md_table(["路段","通行带 m","折点 XYZ m，依序接面","最大坡 %"],
        [(k,"4" if k in ("天厨膳道","阁道") else "3.2"," → ".join(f"({cat(p)})" for p in q),
          f"{max(100*abs(a[2]-b[2])/distance(a,b) for a,b in pairwise(q)):.3f}")
         for k,q in [*ROUTES.items(),*[(f"苑内 {i+1}" if i<4 else f"营内 {i-3}",v1) for i,v1 in enumerate(LANES)],
                     ("内厨借前场",PUBLIC),("天厨膳道",CHEF),("阁道",GAL)]]))
    write("""## 五　轴网、拆件与相机

所有单体用 PAL 盛唐大明宫高台木构母本。表中轴距从西向东、从北向南，檐边到第一道柱轴另看出檐值。各栋重启数字轴和字母轴，A—A 经栋心向北看，B—B 经栋心向东看。檐柱直径 520、方础 840 × 840 × 200，内金柱直径 640、方础 1000 × 1000 × 240，墙厚 480。立剖中浅棕色柱身为剖位后方投影。梁底相对 +5.600，侧灯底相对 +4.600。标准门均向内开，每扇厚 120，洞宽 3600，开足净 3360 × 4200。帝居和五帝内座每扇厚 200，生口 8400。每栋 C1、C2 在南墙，C3、C4 在北墙，西起编号。窗洞 2400 × 2600、窗台高 1000。屋脊高度为含瓦脊的上限。

四周回廊以柱础内缘量到墙外皮，最窄 3540。工作角色直径取 900，主廊按 2800 与直径 2.5 倍的大者，交战节点另核直径 3 倍。两史和院外支路为步行工作面，承重地坪不纳入前景抠洞。""")
    write(md_table(["图","栋号","栋心 XYZ m","东西柱距链 mm","南北柱距链 mm","出檐 mm","四廊净 mm","切顶 / 脊顶 m"],
        [(PAPER_IDS[SHEET[h.key]-1],h.block,cat(h.centre),
          *[" + ".join(str(round((b-a)*1000)) for a,b in pairwise(axis)) for axis in (h.xs,h.ys)],
          quant(h.eave),round(h.aisle*1000),cat([h.z+h.cap,h.z+h.peak]," / ")) for h in HALLS.values()]))
    write("""- **切顶**　帝居 `FG_TG_A_HOME_01_ROOF` 在 +60.400 对应切面，墙心保留实封 Top Cap。各屋按本层 +5.400 设置切顶参照，抬高的明间按分组处理。檐口、瓦当和挂灯随屋盖切到 Cast Shadow Only。五院六营按栋号独立，不联切。门口与室内分别触发，退出延时 0.15 秒。
- **碰撞与拾取**　门闭时 VisionBlocker 与迷雾有效。近侧廊柱、屏、窗和灯允许 Cutout，地面、桥板、丹陛和台阶始终保留碰撞。分离 ActorFloor 与 ViewFloor。隐藏层退出拾取，命中遮蔽层时可短显阻挡约 0.5 秒。上行过 65%、下行低于 35% 再换层。
- **建模边界**　底面中心是位姿基点。桥按桥面、洲按滩缘、阶按折面、屋顶按坡面、宫墙按分段收坡建模。三围给出构件外接尺寸，不能直接把屋顶、埋入地坪的礼石或斜面做满盒碰撞。墙、窗、梁、柱按单件放样。柱础同柱、斗栱瓦当同屋盖，按一体构件落位。""")
    access=stats["access"]
    write(f"""**室内取用复核**　以直径 0.9 m 为假设，从每栋南口沿 250 mm 方格向四邻寻路。遮挡外廓向外加 450 mm 和半格余量，禁止斜穿家具角。双门建筑还要走通北口。逐一找落地案、灶、榻、卷架、铜壶、水槽与礼台旁 1.25 m 内可达的站位，{len(access)} 栋共 {sum(n for n,d in access.values())} 件。各件最近可达站位到外廓的距离，最大值为 {max(d for n,d in access.values()):.3f} m。五院星籍案的局部 X 取 −4.800 m，给北侧卷柜让路。此处仅验平面可达，取卷朝向、举手和多人让行需进引擎复测。""")
    write("### 地标归属与人物锚点")
    write(md_table(["地标","图","名称","基点 XYZ m","控制 L × W × H m","使用人或职掌","件数"],
        [(k,PAPER_IDS[SHEET[k]-1],o["name"],cat(pt(k)),cat(o["size_m"]," × "),"、".join(o["people"]) or "—",
          len(BY_KEY[k])) for k,o in LM.items()]))
    write("""## 六　校验、反例和联查

**验收范围**　Python 几何与 XML 反读，加本机 Edge 字形和图线检查。单人自审。图纸几何结论限于本版工作外廓和控制面，未作 UE5 白盒实玩、结构承载、流体模拟或镜头实机测试。引擎复验时用 35° 与 60° 俯角分别进门、贴墙、过桥和回访。门关闭时不应漏看相邻房间，切顶后不能把桥面、歇台和通行碰撞一起隐藏。

在仓库根目录可重复执行下列命令。第一条重建本册，后两条只读。Edge 用独立临时目录，完成后清除 PNG、HTML 与浏览器配置。图面检查为全部可见文字实际包围盒与所有描边逐段比较，含轴网、门扇、窗、题签和引线。""")
    write("```powershell\npython 技术参考/天宫施工图_TG-A.py\npython 技术参考/天宫总控校验.py --check --objects 技术参考/天宫施工物件清册_TG-A.json\npython 技术参考/天宫施工图_TG-A.py --check --edge\n```")
    write(f"**正向复核**　{count} 件均核对坐标、层组和图纸所在分区。6 个交界逐端还原，共 30 对点，最大残差 {stats['error']:.3f} m。{stats['doors']} 扇门逐一查闭合、全开和中途扫掠。下列 {len(stats['negatives'])} 项逐一修改内存中的校验输入，每次必须触发相应故障码。改变高程、障碍、启闭方向、使用车辆或水位时重跑。")
    write(md_table(["序","预期故障码","反例输入与判据","结果"],[(i,"`"+code+"`",s,"按预期拒绝")
                   for i,(code,s) in enumerate(stats["negatives"],1)]))
    write("""**联查记录**　基线 `cd11f38`。阶段 1 总控文件按工作区现行版只读核对。逐级回看[洪荒总图](../神州舆图/洪荒地理简图.svg)、[钟山总图](钟山天庭总图.svg)、[紫微垣内宫图](紫微垣内宫图.svg)与[布局正文](天宫布局与星官.md)。北脊止步见[蛟龙山](蛟龙山区域地形图.svg)。西引与廊门查[西北天门与瑶池](西北天门与瑶池图.svg)、[瑶池北廊](瑶池宫北廊图.svg)。御道、膳道与东泄查[三台剖面](三台地势剖面图.svg)、[太微朝堂](太微垣朝堂图.svg)。职责与器物参照[钟山人物志](../人物设定/03_钟山天庭.md)，遮挡参照[相机技术方案](../技术参考/俯视角CRPG室内与建筑相机技术方案.md)。本轮只更新 TG-A 四图及本区脚本、清册和手册。旧图及主文保留，阶段 3 合拢时复核南垣概线与各区实际接面。

## 七　单件施工物件全表

`world_cm` 是 UE 世界厘米，`local_m` 是相对地标的米坐标。三轴转成整数毫米后逐一满足 `10 × world_cm = 10 × building.world_cm + 1000 × local_m`。不再叠加层原点。三围为未旋转尺寸，yaw 自东朝南为正。门扇采用开足 90° 的放样姿态，闭合用注记中的铰轴复位。共用字段为 `zone = TG-A`、`sublevel = L_TG_ZiWei`、`arch_style = PAL`。每行对应 JSON 一件和 SVG 一条可检索的 `data-object` 主轮廓。""")
    for k,b in LM.items():
        group=BY_KEY[k]
        write(f"### {k}　{b['name']}（{len(group)} 件）")
        write(md_table(["ID","名称","图","L × W × H mm","世界 XYZ cm","局部 XYZ m","yaw °","FadeGroup","相机","材质族","构造或使用"],
            [("`"+o["id"]+"`",o["name"],o["sheet"]," × ".join(map(str,o["size_mm"])),cat(o["world_cm"]),
              cat(o["local_m"]),fmt(o["yaw_deg"],8),"`"+o["fade_group"]+"`",o["camera_rule"],o["material_group"],o["note"])
             for o in (p.row for p in group)]))
    return "\n\n".join(text)+"\n"



LINK=re.compile(r"(!?)\[([^\]]+)\]\(([^)]+)\)")


def check_doc(doc,svgs,rows):
    links=LINK.findall(doc)
    imgs=[(caption,k) for flag,caption,k in links if flag]
    need(len(imgs)==4 and all(k==f"TG-A/{sid}.svg" and caption.startswith(sid)
                               for sid,(caption,k) in zip(PAPER_IDS,imgs)),"EMBEDS",imgs)
    for _,_,path_ in links:
        p=(MANUAL.parent/path_).resolve()
        need(p.is_relative_to(ROOT) and p.is_file(),"BROKEN_LINK",path_)
    for i,(_,k) in enumerate(imgs):
        need((MANUAL.parent/k).read_text(encoding="utf-8-sig")==svgs[i],"DOC_IMAGE",k)
    table=[s.split(" | ") for s in doc.splitlines() if s.startswith("| `TG-A-")]
    need(len(table)==len(rows),"DOC_COUNT",len(table))
    seen={}
    for a in table:
        oid=a[0][3:-1]
        need(oid not in seen and len(a)==11,"TABLE_ID",a)
        seen[oid]=a
    for o in rows:
        q=seen[o["id"]]
        need(q[1]==o["name"] and q[2]==o["sheet"] and q[3]==" × ".join(map(str,o["size_mm"])) and
             q[4]==cat(o["world_cm"]) and q[5]==cat(o["local_m"]) and q[6]==fmt(o["yaw_deg"],8) and
             q[7]=="`"+o["fade_group"]+"`" and q[8]==o["camera_rule"] and q[9]==o["material_group"]
             and q[10]==o["note"]+" |","DOC_ROW",o["id"])
    return len(links)


def doc_preview(doc):
    """渲染本手册实际使用的 Markdown 子集，图片、表格、标题和链接均由文件原文解析。"""
    def inline(t):
        t=ESC(t)
        t=LINK.sub(lambda q:(f'<img alt="{q[2]}" src="{q[3]}">' if q[1] else
                             f'<a href="{q[3]}">{q[2]}</a>'),t)
        t=re.sub(r"`([^`]+)`",r"<code>\1</code>",t)
        return re.sub(r"\*\*(.+?)\*\*",r"<b>\1</b>",t)
    out=[f'<base href="{MANUAL.parent.as_uri()}/">',
         '<style>body{font:16px "Microsoft YaHei";color:#193845}article{max-width:1550px;margin:auto}'
         'table{width:100%;border-collapse:collapse;font-size:14px}td,th{padding:5px;border:1px solid #becdc6}'
         'th{background:#e1eee8}img{display:block;width:100%}code{overflow-wrap:anywhere}</style><article>']
    in_table=False
    in_code=False
    for line in doc.splitlines():
        if line.startswith("```"):
            out.append("</pre>" if in_code else "<pre>")
            in_code=not in_code
            continue
        if in_code:
            out.append(ESC(line))
            continue
        if line.startswith("|"):
            if line.startswith("| ---"):
                continue
            cell="td" if in_table else "th"
            if not in_table:
                out.append("<table>")
                in_table=True
            out.append("<tr>"+"".join(f"<{cell}>{inline(x.strip())}</{cell}>" for x in
                                       line.strip().strip("|").split("|"))+"</tr>")
            continue
        if in_table:
            out.append("</table>")
            in_table=False
        if line.startswith("#"):
            tag="h"+str(line.index(" "))
            out.append(f"<{tag}>{inline(line.lstrip('# '))}</{tag}>")
        elif line.strip():
            out.append("<p>"+inline(line)+"</p>")
    out.append("</table></article>" if in_table else "</article>")
    out.append("""<script>window.addEventListener('load',async()=>{
      await document.fonts.ready;
      const pics=Array.from(document.images);
      await Promise.all(pics.map(img=>img.decode().catch(()=>{})));
      const r={titles:pics.map(p=>p.alt),sizes:pics.map(p=>[p.naturalWidth,p.naturalHeight]),
        rows:Array.from(document.querySelectorAll("td:first-child")).filter(p=>/^TG-A-[A-Z0-9_]+-\\d{4}/.test(p.innerText)).length,
        broken:pics.filter(p=>!p.complete||!p.naturalWidth||!p.getBoundingClientRect().height).length,
        links:document.links.length,ua:navigator.userAgent};
      const el=document.createElement("pre");el.id="qa";el.textContent=JSON.stringify(r);
      document.body.replaceChildren(el);
    });</script>""")
    with tempfile.TemporaryDirectory(prefix="K8-TGA-Manual-") as folder:
        r=measure(Path(folder),"\n".join(out),"--window-size=1650,1100")
    need(r["broken"]==0 and r["rows"]==len(PIECES) and len(r["titles"])==4 and
         all(title.startswith(k) for title,k in zip(r["titles"],PAPER_IDS)) and "Edg/" in r["ua"],"MANUAL_EDGE",r)
    return r


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="只读，校验现有产物和重建结果完全相同")
    parser.add_argument("--edge",action="store_true",help="本机 Microsoft Edge 原幅渲染、文字与图框实测")
    args=parser.parse_args()
    raw=json.dumps([p.row for p in PIECES],ensure_ascii=False,indent=2,allow_nan=False)+"\n"
    rows=json.loads(raw,object_pairs_hook=unique)
    stats=validate(rows)
    print(f"PASS {C['contract_version']}  SHA256={DIGEST[:12]}  地标 {len(LM)}  单件 {len(rows)}  公式误差 0 mm")
    print(f"PASS {', '.join(PORT_IDS)}  中心与四角 30 对点  最大偏差 {stats['error']:.3f} m  北墙前止步")
    print(f"PASS {len(HALLS)} 栋  逐扇 {stats['doors']}  回廊最窄 {stats['aisle']:.3f} m  御阶 {stats['steps'][0]} 级  "
          f"最大坡 {stats['steps'][1]:.3f}%  内座横穿 {stats['ritual']:.3f} m  登坛 {stats['throne']:.3f} m  三路与阁道膳道  天柱过营脊 {stats['sight'][0]:.4f} m")
    print(f"PASS 步行 {len(stats['access'])} 栋  {sum(n for n,d in stats['access'].values())} 件  "
          f"最近可达站位距物件外廓最大 {max(d for n,d in stats['access'].values()):.3f} m  限 1.250 m")
    v=stats["vehicle"]
    print(f"PASS I01—两桥端  R12  直行每向 {v['poses']} 姿态+连续包络  净口 {v['width']:.3f}  "
          f"北/南侧余 {v['north']:.3f}/{v['south']:.3f}  顶余 {v['head']:.3f}  桥面侧余 {v['bridge']:.3f} m  坡 {v['grade']:.3f}%")
    w=stats["water"]
    print(f"PASS W2  常/汛落差 {w['head']:.3f}/{w['flood']:.3f} m  最小常深 {w['depth']:.3f}  洲岸余 {w['isle']:.3f}  "
          f"中孔 {w['gap']:.3f}  梁下汛空 中心/整板 {w['centre']:.3f}/{w['free']:.4f}  膳道 {w['food']:.4f} m")
    for code,desc in stats["negatives"]:
        # 中文 Windows 管道常为 CP936，保留图纸的数学负号，仅对控制台转成 ASCII。
        print("REJECT",code,desc.replace("−","-"))
    print(f"PASS 反例 {len(stats['negatives'])}/{len(stats['negatives'])}")
    svgs=[fn(stats) for fn in (plate_one,plate_two,plate_three,plate_four)]
    xml=[xml_audit(s,i) for i,s in enumerate(svgs,1)]
    for k,q in zip(PAPER_IDS,xml):
        print(f"PASS XML {k}  {q['w']}×{q['h']} mm  单件={q['objects']}  文字={q['texts']}  外廓差≤{q['delta_mm']:.4f} mm")
    need(sum(q["objects"] for q in xml)==len(rows),"TOTAL")
    doc=manual(stats,xml)
    expected={**{OUT/(k+".svg"):s for k,s in zip(PAPER_IDS,svgs)},INVENTORY:raw,MANUAL:doc}
    if not args.check:
        OUT.mkdir(exist_ok=True)
    for file,src in expected.items():
        current=file.read_text(encoding="utf-8-sig") if file.is_file() else None
        if current!=src:
            need(not args.check,"DRIFT",file)
            file.write_bytes(src.encode("utf-8"))
    saved=json.loads(INVENTORY.read_text(encoding="utf-8-sig"),object_pairs_hook=unique)
    check_objects(saved)
    doc=MANUAL.read_text(encoding="utf-8-sig")
    links=check_doc(doc,svgs,saved)
    print(f"PASS 手册  4 张直嵌  逐件 {len(saved)} 行  相对链接 {links}  断链 0  图表同源")
    if args.edge:
        for i,sid in enumerate(PAPER_IDS,1):
            data=edge_audit((OUT/(sid+".svg")).read_text(encoding="utf-8-sig"),i)
            need(not data["diagnostics"],"EDGE_QA",(sid,data["diagnostics"]))
            print(f"PASS Edge {sid} {data['width']}×{data['height']}  "+
                  "  ".join(f"{key}={data[key]}" for key in ("texts","segments","clips","overlaps","lines","empty","stray"))+
                  "  临时 PNG 已清理",flush=True)
        r=doc_preview(doc)
        print(f"PASS Edge 手册  {r['sizes']}  逐件 {r['rows']} 行  失图 {r['broken']}  {r['ua'].split()[-1]}")
    need(SOURCE.read_text(encoding="utf-8-sig")==RAW,"SOURCE_CHANGED")
    print("PASS TG-A","只读无漂移" if args.check else "已生成并回读")


if __name__=="__main__":
    main()
