#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""TG-D 西北关驿。Python 3 标准库。总控只读，落盘仅限本区图、册、清单。

python 技术参考/天宫施工图_TG-D.py                 重建并自验
python 技术参考/天宫施工图_TG-D.py --check --edge  比对成品，Edge 真字形及整幅复验

世界 m 为计算单位。所有新增尺寸在本区放样轴上定义，地标、接面、母本、线位、
水位和车辆直接解引用 TG-1.0。Plan 使用纸面 mm，不把 CSS 像素当纸尺。
"""
from __future__ import annotations

import argparse
import collections
import copy
import hashlib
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
import unicodedata
import xml.etree.ElementTree as ET
from decimal import Decimal
from math import atan2, ceil, cos, degrees, floor, hypot, pi, radians, sin, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "技术参考/天宫UE5放样坐标.json"
SHEETS = ROOT / "天宫舆图/TG-D"
MANUAL = ROOT / "天宫舆图/TG-D建筑施工说明与物件清册.md"
INVENTORY = ROOT / "技术参考/天宫施工物件清册_TG-D.json"
ZONE, LV = "TG-D", "L_TG_XiBei"
PORTS = "I02 I05 I06 I07 I08 I18 I19 I20 I37 I38 I39 I40 I53 I57 H05 H06 H08 H09 H10 H11".split()
LAND = ("D_SW D_NE D_POST D_HOST D_STONE D_FIELD D_TEST D_NG D_SG D_OFF D_MED "
        "D_BARN D_WASH D_GUEST D_COACH D_WEN D_RECEIVE D_MERIT D_BOOK").split()
EPS = 1e-8
NS = "{http://www.w3.org/2000/svg}"
BOOK = ("西北天门与驿桥", "御马监与套车场", "天厩驿与传舍", "文昌宫与阁道")
BASELINE = "cd11f3836d69"
PAIRS = itertools.combinations


class Fault(AssertionError):
    def __init__(self, code, extra):
        super().__init__(f"{code} | {extra}")
        self.code = code


def need(ok, code, extra=""):
    if not ok:
        raise Fault(code, extra)


def unique(pairs):
    d = {}
    for k, v in pairs:
        need(k not in d, "DUP_KEY", k)
        d[k] = v
    return d


def mm(x, factor=1000):
    n = Decimal(str(x))*factor
    need(n.is_finite() and n == n.to_integral_value(), "MM_GRID", x)
    return int(n)


def f(v, digits=3):
    s = format(v, f".{digits}f").rstrip("0").rstrip(".") if digits else str(round(v))
    return s if s not in ("", "-0") else "0"


def vec(values, sep=", "):
    return sep.join(f(x) for x in values)


def edges(seq):
    return zip(seq, seq[1:])


def mix(a, b, t):
    return tuple(x+(y-x)*t for x, y in zip(a, b))


def dist(a, b):
    return hypot(a[0]-b[0], a[1]-b[1])


def length(seq):
    return sum(dist(a, b) for a, b in edges(seq))


def slope(a, b):
    return 100*(b[2]-a[2])/dist(a, b)


def unit(a, b):
    l = dist(a, b)
    return (b[0]-a[0])/l, (b[1]-a[1])/l


def perp(a, b, r):
    x, y = unit(a, b)
    return -y*r, x*r


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def bbox(x, y, w, h):
    return x-w/2, y-h/2, x+w/2, y+h/2


def rectpts(r):
    x, y, a, b = r
    return [(x, y), (a, y), (a, b), (x, b)]


def bound(points):
    x, y = zip(*(q[:2] for q in points))
    return min(x), min(y), max(x), max(y)


def expand(b, d):
    return b[0]-d, b[1]-d, b[2]+d, b[3]+d


def inside(p, b, e=EPS):
    return b[0]-e <= p[0] <= b[2]+e and b[1]-e <= p[1] <= b[3]+e


def overlaps(a, b):
    return a[0] < b[2] and b[0] < a[2] and a[1] < b[3] and b[1] < a[3]


def boxgap(a, b):
    return hypot(max(0, a[0]-b[2], b[0]-a[2]), max(0, a[1]-b[3], b[1]-a[3]))


def pointgap(p, b):
    return hypot(max(0, b[0]-p[0], p[0]-b[2]), max(0, b[1]-p[1], p[1]-b[3]))


def nearest(p, a, b):
    u, v = b[0]-a[0], b[1]-a[1]
    t = ((p[0]-a[0])*u+(p[1]-a[1])*v)/(u*u+v*v) if u or v else 0
    return mix(a, b, min(1, max(0, t)))


def intersection(a, b, c, d):
    u, v = b[0]-a[0], b[1]-a[1]
    x, y = d[0]-c[0], d[1]-c[1]
    den = u*y-v*x
    if abs(den) < EPS:
        return None
    s, t = c[0]-a[0], c[1]-a[1]
    m, n = (s*y-t*x)/den, (s*v-t*u)/den
    if -EPS <= m <= 1+EPS and -EPS <= n <= 1+EPS:
        return mix(a, b, m), mix(c, d, n)
    return None


def seggap(a, b, c, d):
    if intersection(a, b, c, d):
        return 0.
    return min(dist(p, nearest(p, q, r)) for p, q, r in
               ((a, c, d), (b, c, d), (c, a, b), (d, a, b)))


def linehits(a, b, r):
    lo, hi = 0., 1.
    for i in (0, 1):
        v = b[i]-a[i]
        if abs(v) < EPS:
            if not r[i] <= a[i] <= r[i+2]:
                return False
        else:
            s, t = (r[i]-a[i])/v, (r[i+2]-a[i])/v
            lo, hi = max(lo, min(s, t)), min(hi, max(s, t))
            if lo > hi:
                return False
    return True


def linebox(a, b, r):
    if linehits(a, b, r):
        return 0.
    return min(pointgap(a, r), pointgap(b, r),
               *(dist(p, nearest(p, a, b)) for p in rectpts(r)))


def arc(x, y, radius, a, b, n=32):
    return [(x+radius*cos(a+(b-a)*i/n), y+radius*sin(a+(b-a)*i/n)) for i in range(n+1)]


def sub(seq, a, b):
    return seq[seq.index(a):seq.index(b)+1]


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique)


class Control:
    """以哪一条路径接缝，和接面自身的方向基准是两件事。I05 采用廊门来向。"""

    def __init__(self, d):
        self.d = d
        self.level = d["sublevels"][LV]
        self.tiles = self.level["rects_xy_m"]
        self.land = {k: v for k, v in d["landmarks"].items() if v["zone"] == ZONE}
        self.ports = {k: v for k, v in d["cross_zone_interfaces"].items()
                      if any(t["sublevel"] == LV for t in v["ends"])}
        self.water = d["water_systems"]
        self.node = {k: v for net in self.water.values() for k, v in net["nodes"].items()}
        self.pos = dict(d["control_points"])
        self.pos.update({k: [mm(t, 10)/1000 for t in v["world_cm"]]
                         for k, v in d["landmarks"].items()})
        self.pos.update({k: v["world_m"] for k, v in d["cross_zone_interfaces"].items()})
        self.pos.update({k: v["world_m"] for k, v in self.node.items() if "world_m" in v})
        self.roads = d["routes"]
        self.car = d["vehicle"]
        self.hold = d["chariot_controls"]["COACH"]
        self.seams, self.grades = {}, {}
        self.alignments = {
            "GOLD": self.refs("GOLD"), "POST": sub(self.refs("POST"), "I39", "I02"),
            "CREEK": self.refs("CREEK"), "WEST": sub(self.refs("WEST"), "I39", "I08"),
            "SHOULDER": sub(self.refs("SHOULDER"), "I40", "I19"),
            "STABLE": self.refs("STABLE"), "COACH": sub(self.refs("COACH"), "D_SG", "I07"),
            "GALLERY": sub(self.refs("GALLERY"), "I05", "I06")}
        self.runs = {}
        for key, group, start, end in (
                ("IN", "W2", "H05", "H06"), ("BROOK", "W3", "H08", "H09"),
                ("CLEAN", "W3", "H11", "TROUGH"), ("MED", "W3", "BARN_W", "VET"),
                ("WASH", "W3", "BARN_W", "WASH_TAP"), ("DIRTY", "W4", "DRAIN", "TREAT"),
                ("GREEN", "W5", "GREEN_SRC", "H10")):
            self.runs[key] = sub(self.water[group]["reaches"][key]["path"], start, end)

    def ref(self, p):
        return tuple(self.pos[p]) if isinstance(p, str) else tuple(p)

    def refs(self, k):
        return self.roads[k]["points"]

    def points(self, seq):
        return [self.ref(v) for v in seq]

    def route(self, k):
        return self.points(self.alignments[k])

    def wet(self, k):
        return self.points(self.runs[k])

    def z(self, k):
        return self.ref(k)[2]

    def n(self, k, field="width_m"):
        return self.node[k][field]

    def box(self, k):
        return bbox(*self.ref(k)[:2], *self.land[k]["size_m"][:2])

    def shift(self, origin, p, sign=1):
        a = self.ref(origin)
        return tuple(round(x+sign*y, 6) for x, y in zip(p, a))

    def local(self, origin, k):
        return self.shift(origin, self.ref(k), -1)

    def localbox(self, origin, k):
        return bbox(*self.local(origin, k)[:2], *self.land[k]["size_m"][:2])

    def owns(self, p):
        return any(inside(p, box) for box in self.tiles)

    def checkline(self, a, b):
        cuts = {0, 1}
        for box in self.tiles:
            for j, edge in enumerate(box):
                i = j % 2
                if a[i] != b[i]:
                    t = (edge-a[i])/(b[i]-a[i])
                    if 0 < t < 1:
                        cuts.add(t)
        return all(self.owns(mix(a, b, (i+j)/2)) for i, j in edges(sorted(cuts)))

    def check(self):
        d = self.d
        need(d["contract_version"] == "TG-1.0" and self.level["zone"] == ZONE and
             d["coordinate_system"]["uu_per_m"] == 100, "CONTRACT", ZONE)
        need(set(LAND) == self.land.keys() and set(PORTS) == self.ports.keys(), "SCOPE", ZONE)
        need(len(self.tiles) == 4 and all(not overlaps(a, b) for a, b in PAIRS(self.tiles, 2)),
             "TILES", self.tiles)
        self.area = sum((x2-x1)*(y2-y1) for x1, y1, x2, y2 in self.tiles)
        for k, t in self.land.items():
            need(t["sublevel"] == LV and all(self.owns(q) for q in rectpts(self.box(k))), "PLOT", k)
            if "clear_m" in t:
                lo, hi = d["architecture"][t["arch_style"]]["clear_m"]
                need(lo <= t["clear_m"] <= hi, "CLEAR", k)
        adjacent = collections.defaultdict(list)
        groups = {**{key: r["points"] for key, r in self.roads.items()},
                  **{w+"/"+k: r["path"] for w, net in self.water.items() for k, r in net["reaches"].items()}}
        for key, chain in groups.items():
            for i, j in edges(chain):
                for ref in (i, j):
                    if isinstance(ref, str) and ref in self.ports:
                        adjacent[ref].append((key, slope(self.ref(i), self.ref(j))))
        for name, seq in {**self.alignments, **self.runs}.items():
            for a, b in edges(self.points(seq)):
                need(self.checkline(a, b) and dist(a, b) > 0, "TILE_EXIT", (name, a, b))
                if name in self.roads:
                    need(abs(slope(a, b)) <= self.roads[name]["grade_max_pct"]+EPS, "GRADE", name)
        for k in PORTS:
            p = self.ports[k]
            a, b = self.points(p["direction_refs"])
            x, y, z = map(mm, self.ref(k))
            dx, dy = map(round, perp(a, b, p["width_m"]*500))
            low = mm(self.n(k, "bed_m")) if k in self.node else z
            high = low+mm(p["clear_m"])
            corners = [(x-dx, y-dy, low), (x+dx, y+dy, low),
                       (x+dx, y+dy, high), (x-dx, y-dy, high)]
            face = [(x, y, z), *corners]
            for end in p["ends"]:
                origin = tuple(map(mm, d["sublevels"][end["sublevel"]]["origin_m"]))
                actual = [tuple(t+o for t, o in zip(pt, origin)) for pt in
                          [end["local_mm"], *end["section_local_mm"]]]
                need(actual == face, "FACE_MM", (k, actual, face))
            need(len(p["ends"]) == 2 and self.owns(self.ref(k)) and adjacent[k], "FACE", k)
            grade = max(abs(v) for _, v in adjacent[k])
            need(grade <= p["grade_max_pct"]+EPS, "FACE_GRADE", k)
            self.grades[k] = grade
            self.seams[k] = face
        actual = {v for seq in [*self.alignments.values(), *self.runs.values()] for v in seq
                  if isinstance(v, str) and v in self.ports}
        need(actual == set(PORTS), "MISSING_FACE", actual)
        return self


def load_control():
    raw = SOURCE.read_text("utf-8-sig")
    c = Control(decode(raw)).check()
    c.digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return c


# ---------- 连续扫掠。距离取外廓到障碍边，不用车轴轨迹代替车身。 ----------

def hull(pose, body):
    x, y, theta = pose
    back, front, half = body
    cs, sn = cos(theta), sin(theta)
    return [(x+a*cs-b*sn, y+a*sn+b*cs)
            for a, b in [(-back, -half), (front, -half), (front, half), (-back, half)]]


def obb_gap(pose, body, rect):
    """分离轴判相交。分离时矩形的最近点必有一端为角点。"""
    x, y, theta = pose
    rear, nose, h = body
    c, s = cos(theta), sin(theta)
    u, v = abs(c), abs(s)
    mid = (nose-rear)/2
    l = (rear+nose)/2
    x, y = x+mid*c, y+mid*s
    a, b, m, n = rect
    dx, dy = (a+m)/2-x, (b+n)/2-y
    w, d = (m-a)/2, (n-b)/2
    if (abs(dx) <= l*u+h*v+w and abs(dy) <= l*v+h*u+d and
            abs(dx*c+dy*s) <= l+w*u+d*v and abs(dy*c-dx*s) <= h+w*v+d*u):
        return 0.
    p = min(pointgap(t, rect) for t in hull(pose, body))
    q = min(hypot(max(0, abs((i-x)*c+(j-y)*s)-l), max(0, abs((j-y)*c-(i-x)*s)-h))
            for i, j in rectpts(rect))
    return min(p, q)


class Motion:
    """轴线按直线、切圆逐段积分。正半径顺时针，负半径逆时针。"""
    def __init__(self, start, body, step=.04):
        self.start = start
        self.body, self.step = body, step
        self.radius = hypot(max(body[:2]), body[2])
        self.end = start
        self.parts = []
        self.distance = 0.

    def move(self, length_m, r=0.):
        need(length_m > 0, "LENGTH", (self.end, length_m))
        x, y, a = self.end
        n = ceil(length_m/self.step)
        dl = length_m/n
        poses = []
        for i in range(n+1):
            t = i*dl
            if r:
                b = a+t/r
                p = (x+r*(sin(b)-sin(a)), y+r*(cos(a)-cos(b)), b)
            else:
                p = x+t*cos(a), y+t*sin(a), a
            poses.append(p)
        # 到最近样点最多半步，角点速度 ≤ 1 + 外接半径 / 转弯半径。
        loss = dl*.5*(1+(self.radius/abs(r) if r else 0.))
        self.parts.append((poses, r, loss))
        self.end = poses[-1]
        self.distance += length_m
        return self

    def turn(self, r, radians_=pi/2):
        return self.move(abs(r)*radians_, r)

    def offset(self, delta, radius):
        a = math.acos(1-abs(delta)/(2*radius))
        r = math.copysign(radius, delta)
        return self.turn(r, a).turn(-r, a)

    def at_x(self, x):
        need(abs(sin(self.end[2])) < EPS, "TURN_X", self.end)
        return self.move((x-self.end[0])/cos(self.end[2]))

    def at_y(self, y):
        need(abs(cos(self.end[2])) < EPS, "TURN_Y", self.end)
        return self.move((y-self.end[1])/sin(self.end[2]))

    def points(self, step=1):
        seq = []
        for poses, _, _ in self.parts:
            seq.extend(poses[:-1:step])
        return seq+[self.end]

    def clearance(self, obstacles):
        best = (math.inf, "", (), 0.)
        for poses, r, loss in self.parts:
            ex = self.radius+loss
            for p in poses:
                x, y = p[:2]
                for name, rect in obstacles.items():
                    d = best[0]+ex
                    if x < rect[0]-d or y < rect[1]-d or x > rect[2]+d or y > rect[3]+d:
                        continue
                    g = obb_gap(p, self.body, rect)-loss
                    if g < best[0]:
                        best = g, name, p, loss
        return best

    def reverse_walk(self):
        """只用于转身后沿原路折返的牵行。重置朝向，实际前悬随之转换。"""
        back = Motion((*self.end[:2], self.end[2]+pi), self.body, self.step)
        for pts, radius, loss in reversed(self.parts):
            rev = [(x, y, a+pi) for x, y, a in reversed(pts)]
            back.parts.append((rev, -radius, loss))
            back.end = rev[-1]
        back.distance = self.distance
        return back

    def extrema(self):
        boxes = [expand(bound([q for p in poses for q in hull(p, self.body)]), loss)
                 for poses, _, loss in self.parts]
        return bound([p for b in boxes for p in rectpts(b)])


class Yard:
    """局部原点为监北门。外侧角在西口单独放宽，进、出用同一喉口。"""
    def __init__(self, c, squeeze=0.):
        self.c = c
        car = c.car
        self.body = car["rear_m"], car["front_m"], car["width_m"]/2
        self.r = car["turn_radius_m"]
        self.step = min(car["step_m"], .04)
        self.box = c.localbox("D_NG", "D_COACH")
        l, t, r, b = self.box
        self.mid = (t+b)/2
        self.west = 8.
        self.sg = c.local("D_NG", "D_SG")[1]
        self.line = c.local("D_NG", "I53")[1]
        self.stop = c.local("D_NG", "I07")[1]
        self.roadw = c.roads["COACH"]["width_m"]
        self.high = c.hold["gates"][0][2]
        self.park = {"N": (52, self.mid-18+squeeze, pi), "S": (52, self.mid+12, 0.)}
        self.pads = {}
        for k, (x, y, a) in self.park.items():
            _, span, w = c.hold["staging_m"][0]
            self.pads[k] = bbox(x+cos(a)*(self.body[1]-self.body[0])/2, y, span, w)
        self.sheds = {"鞍辔库": (22, t+.5, 41, t+7), "东车棚": (44, t+.5, 88, t+7)}
        self.routes = {}
        for k in ("N", "S"):
            arrival = Motion((0, self.stop, -pi/2), self.body, self.step)
            arrival.at_y(self.line).at_y(self.sg).at_y(self.mid+self.r).turn(self.r).at_x(22)
            arrival.offset(6+squeeze if k == "N" else 12, self.r)
            if k == "N":
                arrival.at_x(69).turn(-self.r, pi)
            arrival.at_x(self.park[k][0])
            self.routes[k+"入"] = arrival
            depart = Motion(self.park[k], self.body, self.step)
            if k == "S":
                depart.at_x(69).turn(-self.r, pi)
            depart.at_x(46).offset(-18+squeeze if k == "N" else -12, self.r)
            depart.at_x(self.r).turn(-self.r).at_y(self.sg).at_y(self.line).at_y(self.stop)
            self.routes[k+"出"] = depart
        self.grade = [(0., 0., c.z("D_NG")), (0., 25., c.z("D_OFF")),
                      (0., 50., c.z("D_BARN")), (0., 90., c.z("D_MED")),
                      (0., 110., c.z("D_COACH")), (0., 130., c.z("D_COACH")),
                      (0., 150., c.z("D_SG")), (0., self.sg, c.z("D_SG")),
                      (0., self.line, c.z("I53")), (0., self.stop, c.z("I07"))]

    def obstacles(self, trim=0, width=None):
        l, t, r, b = self.box
        r -= trim
        y = self.mid
        w = (self.west if width is None else width)/2
        h = self.roadw/2
        return {"棚北界": (l, t-.5, r, t), "南护栏": (l, b, r, b+.4),
                "东护栏": (r, t, r+.4, b), "西口北扇": (l-.4, t, l, y-w),
                "西口南扇": (l-.4, y+w, l, b), "弯外北缘": (-4.4, y-5.4, l, y-5),
                "弯外西缘": (-4.5, y-5, -4, 132), "转角内缘": (h, 130, l, 131),
                "车道西缘": (-h-1, 132, -h, self.stop), "车道东缘": (h, 130, h+1, self.stop),
                "南门西垛": (-8, self.sg-3.5, -h, self.sg+3.5),
                "南门东垛": (h, self.sg-3.5, 8, self.sg+3.5), **self.sheds}

    def traffic(self, vehicles=1, line_free=True, use="COACH", token=True, crossing=False,
                arriving=False, north_busy=False, south_busy=False):
        need(use == "COACH", "NO_TEST_ROAD", use)
        need(vehicles in (0, 1) and line_free and (vehicles == 0 or token), "TOKEN", vehicles)
        need(not (vehicles and crossing), "UNHITCH", "客马须等整车入场")
        need(not arriving or not (north_busy and south_busy), "HOLD_FULL")
        need(not arriving or not south_busy, "SOUTH_HOLD", "牌在坡下需预留南位")

    def check(self, trim=0, width=None, high=None, offset=0):
        car, c = self.c.car, self.c
        m = car["margin_m"]
        obs = self.obstacles(trim, width)
        need(0 < self.step <= .05 and self.r >= 12 and self.body == (3.5, 5.5, 1.6),
             "VEHICLE", self.body)
        need(c.hold["gates"][0][:2] == ["D_SG", self.roadw] and self.roadw == c.ports["I53"]["width_m"]
             == c.ports["I07"]["width_m"], "GATE_WIDTH")
        self.worst_grade = max(abs(slope(a, b)) for a, b in edges(self.grade))
        need(self.worst_grade <= min(c.roads["COACH"]["grade_max_pct"], car["max_grade_pct"])+EPS
             and max(self.body[:2])*self.worst_grade/100 <= car["pitch_allowance_m"], "PITCH")
        self.top = min(self.high if high is None else high, c.roads["COACH"]["clear_m"])-car["height_m"]-car["pitch_allowance_m"]
        need(self.top >= car["headroom_m"], "COACH_TOP", self.top)
        bodies = {k: bound(hull(v, self.body)) for k, v in self.park.items()}
        for k in ("N", "S"):
            need(all(inside(q, self.pads[k]) for q in rectpts(expand(bodies[k], m))), "PAD", k)
            need(min(boxgap(rect, bodies[k]) for rect in obs.values()) >= m, "CAR_WALL", k)
            need(all(inside(q, self.box) for q in rectpts(self.pads[k])), "HOLD", k)
        self.park_gap = boxgap(bodies["N"], bodies["S"])
        need(self.park_gap >= m and self.pads["N"][3] < self.mid < self.pads["S"][1], "HOLD")
        self.clear, self.other, self.inner = {}, {}, {}
        for name, route in self.routes.items():
            k = name[0]
            if name[1] == "入":
                need(dist(route.end, self.park[k]) < EPS and cos(route.end[2]-self.park[k][2]) > 1-EPS,
                     "ARRIVE", name)
            else:
                need(dist(route.end, (0, self.stop)) < EPS and sin(route.end[2]) > 1-EPS and
                     any(dist(p, (0, self.line+offset)) < EPS for p in route.points()), "I53", name)
            # 两个方向均把南门中线、放车线和低端交牌面设成确切的分段端点。
            sign = -1 if name[1] == "入" else 1
            joints = [route.start]+[seq[-1] for seq, _, _ in route.parts]
            for station in (self.sg, self.line+offset, self.stop):
                need(sum(dist(p, (0, station)) < EPS and abs(sin(p[2])-sign) < EPS
                         for p in joints) == 1, "I53", (name, station))
            for poses, rad, _ in route.parts:
                if rad:
                    need(abs(rad) >= self.r, "TURN", name)
            self.clear[name] = route.clearance(obs)
            self.inner[name] = route.clearance({n: r for n, r in obs.items() if n[:2] not in ("车道", "南门")})
            parked = "N" if k == "S" else "S"
            self.other[name] = route.clearance({parked: bodies[parked]})
            need(self.clear[name][0] >= m, "CAR_WALL", (name, self.clear[name]))
            need(self.other[name][0] >= m, "CAR_CAR", (name, self.other[name]))
        for k in ("N", "S"):
            # 低端交牌 → 进上端 → 全车离线 → 卸驾 → 持牌出发。接马时不放车。
            self.traffic()
            self.traffic(vehicles=0, crossing=True)
            self.traffic(arriving=True, north_busy=True)
            self.traffic()
        return self


# ---------- 水边、桥孔与阁道。汛位和常水分算，水头不挪作厩内地坪。 ----------

class Water:
    def __init__(self, c):
        self.c = c
        self.dirty = c.runs["DIRTY"]
        self.seal = c.water["W4"]["containment"]
        self.limits = c.d["isolation"]
        self.banks = {}
        self.ponds = {}
        self.drop = {}
        # 分槽渠在低处。提筒把水送入高箱后分至端墙，不假定 +20.90 能自行上 +24 台。
        self.sump = c.local("D_NG", "TROUGH")[:2]
        self.lift = (-17., self.sump[1])
        self.header = (-49, 51.2)
        self.head = 26.4
        self.med_head = 23.6
        self.branches = {
            "提筒井": [self.sump, self.lift],
            "高箱回管": [self.lift, (-17, 51.2), self.header],
            "御西": [(-49, 48), (-49, 34), (-80.4, 34)],
            "御东": [(-49, 34), (-19.6, 34)],
            "乘西": [self.header, (-49, 48), (-80.4, 48)],
            "乘东": [(-49, 48), (-19.6, 48)],
            "备西": [self.header, (-49, 60), (-80.4, 60)],
            "备东": [(-49, 60), (-19.6, 60)],
            "静厩专用": [(-49, 34), (-49, 13), (-49.6, 13)],
            "客厩": [(-19.6, 60), (-19.6, 80), (-19.6, 100), (-19.6, 121), (-35.6, 121)],
            "医馆专用": [c.local("D_NG", "VET")[:2], (-88, 88.9), (-82.5, 88.9)]}
        self.taps = {k: v[-1] for k, v in self.branches.items() if k not in ("提筒井", "高箱回管")}
        self.pipes = []
        for tag, route in self.branches.items():
            for j, (start, end) in enumerate(edges(route)):
                z1, z2 = (20.45, 20.45) if tag == "提筒井" else (21.35, 21.35) if tag == "医馆专用" else (23.35, 23.35)
                if tag == "客厩":
                    # 在 v60 / 80 / 100 / 121 由三排厩台逐级埋至客厩台。
                    z1, z2 = (23.35, 21.35, 20.35, 20.35, 20.35)[j:j+2]
                self.pipes.append((tag, j, (*start, z1), (*end, z2)))
        self.mouth = 1.15
        self.lip_height = .92

    def shapes(self, group):
        net, c = self.c.water[group], self.c
        a = []
        for k, n in net["nodes"].items():
            if n.get("kind") == "pond":
                a.append((c.ref(k), c.ref(k), n["width_m"]/2, k))
        if "pool_xy_m" in net:
            p = net["pool_xy_m"]
            a.extend((x, y, 0., "岸") for x, y in edges(p+p[:1]))
        for reach in net["reaches"].values():
            for i, j in edges(reach["path"]):
                if "YAO" in (i, j):
                    continue
                widths = [c.n(u) for u in (i, j) if c.node[u].get("kind") not in ("lake", "pond")]
                if i == "SPLIT" and group != "W1":
                    widths = [c.n(j)]
                if j in ("JOIN", "PLUNGE") and group != "W1":
                    widths = [c.n(i)]
                a.append((c.ref(i), c.ref(j), max(widths or [2])/2, i+"→"+j))
        if group == "W3":
            for tag, pts in self.branches.items():
                for i, j in edges(pts):
                    a.append((c.shift("D_NG", i), c.shift("D_NG", j), .08, tag))
        return a

    def check(self, outlets=(), lip=None, rim=None, lift=True):
        c, z, n = self.c, self.c.z, self.c.n
        need(not outlets and not self.seal["outlets"] and self.dirty == ["DRAIN", "SAND", "TREAT"]
             and list(c.water["W4"]["reaches"]) == ["DIRTY"], "DIRTY_LINK", outlets)
        for name, chain in c.runs.items():
            for i, j in edges(chain):
                normal, flood = z(i)-z(j), n(i, "flood_m")-n(j, "flood_m")
                need(normal > 0 and flood > 0 and all(n(k, "bed_m") < z(k) < n(k, "flood_m")
                                                     for k in [i, j]), "FALL", (i, j))
                self.drop[i, j] = normal, flood
        for g in ("W2", "W3", "W5", "W6"):
            key = "/".join(sorted(("W4", g)))
            val = min((seggap(a, b, x, y)-u-v, p, q) for a, b, u, p in self.shapes("W4")
                      for x, y, v, q in self.shapes(g))
            need(val[0] >= self.limits["minimum_bank_gap_m"][key], "MIX_BANK", val)
            self.banks[g] = val
        for i, j, limit in self.limits["pond_pairs_m"]:
            if i == "TREAT":
                gap = dist(c.ref(i), c.ref(j))-(n(i)+n(j))/2
                need(gap >= limit, "POND", (i, j, gap))
                self.ponds[j] = gap
        self.lip = n(self.seal["intake"], "bed_m") if lip is None else lip
        self.rim = self.seal["rim_m"] if rim is None else rim
        self.air = self.lip-n("DRAIN", "flood_m")
        self.free = self.rim-n("TREAT", "flood_m")
        need(self.air >= self.seal["air_gap_min_m"], "SIPHON", self.air)
        need(self.free >= self.limits["seal_min_m"], "RIM", self.free)
        self.rise = self.head-z("TROUGH")
        self.vet_rise = self.med_head-z("VET")
        need(lift and self.rise > 0 and self.vet_rise > 0 and
             self.head > max(z("D_BARN"), z("D_GUEST"))+.95 and
             self.med_head > z("D_MED")+.95, "LIFT", self.rise)
        # 核查供水拓扑与压水后各末端的静态水位差。井间为浸没联管，非上坡敞渠。
        supply = {self.sump, c.local("D_NG", "VET")[:2]}
        for _ in self.pipes:
            supply.update(b[:2] for _, _, a, b in self.pipes if a[:2] in supply)
        self.end_head = {k: (self.med_head if k == "医馆专用" else self.head)-
                         z("D_MED" if k == "医馆专用" else "D_GUEST" if k == "客厩" else "D_BARN")-self.mouth
                         for k in self.taps}
        need(len(self.taps) == 9 and all(q in supply for q in self.taps.values()) and
             min(self.end_head.values()) > .25 and self.mouth-self.lip_height > .2 and
             n("TROUGH", "bed_m")+.08 < self.pipes[0][2][2] < z("TROUGH")-.08, "TAP_HEAD")
        # 地下洁管与污排不得有共同端点或横穿，额外校核提水后的每根支管。
        for key, pts in self.branches.items():
            for a, b in edges(pts):
                for i, j, radius, _ in self.shapes("W4"):
                    need(seggap(c.shift("D_NG", a), c.shift("D_NG", b), i, j) > radius+.08+6,
                         "PIPE_CROSS", key)
        return self


def crossing(c, name, under):
    found = []
    lower = c.route(under) if under in c.alignments else c.wet(under)
    for a, b in edges(c.route(name)):
        for x, y in edges(lower):
            hit = intersection(a, b, x, y)
            if hit:
                found.append(hit)
    need(found and all(dist(p, found[0][0]) < EPS for p, q in found), "CROSS", (name, under))
    return found[0]


class Spans:
    def __init__(self, c):
        self.c = c
        self.cross = {}
        self.deck = c.route("GALLERY")
        self.piers = []
        for x in (-492, -481, -459, -442, -425, -408, -391, -374, -357, -342, -313, -298, -285):
            a, b = next((a, b) for a, b in edges(self.deck) if b[0] <= x <= a[0])
            y = a[1]+(b[1]-a[1])*(x-a[0])/(b[0]-a[0])
            # 图、清册、碰撞同取毫米落点。基础 3.2 m 方，墩身 2.4 m 方。
            self.piers.append((x, round(y, 3)))
        l, t, r, b = c.box("D_STONE")
        self.masonry = {"西台": (l, t, l+4, b), "分水墩": (l+19, t, l+22, b),
                        "东台": (r-7, t, r, b)}
        self.wet_span = (self.masonry["西台"][2], self.masonry["分水墩"][0])
        self.dry_span = (self.masonry["分水墩"][2], self.masonry["东台"][0])
        self.pier_foot = 3.2
        self.gallery_links = list(edges(c.alignments["GALLERY"]))
        self.bridge_t = c.d["hydraulic_crossings"]["POST/POST_BR"][0]
        self.gal_t = c.d["hydraulic_crossings"]["GALLERY/GAL_IN"][0]
        self.cul_t = c.d["hydraulic_crossings"]["POST/POST_CUL"][0]
        # 渠线在 POST_CUL 正下方转向蓄水池。北进 6 m、斜出 10 m，均须越过驿道边线。
        q, n, w = (c.ref(k) for k in ("POST_CUL", "POST_DITCH", "STORE"))
        self.cul_axis = [mix(q, n, 6/dist(q, n)), q, mix(q, w, 10/dist(q, w))]
        self.cul_bore = 2.6
        self.cul_ends = list(zip(*ruled(self.cul_axis, 2.)))
        self.cul_parts = list(culvert_parts(self.cul_axis, self.cul_bore))

    def check(self, stair=None, pier=None, deeper=0., straight=False):
        c = self.c
        links = self.gallery_links+([("GAL_W", stair)] if stair else [])
        # 只有单链，内顶点度数 2，非端头不得引出地面支路。
        need(links == list(edges(c.alignments["GALLERY"])) and
             all(c.z(a) == c.z(b) and c.z(a) == c.z("I05") for a, b in links) and
             (links[0][0], links[-1][1]) == ("I05", "I06"), "GALLERY_LINK", links)
        for u, v, k in (("POST", "CREEK", "I37"), ("GALLERY", "POST", "GAL_R")):
            top, bottom = crossing(c, u, v)
            rule = next(it for it in c.d["grade_separations"] if it["route"] == u and it["over"] == v)
            clear = top[2]-bottom[2]-rule["thickness_m"]-deeper
            need(dist(top, rule["xy_m"]) < EPS and dist(bottom, c.ref(k)) < EPS and
                 abs(bottom[2]-c.z(k)) < EPS and clear >= rule["min_clear_m"], "LOW_BEAM", (k, clear))
            self.cross[k] = clear
        for u, v, k in (("POST", "BROOK", "POST_BR"), ("POST", "CLEAN", "POST_CUL"),
                        ("GALLERY", "IN", "GAL_IN")):
            top, wet = crossing(c, u, v)
            thick, keep, _ = c.d["hydraulic_crossings"][u+"/"+k]
            gap = top[2]-thick-c.n(k, "flood_m")
            need(dist(wet, c.ref(k)) < EPS and abs(wet[2]-c.z(k)) < EPS and gap >= keep, "WET_SPAN", k)
            self.cross[k] = gap
        self.mouth_margin = min(seggap(i, j, u, v)-c.roads["POST"]["width_m"]/2
                                for i, j in self.cul_ends[::2] for u, v in edges(c.route("POST")))
        self.bore_margin = min(seggap(u, v, a, b)-c.n("POST_CUL")/2
                               for edge in ruled(self.cul_axis if not straight else
                                    [self.cul_axis[0], c.ref("POST_CUL"), (-640, -800, 22)], self.cul_bore/2)
                               for u, v in edges(edge) for a, b in edges(self.cul_axis))
        self.bore_placed = min(seggap(u, v, a, b)-c.n("POST_CUL")/2
                               for _, sym, _, _, _, poly in self.cul_parts if sym == "wall"
                               for u, v in edges([(x/1000, y/1000) for x, y in poly+poly[:1]])
                               for a, b in edges(self.cul_axis))
        need(min(self.bore_margin, self.bore_placed) > .299 and self.mouth_margin > .4,
             "CULVERT", (self.mouth_margin, self.bore_margin))
        self.feet = {}
        for p in self.piers+([pier] if pier else []):
            foot = bbox(*p, self.pier_foot, self.pier_foot)
            bank = min(linebox(a, b, foot)-c.n("GAL_IN")/2 for a, b in edges(c.wet("IN")))
            road = min(linebox(a, b, foot)-c.roads["POST"]["width_m"]/2 for a, b in edges(c.route("POST")))
            need(min(bank, road) >= 2 and all(c.owns(q) for q in rectpts(foot)) and
                 min(boxgap(foot, c.box(k)) for k in LAND) > 0, "PIER", p)
            self.feet[p] = bank, road
        self.minbank, self.minroad = (min(v[i] for v in self.feet.values()) for i in (0, 1))
        self.stone = {}
        for name, b in self.masonry.items():
            wet = min(linebox(a, z, b)-max(c.n(i), c.n(j))/2 for (a, z), (i, j) in
                      zip(edges(c.wet("BROOK")[:3]), edges(c.runs["BROOK"][:3])))
            dry = min(linebox(a, z, b)-c.roads["CREEK"]["width_m"]/2 for a, z in edges(c.route("CREEK")))
            need(min(dry, wet) >= .5, "STONE", (name, wet, dry))
            self.stone[name] = wet, dry
        # 非仅中心线。沿桥底投影两边验上坡侧的实余，W2 取上游水带的保守包络。
        self.soffit = c.z("D_STONE")-self.bridge_t
        self.gal_bottom = c.z("I05")-self.gal_t
        way = c.alignments["POST"]
        upstream = c.ref(way[way.index("GAL_R")-1])
        self.road_edge = self.cross["GAL_R"]-abs(slope(upstream, c.ref("GAL_R")))*2.6/100
        self.water_edge = self.cross["GAL_IN"]-(c.n("H05", "flood_m")-c.n("GAL_IN", "flood_m"))
        self.creek_edge = self.soffit-max(q[2] for q in c.route("CREEK")[-3:])
        y0 = c.box("D_STONE")[1]
        alpha = (y0-c.ref("H08")[1])/(c.ref("POST_BR")[1]-c.ref("H08")[1])
        self.wet_edge = self.soffit-mix([c.n("H08", "flood_m")], [c.n("POST_BR", "flood_m")], alpha)[0]
        self.cul_edge = c.z("POST_E")-self.cul_t-c.n("POST_CUL", "flood_m")-6*(
            c.n("POST_DITCH", "flood_m")-c.n("POST_CUL", "flood_m"))/dist(c.ref("POST_DITCH"), c.ref("POST_CUL"))
        need(self.road_edge >= c.roads["POST"]["clear_m"] and self.water_edge >= 1 and
             self.creek_edge >= c.ports["I37"]["clear_m"] and self.wet_edge >= 1 and
             self.cul_edge >= .6, "SPAN_EDGE")
        return self


# ---------- 畜栏、相向牵行和桥上桥下 ----------

HORSES = ("白义", "绿耳", "骅骝", "赤骥", "山子", "逾轮", "渠黄", "盗骊")
ALIASES = ("挟翼", "翻羽", "逾辉", "超影", "绝地", "超光", "腾雾", "奔霄")


class Herd:
    def __init__(self, c):
        self.c = c
        # (栏名，围栏外线，分格宽，开向，马名或用途)。前栅收槽，开口实量至两端柱内皮。
        self.rows = [
            ("静厩", (-64, 10, -50, 17), [7, 7], "S", ("隔离一", "隔离二")),
            ("御厩", (-80, 30, -20, 38), [9.6]+[7.2]*7, "N", HORSES),
            ("乘马厩", (-80, 44, -20, 52), [7.5]*8, "N",
             ("浮云", "赤电", "绝尘", "出勤四", "出勤五", "出勤六", "预留七", "预留八")),
            ("备用厩", (-80, 56, -20, 64), [10]*6, "S",
             ("休整一", "休整二", "休整三", "休整四", "归队一", "归队二")),
            ("客马厩", (-72, 115, -36, 125), [9]*4, "S", ("客一", "客二", "客三", "客四"))]
        self.pens = []
        for tag, (x, y, x2, b), widths, side, names in self.rows:
            for i, (w, name) in enumerate(zip(widths, names)):
                clear = 5.6 if name == "白义" else 3.6
                self.pens.append((tag, i, name, (round(x, 3), y, round(x+w, 3), b), side, clear))
                x += w
            need(abs(x-x2) < EPS and len(widths) == len(names), "PENS", tag)
        self.nw = (-122, 23, 6.2, 4.8)
        self.sw = (-122, 73, 5, 4.8)
        self.fold = (1.7, 1.9, 1.9)  # 含两侧各 0.60 m 牵护，净体宽 2.60 m
        self.solo = (1.55, 1.65, .85)
        self.wing = (1.7, 1.9, 4.4)
        self.step = .04
        self.front = self.pen("白义")[0]
        start = (self.front[0], 34, -pi/2)
        self.white = Motion(start, self.fold).at_y(26).turn(-3).at_x(-147).turn(-8)
        self.white.at_y(45).turn(8).at_x(-194)
        self.return_turn = Motion(start, self.fold).at_y(26).turn(-3, pi)
        self.test = Motion((*self.pen("逾轮")[0], -pi/2), self.solo)
        self.test.at_y(26).turn(-3).at_x(-90).turn(-3).at_y(70).turn(3)
        self.test.at_x(-140).turn(-6).at_y(131).turn(6).at_x(-169)
        # 折展沿实际轨迹。坡坪按 X 放坡，掉头圆曲线每 7.5° 取高程，直行段插入门心与两处坡折。
        self.white_grade = []
        self.white_labels = []
        walk = 0.
        for seg, radius, _ in self.white.parts:
            linear = dist(seg[0], seg[-1])
            lng = abs(radius*(seg[-1][2]-seg[0][2])) if radius else linear
            fractions = [j/12 for j in range(12)] if radius else [0.]
            if not radius:
                fractions.extend((u-seg[0][0])/(seg[-1][0]-seg[0][0])
                                 for u in (-104, -122, -176) if seg[-1][0] < u < seg[0][0])
            for t in fractions:
                x = (seg[0][0]+radius*(sin(seg[0][2]+t*lng/radius)-sin(seg[0][2]))
                     if radius else mix(seg[0], seg[-1], t)[0])
                label = { -104: "坡起", -122: "牧门", -176: "坪" }.get(round(x, 4), "")
                if not self.white_grade:
                    label = "端栏"
                level = c.z("D_BARN")+(c.z("D_FIELD")-c.z("D_BARN"))*min(1, max(0, (-104-x)/72))
                self.white_grade.append((walk+t*lng, 0, level))
                self.white_labels.append(label)
            walk += lng
        self.white_grade.append((self.white.distance, 0, c.z("D_FIELD")))
        self.white_labels.append("展翼")
        need(abs(self.white.distance-walk) < .0001, "FOLD_LENGTH")
        self.test_grade = [(-93, 23, c.z("D_BARN")), (-93, 73, c.z("D_MED")),
                           (-122, 73, 20.26), (-140, 73, 19.18), (-146, 79, 18.7),
                           (-146, 90, c.z("D_TEST")), (-146, 137, c.z("D_TEST"))]
        # 西巷专避 VET 提筒，病马由乘马一栏绕东南诊门。门前最后一弯用实际前后悬。
        self.sick = [(-92, 43.3, c.z("D_BARN")), (-92, 73, c.z("D_MED")),
                     (-92, 96.5, c.z("D_MED")), (-60, 96.5, c.z("D_MED")),
                     (-60, 85, c.z("D_MED"))]
        self.to_vet = Motion((*self.pen("浮云")[0], -pi/2), self.solo)
        self.to_vet.at_y(42.5).turn(-2.2).at_x(-89).turn(-3).at_y(93.5).turn(-3)
        self.to_vet.at_x(-63).turn(-3).at_y(85)
        self.guest_runs = {}
        for n in self.rows[-1][4]:
            u, v = self.pen(n)[0]
            r = Motion((28, 114, pi), self.solo)
            r.at_x(-27).turn(-3).at_y(126).turn(3).at_x(u+2.8).turn(2.8).at_y(v)
            self.guest_runs[n] = r

    def pen(self, name):
        r, w = next((r, w) for _, _, n, r, _, w in self.pens if n == name)
        return ((r[0]+r[2])/2, (r[1]+r[3])/2), w

    def fixed(self, penwidth, gatewidth):
        a, b = self.front
        x, y = self.nw[:2]
        return {"端栏西柱": (a-penwidth/2-.32, 29.84, a-penwidth/2, 30.16),
                "端栏东柱": (a+penwidth/2, 29.84, a+penwidth/2+.32, 30.16),
                "御厩西壁": (-80.12, 30, -79.88, 38),
                "端栏背壁": (-80, 37.88, -70.4, 38.12),
                "端槽": (-80.8, 32.5, -80, 35.5), "静厩": self.rows[0][1],
                "静厩独门": (-64.2, 17, -63.8, 18.9),
                "蓄水池栏": (-106.4, 6.6, -95.6, 17.4),
                "牧门北垛": (x-.45, 0, x+.45, y-gatewidth/2),
                "牧门南垛": (x-.45, y+gatewidth/2, x+.45, 70.5),
                "东牧区北界": (-215, 19, -124, 19.4),
                "试马场北栅": (-203, 118.5, -153, 119)}

    def check(self, penwidth=None, gatewidth=None, locked=False, test_road=False):
        c = self.c
        need(not test_road, "NO_TEST_ROAD")
        need([len(r[2]) for r in self.rows] == [2, 8, 8, 6, 4] and
             [p[2] for p in self.pens if p[0] == "御厩"] == list(HORSES)
             and sum(p[2] == "逾轮" for p in self.pens) == 1, "ROSTER")
        for r in self.rows[1:4]:
            need(all(inside(p, c.localbox("D_NG", "D_BARN")) for p in rectpts(r[1])), "PLOT", r)
        _, w = self.pen("白义")
        fixed = self.fixed(w if penwidth is None else penwidth, self.nw[2] if gatewidth is None else gatewidth)
        if locked:
            fixed["牧门关闭"] = bbox(*self.nw[:2], .24, self.nw[2])
        self.hits = {}
        for label, run in (("放牧", self.white), ("栏前回身", self.return_turn)):
            hit = run.clearance(fixed)
            need(hit[0] >= .35, "WING", hit)
            self.hits[label] = hit
        self.gate_margin = self.white.clearance({k: v for k, v in fixed.items() if "牧门" in k})[0]
        self.tap_margin = self.return_turn.clearance({"端槽": fixed["端槽"]})[0]
        self.ring = (self.front[0]-3, 26, 3+self.return_turn.radius)
        # 全程外廓在马栏内先直出，完全通过门柱以后才转向。逆向复行按前后悬互换重算。
        reverse = Motion((*self.white.end[:2], 0), self.fold)
        reverse.at_x(-163).turn(-8).at_y(31).turn(8).at_x(self.front[0]-3).turn(3).at_y(34)
        self.back = reverse
        self.hits["归栏"] = reverse.clearance(fixed)
        need(self.hits["归栏"][0] >= .35 and dist(reverse.end, self.front) < EPS, "WING", self.hits)
        x, y = self.white.end[:2]
        self.open_space = bbox(x, y, 18, 18)
        field = c.localbox("D_NG", "D_FIELD")
        need(all(inside(p, field) for p in rectpts(self.open_space)) and
             self.open_space[1] > 40 and self.open_space[3] < c.localbox("D_NG", "D_TEST")[1],
             "SPREAD")
        self.spread_gap = 9-hypot(max(self.wing[:2]), self.wing[2])
        self.head = min(self.nw[3], 4.8)-3.7-max(self.fold[:2])*max(abs(slope(a, b))
                    for a, b in edges(self.white_grade))/100
        need(self.spread_gap > .5 and self.head >= .5, "WING_HEIGHT")
        self.max_grade = max(abs(slope(a, b)) for path in (self.white_grade, self.test_grade, self.sick)
                             for a, b in edges(path))
        need(self.max_grade <= 10, "HORSE_SLOPE")
        trial = {k: v for k, v in fixed.items() if k in ("御厩西壁", "端槽", "静厩", "蓄水池栏", "牧门南垛")}
        trial.update({"西南门南垛": (-122.45, 75.5, -121.55, 135), "医馆": c.localbox("D_NG", "D_MED"),
                      "洗马场": c.localbox("D_NG", "D_WASH"), "厩列": (-81, 38, -19, 64),
                      "试场北栏": (-202.5, 119, -153.5, 119.3),
                      "试场门北": (-153.8, 119, -153.5, 134), "试场门南": (-153.8, 140, -153.5, 155)})
        (u, _), d = self.pen("逾轮")
        trial.update({"逾轮西柱": (u-d/2-.24, 30, u-d/2, 30.24),
                      "逾轮东柱": (u+d/2, 30, u+d/2+.24, 30.24)})
        self.test_hit = self.test.clearance(trial)
        need(self.test_hit[0] >= .25 and inside(self.test.end, c.localbox("D_NG", "D_TEST")),
             "TRIAL", self.test_hit)
        self.sick_gap = min(linebox(a, b, rect)-hypot(*self.solo[1:])
                            for a, b in edges(self.sick)
                            for rect in (c.localbox("D_NG", "D_COACH"), c.localbox("D_NG", "D_WASH"),
                                         self.rows[4][1], (-81, 30, -19, 64)))
        need(self.sick_gap > .2 and all(dist(r.end, self.pen(n)[0]) < EPS and r.start[0] > 19.5
                                        for n, r in self.guest_runs.items()), "VET_PATH", self.sick_gap)
        return self


class Dispatch:
    """换乘门前的马按弧线步行，桥下牵行按折点处任意朝向的包络圆检验。"""
    def __init__(self, c):
        self.c = c
        self.post = c.route("POST")
        self.body = (1.5, 1.6, .82)
        self.door = 4.8
        self.pen = (-30, -24, 30, -15)
        self.office = (-9, 10, 9, 22)
        self.gates = (-17, 17)
        self.stops = []
        for x in self.gates:
            wx = c.ref("D_POST")[0]+x
            pt = next(mix(a, b, (wx-a[0])/(b[0]-a[0])) for a, b in edges(self.post)
                      if a[0] <= wx <= b[0] and a[0] != b[0])
            self.stops.append(c.shift("D_POST", pt, -1))
        self.run = Motion((*self.stops[0][:2], -pi/2), self.body)
        self.run.at_y(9).turn(6).at_x(11).turn(6).at_y(self.stops[1][1])
        stream = [c.shift("D_POST", q, -1)[:2] for q in c.route("CREEK")]
        u, v = stream[0]
        self.exit = (u+6, v-6*6/7)
        self.lintel = 31.6
        self.herd = [(-26, -12), (-26, 18), (-27.25, 21.5), *stream]
        self.down = [(-26, -12, c.z("D_POST")), (-26, 18, c.z("D_POST")),
                     (-27.25, 21.5, 25.9)]+[(*p, q[2]) for p, q in zip(stream, c.route("CREEK"))]

    def check(self, narrow=0., lintel=None):
        c = self.c
        v = self.door/2-narrow
        a, b = self.gates
        self.obs = {"西门左": (-30, 28.8, a-v, 29), "两门中墙": (a+v, 28.8, b-v, 29),
                    "东门右": (b+v, 28.8, 36, 29), "值房": self.office, "长厩": self.pen,
                    "退马柱": (-7.25, -3.5, -6.75, -3), "备马柱": (6.75, -3.5, 7.25, -3)}
        self.hit = self.run.clearance(self.obs)
        need(self.hit[0] > .3 and all(cos(p[2]) >= -EPS for p in self.run.points()), "RELAY", self.hit)
        self.rad = self.run.radius
        self.margin = c.roads["CREEK"]["width_m"]/2-self.rad
        need(self.margin > .15, "LEAD", self.margin)
        self.sep = min(dist(p, nearest(p, a, b))-2*self.rad-self.run.step/2
                       for p in self.run.points() for a, b in edges(self.herd))
        self.grazing = min(linebox(a, b, r)-self.rad for a, b in edges(self.herd) for r in
                           [(-30.2, -29, -29.8, self.exit[1]-3.6), (-30.2, self.exit[1]+3.6, -29.8, 29),
                            self.pen, self.office, (-36, -29, -35.8, 20)])
        self.maxgrade = max(abs(slope(a, b)) for a, b in edges(self.down))
        u_delta = self.down[3][0]-self.down[2][0]
        self.exit_floor = mix(self.down[2], self.down[3], (self.exit[0]-self.down[2][0])/u_delta)[2]
        # 从门中向上坡一侧，计斜穿体角、横向坡差和 400 墙深，保守取最不利接触地面。
        length_to_jamb = (self.rad+.2)*dist(self.down[2], self.down[3])/abs(u_delta)
        self.exit_top = min(self.down[2][2], self.exit_floor+length_to_jamb*abs(slope(self.down[2], self.down[3]))/100)
        self.gate_clear = (self.lintel if lintel is None else lintel)-self.exit_top
        need(self.gate_clear >= c.roads["CREEK"]["clear_m"], "HERD_HEAD", self.gate_clear)
        # 检查平行段、涵前折角、过桥后出场。只有东孔下的南北段横越驿道投影。
        creek = c.route("CREEK")
        self.parallel = min(seggap(a, b, e, g)-c.roads["CREEK"]["width_m"]/2-
                            c.roads["POST"]["width_m"]/2 for a, b in edges(creek[:-2])
                            for e, g in edges(self.post))
        self.clean_gap = min(seggap(a, b, e, g)-c.roads["CREEK"]["width_m"]/2-
                             c.n("H11")/2 for a, b in edges(creek) for e, g in edges(c.wet("CLEAN")[:5]))
        need(self.maxgrade <= c.roads["CREEK"]["grade_max_pct"] and
             min(self.grazing, self.sep, self.parallel, self.clean_gap) > .1, "PASTURE",
             (self.maxgrade, self.grazing, self.sep, self.parallel, self.clean_gap))
        need(c.ref("D_NG")[0] == c.ref("D_HOST")[0] == c.ref("POST_E")[0] and
             c.z("D_NG") == c.z("D_HOST") == c.z("POST_E"), "AXIS")
        return self


# ---------- 单件落位。物件尺寸、建筑平面和清册同用下列构件。 ----------

def culvert_parts(axis, bore):
    """按实际转角收口。两侧壁与盖石共用两组斜接顶点。"""
    outside, inside_edge = ruled(axis, 2.), ruled(axis, bore/2)
    for i, (a, b) in enumerate(edges(axis)):
        for desc, bounds, sym in [("盖石", outside, "floor"),
                                  ("东涵壁", (outside[0], inside_edge[0]), "wall"),
                                  ("西涵壁", (inside_edge[1], outside[1]), "wall")]:
            vertices = [bounds[0][i], bounds[0][i+1], bounds[1][i+1], bounds[1][i]]
            xy = [tuple(round(v*1000) for v in pt) for pt in vertices]
            t, n = unit(a, b), perp(a, b, 1)
            dims, center = cut_stock(xy, t, n)
            yield ("北段" if i == 0 else "西南段")+desc, sym, center, dims, degrees(atan2(t[1], t[0])), xy


def cut_stock(xy, t, n):
    uv = [(x*t[0]+y*t[1], x*n[0]+y*n[1]) for x, y in xy]
    u, v = midrect(bound(uv))
    cen = tuple(round(u*t[j]+v*n[j]) for j in (0, 1))
    # 先取底心到毫米，再外包裁料，避免斜接小数截掉板角。
    size = [ceil(2*max(abs((x-cen[0])*d[0]+(y-cen[1])*d[1]) for x, y in xy)-1e-6)
            for d in (t, n)]
    return [u/1000 for u in size], [u/1000 for u in cen]


def gallery_parts(c):
    """两榫、三跨。端缝用接口四角，折角用等距斜接。每条共边只圆整一次。
    物件包络按各段轴向裁料，裁边顶点以整数世界 mm 随清册下发。
    """
    path = c.route("GALLERY")
    axis = [path[0], mix(path[0], path[1], 4/dist(*path[:2])),
            *path[1:-1], mix(path[-1], path[-2], 4/dist(*path[-2:])), path[-1]]
    sides = ruled(axis, 1)
    normals = [(a[0]-p[0], a[1]-p[1]) for p, a in zip(axis, sides[0])]
    for i, k in [(0, "I05"), (-1, "I06")]:
        ctr, pos, neg, top1, top2 = c.seams[k]
        normals[i] = tuple((pos[j]-ctr[j])/2000 for j in (0, 1))
        need(all(pos[j]+neg[j] == 2*ctr[j] for j in (0, 1)) and
             top1[2]-ctr[2] == top2[2]-ctr[2] == 4800, "JOINT", k)
    def point(i, d):
        return tuple(round((axis[i][j]+normals[i][j]*d)*1000) for j in (0, 1))
    for i, (a, b) in enumerate(edges(axis)):
        name = ("I05 东榫", "引渠东跨", "宫北长廊", "驿道西跨", "I06 西榫")[i]
        t, n = unit(a, b), perp(a, b, 1)
        yaw = degrees(atan2(t[1], t[0]))
        for desc, start, end, sym in (("通板", -2.6, 2.6, "deck"), ("廊顶", -3.3, 3.3, "roof"),
                                      ("北栏", -2.3, -2, "rail"), ("南栏", 2, 2.3, "rail")):
            xy = [point(i, start), point(i+1, start), point(i+1, end), point(i, end)]
            dims, center = cut_stock(xy, t, n)
            yield name+desc, sym, center, dims, yaw, xy


def cut_edges(o):
    return json.loads(o["note"].split("。裁边 mm ")[1])


def verify_rows(c, rows):
    schema = c.d["object_schema"]
    need(isinstance(rows, list) and len(rows) >= 110 and not schema["additionalProperties"],
         "SCHEMA", len(rows))
    members = {name: (sym, center, size, yaw, xy)
               for name, sym, center, size, yaw, xy in itertools.chain(gallery_parts(c), Spans(c).cul_parts)}
    used = set()
    for item in rows:
        need(set(item) == set(schema["required"]) == set(schema["properties"]), "FIELDS", item)
        for key, rule in schema["properties"].items():
            v = item[key]
            if "enum" in rule:
                need(v in rule["enum"], "ENUM", v)
            if rule.get("type") == "string":
                need(isinstance(v, str) and len(v.strip()) >= rule.get("minLength", 1)
                     and re.fullmatch(rule.get("pattern", r".+"), v), "STRING", (key, v))
            if rule.get("type") == "number":
                need(type(v) in (int, float) and rule["minimum"] <= v < rule["exclusiveMaximum"],
                     "NUMBER", (key, v))
            if rule.get("type") == "array":
                need(type(v) is list and rule["minItems"] <= len(v) <= rule["maxItems"], "DIMS", key)
                s = rule["items"]
                for x in v:
                    if s["type"] == "integer":
                        need(type(x) is int and x >= s["minimum"], "SIZE", v)
                    else:
                        need(type(x) in (int, float) and math.isfinite(x) and
                             not Decimal(str(x)) % Decimal(str(s["multipleOf"])), "VECTOR", v)
        oid = item["id"]
        need(oid not in used and oid.startswith("TG-D-"), "ID", oid)
        used.add(oid)
        b = c.land[item["building"]]
        need(item["zone"] == ZONE and item["sublevel"] == b["sublevel"] and
             item["sheet"] in {f"TG-D-{i:03}" for i in (1, 2, 3, 4)}
             and item["arch_style"] == b["arch_style"], "PARENT", oid)
        need(re.fullmatch(b["fade_group"]+r"_[0-9]{2}_[A-Z0-9_]+", item["fade_group"]),
             "FADE", oid)
        for actual, base, local in zip(item["world_cm"], b["world_cm"], item["local_m"]):
            need(mm(actual, 10) == mm(base, 10)+mm(local), "OBJECT_MM", oid)
        x, y, z = (v/100 for v in item["world_cm"])
        l, w, h = (v/1000 for v in item["size_mm"])
        need(c.owns((x, y)) and c.level["bounds_m"][0][2] <= z < z+h <= c.level["bounds_m"][1][2],
             "OBJECT_BOUND", (oid, x, y, z))
        if "-DECK-" in oid or "-CUL-" in oid:
            sym, center, size, yaw, xy = members[item["name"]]
            need(cut_edges(item) == [list(q) for q in xy] and dist(center, (x, y)) < EPS and
                 size == [l, w] and item["yaw_deg"] == round(yaw % 360, 6) % 360, "JOINT", oid)
            # I05 的斜接面横跨矩形分界。仅接面上的裁边端点可进入共享斜缝。
            for j, (u, v) in enumerate(xy):
                on_joint = (item["name"].startswith("I05 ") and j in (0, 3) and
                            dist((u, v), c.seams["I05"][0]) <= 3301)
                need(on_joint or c.owns((u/1000, v/1000)), "JOINT_TILE", oid)
        else:
            need(all(c.owns(q) for q in hull((x, y, radians(item["yaw_deg"])), (l/2, l/2, w/2))),
                 "OBJECT_TILE", oid)
    need(set(x["building"] for x in rows) == set(LAND), "PARENT_SCOPE")


def midrect(rect):
    l, t, r, b = rect
    return (l+r)/2, (t+b)/2


def shape_rect(rect):
    return rect[2]-rect[0], rect[3]-rect[1]


def footprint(o, origin=(0, 0)):
    if "-DECK-" in o["id"] or "-CUL-" in o["id"]:
        return [(u/1000-origin[0], v/1000-origin[1]) for u, v in cut_edges(o)]
    x, y, _ = (v/100 for v in o["world_cm"])
    l, w = [v/1000 for v in o["size_mm"][:2]]
    return hull((x-origin[0], y-origin[1], radians(o["yaw_deg"])), (l/2, l/2, w/2))


WOOD = "榆木·桐油"
LAC = "朱漆·铜饰"
STONE = "细錾青石"
GRAY = "灰砖·素灰"
GOLD = "鎏金铜"
ROOF = "灰陶瓦·朱栱"
BRONZE = "铸铜"
GLAZE = "青釉陶"
CLOTH = "麻布·木胎"


class Model:
    """frame 只决定输入数的平面参照；输出一律以地标底心建立三维 local_m。"""
    def __init__(self, c, h, y, rain, bridge, relay):
        self.c, self.h, self.y, self.rain, self.spans, self.relay = c, h, y, rain, bridge, relay
        self.count = collections.Counter()
        self.rows, self.shapes, self.rooms, self.doors = [], {}, [], []
        self.stairs, self.walls = [], []
        self.plates = collections.defaultdict(list)
        self.frame, self.index = None, 1
        self.q1()
        self.q2()
        self.q3()
        self.q4()
        verify_rows(c, self.rows)

    def add(self, parent, kind, name, p, dims, mat, cam, note, symbol="fixture",
            yaw=0, group=None, floor_no="01"):
        b = self.c.land[parent]
        self.count[kind] += 1
        code = f"TG-D-{kind}-{self.count[kind]:04}"
        base = self.c.ref(self.frame) if self.frame else (0, 0, 0)
        world = [round((base[0]+p[0])*1000), round((base[1]+p[1])*1000), round(p[2]*1000)]
        local = [x-mm(t, 10) for x, t in zip(world, b["world_cm"])]
        size = [round(v*1000) for v in dims]
        need(min(size) > 0 and max(abs(a*1000-i) for a, i in zip(dims, size)) <= .50001, "SIZE", name)
        row = dict(id=code, name=name, zone=ZONE, sheet=f"TG-D-{self.index:03}", sublevel=LV,
                   building=parent, world_cm=[x//10 if x % 10 == 0 else x/10 for x in world],
                   local_m=[i/1000 for i in local], size_mm=size, yaw_deg=round(yaw % 360, 6) % 360,
                   fade_group=b["fade_group"]+"_"+floor_no+"_"+(group or kind),
                   camera_rule=cam, material_group=mat, arch_style=b["arch_style"], note=note)
        self.rows.append(row)
        self.plates[self.index].append(row)
        self.shapes[code] = symbol
        return row

    def slab(self, parent, code, name, rect, z, height, mat, cam, note, symbol, **opts):
        return self.add(parent, code, name, (*midrect(rect), z), (*shape_rect(rect), height),
                        mat, cam, note, symbol, **opts)

    def furnishing(self, parent, kind, name, x, y, l, w, height, note, mat=WOOD,
                   typ="table", z=None, yaw=0, group=None):
        return self.add(parent, kind, name, (x, y, self.c.z(parent) if z is None else z),
                        (l, w, height), mat, "Cutout" if height >= 1.45 else "Solid",
                        note, typ, yaw, group or kind+"_PROPS")

    def column(self, parent, kind, name, x, y, z, high, side=.8, diameter=.46):
        self.add(parent, kind, name+"柱础", (x, y, z), (side, side, .22), STONE, "Solid",
                 "方础高 220，顶面承圆柱", "base", group=kind+"_WALL")
        self.add(parent, kind, name+"檐柱", (x, y, z+.22), (diameter, diameter, high-.22),
                 LAC, "Cutout", f"柱径 {round(1000*diameter)}，柱头齐梁下", "post", group=kind+"_WALL")

    def wall(self, parent, kind, name, axis, line, a, b, z, h, holes=(), thick=.42,
             mat=GRAY, clear=3.6, swing=1):
        """穴口按全开后净宽。转轴退 60，扇厚 120，避免扇面偷占洞宽。"""
        def section(i, j, lo, ht, label, sym="wall", material=mat):
            if j-i < EPS or ht < EPS:
                return
            pos = ((i+j)/2, line, lo) if axis == "x" else (line, (i+j)/2, lo)
            dims = (j-i, thick, ht) if axis == "x" else (thick, j-i, ht)
            part = self.add(parent, kind, name+label, pos, dims, material,
                            "VisionBlocker" if sym == "wall" else "Cutout",
                            f"实厚 {round(thick*1000)}，墙顶封口" if sym == "wall" else "洞口上枋，随墙剖切",
                            sym, group=kind+"_WALL")
            self.walls.append(part)
        cursor = a
        for j, (u, width) in enumerate(sorted(holes)):
            half = width/2+.06
            need(u-half >= cursor and u+half <= b and clear <= h, "DOOR", (name, u, width))
            section(cursor, u-half-.06, z, h, f"墙{j+1}")
            section(u-half-.06, u+half+.06, z+clear, h-clear, "门楣", "lintel", LAC)
            tag = []
            for sign in (-1, 1):
                hinge = u+sign*half
                center = (hinge, line+swing*half/2) if axis == "x" else (line+swing*half/2, hinge)
                part = self.add(parent, kind, name+("左扇" if sign < 0 else "右扇"),
                                (*center, z+.02), (half, .12, clear-.04), LAC, "VisionBlocker",
                                f"90° 全开位，关闭阻视。双扇净 {round(width*1000)} × {round(clear*1000)}",
                                "door", 90 if axis == "x" else 0, kind+"_WALL")
                tag.append(part)
            self.doors.append((self.frame, kind, axis, line, u, width, swing, tag))
            cursor = u+half+.06
        section(cursor, b, z, h, f"墙{len(holes)+1}")

    def room(self, parent, kind, name, rect, z=None, fronts=None, over=.85, ridge=8.6,
             net=4.8, thick=.42, opening=3.6, sides="NSEW", floor_piece=True, roof_piece=True):
        z = self.c.z(parent) if z is None else z
        l, t, r, b = rect
        sw = thick/2
        exterior = expand(rect, over)
        need(4.6 <= net <= (5.2 if self.c.land[parent]["arch_style"] == "ROC" else 5.0)
             and ridge > net and min(r-l, b-t) > 4, "MODULE", name)
        if floor_piece:
            self.slab(parent, kind, name+"地栿台明", expand(rect, sw), z-.32, .32, STONE, "Solid",
                      "上皮齐室内地坪，行走面不抠洞", "floor", group=kind+"_FLOOR")
        sidespec = [("N", "北", "x", t, l-sw, r+sw, 1), ("S", "南", "x", b, l-sw, r+sw, -1),
                    ("W", "西", "y", l, t+sw, b-sw, 1), ("E", "东", "y", r, t+sw, b-sw, -1)]
        for side, side_cn, axis, line, a, end, direction in sidespec:
            if side in sides:
                hs = (fronts or {}).get(side, [])
                self.wall(parent, kind, name+side_cn, axis, line, a, end, z, net, hs, thick,
                          clear=opening, swing=direction)
        if roof_piece:
            self.slab(parent, kind, name+"瓦顶", exterior, z+net, ridge-net, ROOF, "RoofShadow",
                      f"梁下 {round(net*1000)}，挑 {round(over*1000)}，切线 +{f(z+net-.2)}，保投影",
                      "roof", group=kind+"_ROOF")
        self.rooms.append((self.frame, kind, name, rect, z, net, ridge, over))

    def q1(self):
        c, s = self.c, self.spans
        self.index = 1
        for parent, code, name in (("D_SW", "SW", "西南"), ("D_NE", "NE", "东北")):
            self.frame = parent
            z = c.z(parent)
            self.room(parent, code, name+"阙值堂", (-9, -9, 9, 9), z,
                      {"E" if parent == "D_SW" else "W": [(0, 4)]}, over=2.9, ridge=8,
                      net=5.2, thick=.8, opening=4.4)
            self.furnishing(parent, code, name+"验符案", 0, -2, 3.2, 1.15, .94, "核验海外符节，案前留空", LAC)
            for i, x in enumerate((-8, -3, 3, 8)):
                for y in (-6, 6):
                    self.column(parent, code, f"{name}阙{i+1}{'北' if y<0 else '南'}", x, y, z, 5.2, 1, .62)
            for tag, dz, side, height, mat, sym, rule, note in [
                    ("收分阙身", 8, 17.6, 14., GOLD, "mass", "CameraBounds", "四面收分至 13.6 m，非可达层"),
                    ("上重斗栱", 22, 15.6, 2., LAC, "mass", "Cutout", "阙身顶承重挑枋"),
                    ("金檐", 24, 20, 5., GOLD, "roof", "RoofShadow", "正脊退进，檐角上翘"),
                    ("承盘金座", 29, 6., 5, GOLD, "mass", "Solid", "上接十米银盘"),
                    ("银盘", 34, 10, 2, "錾银", "round", "Cutout", "盘心承珠，外径 10000"),
                    ("明月珠", 36, 4, 4, "月白珠玉", "round", "Cutout", "球径 4000，珠顶齐阙顶")]:
                self.add(parent, code, name+tag, (0, 0, z+dz), (side, side, height), mat, rule, note,
                         sym, group="CROWN" if sym != "roof" else "CROWN_ROOF", floor_no="02")
            need(z+40 == z+c.land[parent]["size_m"][2], "CROWN", parent)
        self.frame = None
        a, b, end = c.route("GOLD")
        run, rise = dist(a, b), b[2]-a[2]
        self.landing = (run-8*3.6-7*6)/2
        need(abs(rise-8*10*.15) < EPS and self.landing > 4 and dist(b, end) > 8, "GOLD_RUN")
        self.tower_clear = min(linebox(u, v, c.box(k))-c.roads["GOLD"]["width_m"]/2
                               for k in ("D_SW", "D_NE") for u, v in edges(c.route("GOLD")))
        need(self.tower_clear > 10, "GOLD_TOWER")
        for i in range(8):
            station = self.landing+9.6*i
            p = mix(a, b, (station+1.8)/run)
            self.stairs.append((station, a[2]+1.5*i))
            self.add("D_SW", "GOLD", f"金阶第{i+1}跑", (*p[:2], a[2]+1.5*i), (3.6, 8, 1.5),
                     "金铜包边青石", "Solid", "十级一体，踏高 150、踏深 360，露天，无横梁",
                     "stairs", degrees(atan2(b[1]-a[1], b[0]-a[0])))
            if i < 7:
                p = mix(a, b, (station+6.6)/run)
                self.add("D_SW", "GOLD", f"金阶歇台{i+1}", (*p[:2], a[2]+1.5*(i+1)-.4),
                         (6, 8, .4), STONE, "Solid", "歇台顶平接上下两跑", "floor", 45)
        deck = c.box("D_STONE")
        self.slab("D_STONE", "BR", "驿桥通长承板", deck, s.soffit, s.bridge_t, STONE, "Solid",
                  "桥面上皮 +26，双孔一体连续行车面", "floor")
        for tag, rect in s.masonry.items():
            self.slab("D_STONE", "BR", tag, rect, c.n("POST_BR", "bed_m")-.2,
                      s.soffit-c.n("POST_BR", "bed_m")+.2, STONE, "CameraBounds",
                      "实心墩台，迎水面磨角，桥下禁穿", "mass")
        x, y, z = c.ref("D_STONE")
        for sign, label in [(-1, "北"), (1, "南")]:
            self.add("D_STONE", "BR", label+"栏板", (x, y+sign*4.5, z),
                     (38, 1, 1.15), STONE, "Cutout", "内缘距轴四米，车道净八米", "rail")
        for title, sym, center, size, yaw, xy in s.cul_parts:
            floor_part = sym == "floor"
            ht = s.cul_t if floor_part else 4
            z = c.z("POST_E")-s.cul_t-(0 if floor_part else ht)
            text = "横承驿道，清渠折线盖板，厚 1000" if floor_part else "壁厚 700，净孔 2600，折点对榫"
            self.add("D_STONE", "CUL", title, (*center, z), (*size, ht), STONE,
                     "Solid" if floor_part else "CameraBounds", text+"。裁边 mm "+json.dumps(xy, separators=(",", ":")),
                     sym, yaw)
        self.frame = "D_NG"
        for k, x, y, l, w, h, label in [
                ("D_FIELD", -274, 25, .48, .48, 1.7, "北牧门西柱"),
                ("D_FIELD", -264, 25, .48, .48, 1.7, "北牧门东界柱"),
                ("D_FIELD", -221, 45, 2.4, .65, .86, "共用草架"),
                ("D_FIELD", -195, 76, 3.3, .85, 1.1, "东牧拴马横木"),
                ("D_TEST", -178, 153, 8, 3.2, .65, "观马台"),
                ("D_TEST", -165, 142, 1.2, .5, .85, "点验记时案"),
                ("D_TEST", -153.65, 126.5, .3, 15, 1.3, "试场东门北栏"),
                ("D_TEST", -153.65, 147.5, .3, 15, 1.3, "试场东门南栏")]:
            self.add(k, "FIELD", label, (x, y, c.z(k)), (l, w, h), WOOD, "Open",
                     "场内独件，留牧道与展翼净区" if k == "D_FIELD" else "试马专用，西南马门牵入，禁行车",
                     "rail")


    def q2(self):
        self.index, self.frame = 2, "D_NG"
        c, h, y, rain = self.c, self.h, self.y, self.rain
        for key, grp, net in [("D_NG", "NG", 8), ("D_SG", "SG", 6)]:
            x, v, _ = c.local("D_NG", key)
            rect = c.localbox("D_NG", key)
            z, name = c.z(key), c.land[key]["name"][-2:]
            clear = 7 if key == "D_NG" else y.high
            for sign, label in [(-1, "西"), (1, "东")]:
                a, b = sorted((sign*8, sign*net/2))
                self.slab(key, grp, name+label+"门垛", (a, v-3.5, b, v+3.5), z, clear,
                          STONE, "CameraBounds", "藏扇入垛，标宽取全开后", "mass")
                self.add(key, grp, name+label+"门扇", (sign*(net/2+.1), v, z+.02),
                         (.2, net/2, clear-.06), LAC, "VisionBlocker",
                         "全开入侧槽，闭合挡视，不侵路缘", "door")
            self.slab(key, grp, name+"门楼顶", rect, z+clear, c.land[key]["size_m"][2]-clear,
                      ROOF, "RoofShadow", f"净宽 {int(net*1000)}，梁下 {round(clear*1000)}", "roof",
                      group=grp+"_ROOF")
        self.furnishing("D_SG", "TOKEN", "南门交牌座", 9.6, 150, 1.4, .72, .95, "交牌位在路缘外", LAC)
        self.furnishing("D_SG", "TOKEN", "礼车通行牌", 9.6, 150, .24, .11, .024, "全线唯一，交牌后随车",
                        BRONZE, "box", c.z("D_SG")+.95)
        self.furnishing("D_NG", "NG", "北门核籍案", 11, 5, 2.4, 1, .94, "轮牧核籍，避开南北轴")
        # 门位净距用双垛内皮。马门前只设短墙，门外回马不占饮槽。
        for tag, (mx, v, width, high), z in [("西北牧门", h.nw, 22.5), ("西南马门", h.sw, 20.26)]:
            for s, side in ((-1, "北"), (1, "南")):
                self.add("D_BARN", "GATE", tag+side+"垛", (mx, v+s*(width/2+.45), z),
                         (.9, .9, high), STONE, "Solid", "门轴退入垛侧，贴墙收扇", "mass")
                self.add("D_BARN", "GATE", tag+side+"滑栅", (mx-.54, v+s*.75*width, z),
                         (.16, width/2, 1.7), WOOD, "VisionBlocker", "全开位，闭门停牧", "door")
            self.add("D_BARN", "GATE", tag+"门枋", (mx, v, z+high), (1, width+1.8, .48),
                     LAC, "Cutout", "梁下 4800，翼收后通行", "lintel")
        self.room("D_MED", "ISO", "隔离值庐", (-64, 2, -41, 9), 24,
                  {"S": [(-45.5, 3.6)], "W": [(5.5, 3.2)]}, over=.48, ridge=7.8)
        self.furnishing("D_MED", "ISO", "隔离轮值榻", -55, 4, 2.2, 1.4, .56, "夜守静厩，非府第", CLOTH, "bed", 24)
        self.furnishing("D_MED", "ISO", "洁具独柜", -60, 3, 2.6, .55, 2.1, "静厩专用，不与三厩混用", WOOD, "rack", 24)
        self.furnishing("D_MED", "ISO", "北诊场洗手盆", -43, 11, .88, .88, 1.05, "临东南诊口", GLAZE, "round", 24)
        for row, (tag, rect, widths, side, names) in enumerate(h.rows):
            parent = ["D_MED", "D_BARN", "D_BARN", "D_BARN", "D_GUEST"][row]
            code = ["ISOBOX", "ROYAL", "RIDE", "RESERVE", "VISIT"][row]
            z = c.z("D_GUEST" if row == 4 else "D_BARN")
            l, t, r, b = rect
            self.slab(parent, code, tag+"檐架", expand(rect, .6 if row else .45), z+4.8, 3.2,
                      ROOF, "RoofShadow", "梁底 4800，切顶线距地 4600，脊高 8000",
                      "roof", group=code+"_ROOF")
            for _, j, name, box, side, opening in (item for item in h.pens if item[0] == tag):
                alias = "·"+ALIASES[j] if tag == "御厩" else ""
                # 每栏一件开口框。仅碰撞后壁、左隔板、前栅，禁止以外包盒封死。
                self.slab(parent, "PEN", tag+f"{j+1:02} "+name+alias, box, z, 2.2,
                          WOOD, "Cutout", f"{'北' if side == 'N' else '南'}开净{round(opening*1000)}，"
                          "U形栏框，隔板厚120，末格封端，前栅收槽", "pen", group=code+"_WALL")
                mx = midrect(box)[0]
                self.add(parent, "MANGER", name+"饲槽", (mx, (b-.55 if side == "N" else t+.55), z),
                         (2, .66, .78), WOOD, "Solid", tag+"后壁饲料槽，不代端墙饮槽", "trough",
                         group=code+"_PROPS")
                front = t if side == "N" else b
                for sign, orient in [(-1, "西"), (1, "东")]:
                    self.add(parent, "JAMB", name+orient+"口柱", (mx+sign*(opening/2+.16), front, z),
                             (.32, .32, 4.8), LAC, "Cutout", f"开口净 {round(opening*1000)}，檐下承梁",
                             "post", group=code+"_WALL")
        for tag, (u, v) in rain.taps.items():
            med = tag == "医馆专用"
            k = "D_MED" if med or tag.startswith("静") else "D_GUEST" if tag == "客厩" else "D_BARN"
            z = c.z("D_MED" if med else "D_GUEST" if k == "D_GUEST" else "D_BARN")
            self.add(k, "TAP", tag+("药房净水盂" if med else "贴端饮槽"), (u, v, z),
                     (.8, 1.6 if med else 3, 1.31), GLAZE, "Solid",
                     "含端管。槽唇 920，净嘴下缘 1150，管顶 1310，断空 230。槽长沿 Y", "trough")
        for tag, j, a, b in rain.pipes:
            k = "D_MED" if tag in ("医馆专用", "静厩专用") else "D_GUEST" if tag == "客厩" else "D_BARN"
            x, v, _ = mix(a, b, .5)
            self.add(k, "PIPE", tag+f"埋管{j+1}", (x, v, min(a[2], b[2])-.08),
                     (dist(a, b), .16, abs(b[2]-a[2])+.16), "釉陶·铜箍", "Solid",
                     f"Ø160，沿长轴从 {a[2]:+.2f} 到 {b[2]:+.2f}，接头密闭。立管并入端件",
                     "pipe", degrees(atan2(b[1]-a[1], b[0]-a[0])), "W3_UNDER")
        self.add("D_BARN", "HEAD", "三厩提筒井", (*rain.lift, 20.2), (1.3, 1.3, rain.head-.18-20.2),
                 WOOD, "Solid", "乘马厩东端封井，浸没管自低井接入，水位 +20.90，提筒入高箱", "round")
        self.add("D_BARN", "HEAD", "三厩清水高箱", (*rain.lift, rain.head-.18), (1.6, 1.55, .9),
                 "柏木·铜箍", "Cutout", "箱底 +26.22，工作水面 +26.40，支管各自落槽", "box")
        self.room("D_MED", "MED", "马医馆", (-84, 75.5, -54, 92.5),
                  fronts={"S": [(-60, 4)], "W": [(85, 3.6)]}, over=1, ridge=10)
        self.wall("D_MED", "MED", "药房隔", "y", -71, 75.7, 92.3, 22, 4.8, [(84, 3.6)], .32)
        self.furnishing("D_MED", "MED", "本草百眼柜", -77, 77, 8, .62, 2.6, "药房北壁分屉", WOOD, "rack")
        self.furnishing("D_MED", "MED", "捣药案", -77, 88, 3.2, 1.2, .92, "面西临净盂")
        self.furnishing("D_MED", "MED", "诊治扶栏", -65.5, 82, 4.5, 1.4, 1.6, "东南门净进深 6500", WOOD, "rail")
        self.furnishing("D_MED", "MED", "缝裹器械架", -55.4, 80, .6, 4.8, 2.2, "东墙，远离南口", WOOD, "rack")
        self.furnishing("D_MED", "MED", "马医净水提筒", -88, 85, 1.2, 1.2, rain.vet_rise+.45,
                        "从 +20.50 提至 +23.60 后，隔空落盂", BRONZE, "round", c.z("VET"))
        for k, title, radius_add, ht in [("STORE", "蓄水池石圈", .4, 3), ("SAND", "沉沙池石圈", .4, 3),
                                         ("TREAT", "净水塘封边", .8, rain.rim-c.n("TREAT", "bed_m"))]:
            x, v, _ = c.local("D_NG", k)
            dim = c.n(k)+radius_add*2
            self.add("D_WASH" if k != "STORE" else "D_BARN", "BASIN", title,
                     (x, v, c.n(k, "bed_m")), (dim, dim, ht), STONE, "Solid",
                     f"环构件，内净直径 {round(c.n(k)*1000)}，不得填实体", "basin")
        for key, title, z, ht, size in [("WASH_TAP", "洗马净管断流嘴", rain.lip, .6, 1),
                                        ("DRAIN", "排沟格栅", 18.84, .16, 1.4)]:
            u, v, _ = c.local("D_NG", key)
            self.add("D_WASH", "WASH", title, (u, v, z), (size, size, ht), BRONZE, "Solid",
                     "两端分设，中间为十米敞坪，不得连管", "grate")
        for j, v in enumerate((104, 111, 118)):
            self.furnishing("D_WASH", "WASH", f"洗马短系架{j+1}", -110, v, 4.6, .42, 1.6,
                            "短停，不计栏位，洗毕归厩", WOOD, "rail")
        self.q2_east()


    def q2_east(self):
        c, y = self.c, self.y
        self.room("D_OFF", "OFF", "监署正堂", (30, 12, 78, 40), fronts={
            "S": [(42, 4.8), (68, 3.6)], "W": [(25, 3.6)]}, over=2, thick=.48, ridge=12)
        self.wall("D_OFF", "OFF", "籍房隔", "y", 58, 12.24, 39.76, 25, 4.8, [(26, 3.6)], .36)
        for x in (34, 52, 62, 74):
            for v in (16, 36):
                self.column("D_OFF", "OFF", f"正堂{x}·{v}", x, v, 25, 4.8, .86, .5)
        self.furnishing("D_OFF", "OFF", "造父公案", 43, 20, 4.6, 1.4, .94, "南向统调，明间留空", LAC)
        self.furnishing("D_OFF", "OFF", "御者坐榻", 43, 17.5, 2.2, 1.2, .56, "公案北", CLOTH, "bed")
        self.furnishing("D_OFF", "OFF", "监丞交缰簿案", 35, 30, 2.6, 1.1, .9, "管厩核领")
        self.furnishing("D_OFF", "OFF", "监副车调台", 52, 30, 2.6, 1.1, .9, "管车调发，非通行牌")
        self.furnishing("D_OFF", "OFF", "值守交接台", 68, 32, 3.6, 1.1, .9, "丞或副夜间在籍房交班")
        self.furnishing("D_OFF", "OFF", "典簿马籍案", 68, 21, 3.2, 1, .9, "近院与外场分本")
        self.furnishing("D_OFF", "OFF", "在籍马簿", 68, 21, .56, .42, .11, "案上单册，合千匹总籍", CLOTH, "box", 25.9)
        for j, x in enumerate((61.8, 68, 74.2)):
            self.furnishing("D_OFF", "OFF", ("轮牧交接架", "八骏马籍架", "料籍架")[j], x, 13.4,
                            4.4, .55, 2.55, "马籍房北壁分架", WOOD, "rack")
        self.room("D_OFF", "DORM", "官舍", (18, 45, 84, 54), 24,
                  {"S": [(25, 3.2), (42, 3.2), (58, 3.2), (75, 3.2)]}, ridge=8)
        for u in (34, 50, 66):
            self.wall("D_OFF", "DORM", "歇宿隔", "y", u, 45.21, 53.79, 24, 4.8, thick=.26)
        for j, x in enumerate((21.6, 28.8, 37.5, 46.5, 53.5, 62.5, 70, 80)):
            self.furnishing("D_OFF", "DORM", ("马医轮休" if j < 2 else "官舍")+"榻"+str(j+1),
                            x, 47.2, 2.25, 1.35, .52, "西端医助轮休，逐间独门", CLOTH, "bed", 24)
        for tag, name, a, b in [("HAY", "草库", 14, 36), ("FEED", "料库", 42, 60), ("COOK", "煮料房", 68, 86)]:
            self.room("D_OFF", tag, name, (a, 58, b, 68), 23.5, {"S": [((a+b)/2, 3.6)]}, ridge=8.5)
            for j, u in enumerate((a+4, b-4)):
                label, typ, material = {"HAY": ("架空草床", "rack", WOOD), "FEED": ("密封料囤", "round", GLAZE),
                                        "COOK": ("隔火煮料灶", "stove", GRAY)}[tag]
                self.furnishing("D_OFF", tag, label+str(j+1), u, 61.5, 3.4, 2.6, 1.65,
                                name+"内，南侧留搬运通道", material, typ, 23.5)
        self.room("D_OFF", "CREW", "养马力士院", (18, 73, 84, 82), 22.5,
                  {"S": [(28, 3.2), (52, 3.2), (75, 3.2)]}, ridge=8)
        self.wall("D_OFF", "CREW", "夜值房隔", "y", 66, 73.21, 81.79, 22.5, 4.8, thick=.26)
        for j in range(10):
            self.furnishing("D_OFF", "CREW", f"厩夫力士短榻{j+1:02}", 21.75+j*4.5, 75.5, 1.3, 2.25,
                            .55, "轮休使用，非编制数", CLOTH, "bed", 22.5)
        self.furnishing("D_OFF", "CREW", "夜值房交接案", 75, 76, 3, 1, .92, "三排东端交岗后短歇", WOOD, "table", 22.5)
        l, t, r, b = y.box
        self.room("D_COACH", "TACK", "鞍辔库", expand(y.sheds["鞍辔库"], -.35),
                  fronts={"S": [(31.5, 3.2)]}, over=.35, ridge=8)
        for j, u in enumerate((25, 28.5, 34.5, 38)):
            self.furnishing("D_COACH", "TACK", f"鞍辔架{j+1}", u, 87.4, 1.8, .8, 2, "避开取用门", WOOD, "rack")
        self.slab("D_COACH", "SHED", "车棚通顶", y.sheds["东车棚"], c.z("D_COACH")+6.5, 3.7,
                  ROOF, "RoofShadow", "棚前整条檐线纳入转弯障碍，不借柱间空隙", "roof", group="SHED_ROOF")
        for j, x in enumerate((44.6, 55.3, 66, 76.7, 87.4)):
            for v in (86.1, 91.4):
                self.column("D_COACH", "SHED", f"车棚{j+1}{'前' if v>90 else '后'}",
                            x, v, c.z("D_COACH"), 6.5, .86, .56)
        for name in ("南护栏", "东护栏", "西口北扇", "西口南扇"):
            self.slab("D_COACH", "EDGE", name, y.obstacles()[name], c.z("D_COACH"), 1.25,
                      WOOD, "Solid", "界线取内缘，西口一次一车", "rail")
        for k, name in [("N", "靠棚待发"), ("S", "南半进车")]:
            x, v, theta = y.park[k]
            self.slab("D_COACH", "PAD", name+"铺面", y.pads[k], c.z("D_COACH")-.18, .18,
                      STONE, "Solid", "足尺停位，面齐坪顶，非南坡候位", "pad")
            self.add("D_COACH", "RIG", name+"礼车", (x+cos(theta)*(y.body[1]-y.body[0])/2, v, c.z("D_COACH")),
                     (sum(y.body[:2]), y.body[2]*2, c.car["height_m"]), "木轮·髹漆·铜軎",
                     "Open", f"整车外廓底心，车轴在局部 X 负向 1000，朝{'西' if k=='N' else '东'}",
                     "car", degrees(theta))


    def q3(self):
        c, relay = self.c, self.relay
        self.index = 3
        self.frame = parent = "D_POST"
        z = c.z(parent)
        l, t, r, b = bbox(0, 0, *c.land[parent]["size_m"][:2])
        self.wall(parent, "POST", "驿南", "x", b-.2, l+6, r, z, 4.8,
                  [(p, relay.door) for p in relay.gates], .4, clear=4.6, swing=-1)
        self.wall(parent, "POST", "驿东北", "x", t+.2, l, r, z, 3.2, thick=.4)
        self.wall(parent, "POST", "驿东", "y", r-.2, t+.4, b-.4, z, 3.2, thick=.4)
        self.wall(parent, "POST", "驿西", "y", l+.2, t+.4, 20, z, 3.2, thick=.4)
        self.wall(parent, "POST", "西墙退进", "x", 20, l, l+6, z, 3.2, thick=.4)
        for j, (m, n) in enumerate([(20, relay.exit[1]-3.6), (relay.exit[1]+3.6, b-.4)]):
            self.wall(parent, "POST", f"西墙牧门{j+1}", "y", -30, m, n, 24.8, 7, thick=.4)
        self.add(parent, "POST", "牧门提栅", (*relay.exit, relay.lintel), (.4, 7.2, 1.7), WOOD,
                 "VisionBlocker", "直提至 +31.60，斜穿，净宽按法线取 4 m", "lintel", group="POST_WALL")
        self.room(parent, "CLOCK", "急文漏刻值房", relay.office,
                  fronts={"N": [(0, 3.6)]}, ridge=8.2)
        self.furnishing(parent, "CLOCK", "急递铜漏刻", -6, 14, 1.35, 1.35, 2.45, "分壶计刻，免挡北口",
                        BRONZE, "round")
        self.furnishing(parent, "CLOCK", "符节验印案", 0, 16, 4.2, 1.15, .92, "符节与马印分校", LAC)
        self.furnishing(parent, "CLOCK", "勘合铜印匣", 1.25, 16, .48, .32, .18, "案上验印",
                        BRONZE, "box", z+.92)
        self.furnishing(parent, "CLOCK", "急递分路架", 7.5, 16, .55, 5.4, 2.3, "急文封筒定位", WOOD, "rack")
        self.furnishing(parent, "CLOCK", "换乘簿桌", -5, 19, 2.2, .92, .85, "记出入与时刻")
        self.slab(parent, "POSTB", "驿马长厩屋盖", expand(relay.pen, 1), z+4.8, 3.8,
                  ROOF, "RoofShadow", "南向开栏，西隅牵牧，东部留备马口", "roof", group="POSTB_ROOF")
        for j in range(10):
            a = -30+j*6
            self.slab(parent, "POSTB", f"驿马栏{j+1:02}", (a, -24, a+6, -15), z, 2.15, WOOD, "Cutout",
                      "南口 3600，U 形栏。驿用周转，不计监内 28 栏", "pen", group="POSTB_WALL")
            self.furnishing(parent, "POSTB", f"驿马槽{j+1:02}", a+3, -23, 2.1, .7, .85, "背墙饮饲槽",
                            GLAZE, "trough")
            for side in (-1, 1):
                self.add(parent, "POSTB", f"{j+1:02}栏"+("西" if side < 0 else "东")+"柱",
                         (a+3+side*1.96, -15, z), (.32, .32, 4.8), LAC, "Cutout",
                         "南出檐下，净高 4800", "post", group="POSTB_WALL")
        for header, x in (("退马", -7), ("备马", 7)):
            self.furnishing(parent, "POST", header+"系柱", x, -3.25, .5, .5, 1.42,
                            "实柱，换乘北侧拴系", STONE, "post")
        self.frame = parent = "D_HOST"
        z = c.z(parent)
        l, t, r, b = bbox(0, 0, *c.land[parent]["size_m"][:2])
        self.wall(parent, "HOST", "馆南", "x", b-.25, l, r, z, 4.8, [(0, 6)], .5, clear=4.5, swing=-1)
        self.wall(parent, "HOST", "馆北", "x", t+.25, l, r, z, 3.4, thick=.5)
        for k, u in (("西", l+.25), ("东", r-.25)):
            self.wall(parent, "HOST", "馆"+k, "y", u, t+.5, b-.5, z, 3.4, thick=.5)
        self.room(parent, "LOBBY", "迎宾堂", (-19, 0, 19, 18),
                  fronts={"S": [(0, 5.4)], "N": [(0, 4)], "W": [(9, 3.2)], "E": [(9, 3.2)]},
                  over=1.5, ridge=10, thick=.48)
        for x in (-15, -6, 6, 15):
            for v in (3, 15):
                self.column(parent, "LOBBY", f"迎宾堂{x}·{v}", x, v, z, 4.8)
        self.furnishing(parent, "LOBBY", "来使登记长案", -5.5, 9, 5.6, 1.15, .92, "西记使团名册", LAC)
        self.furnishing(parent, "LOBBY", "随行名簿", -6, 9, .55, .42, .12, "登记案西半", CLOTH, "box", z+.92)
        self.furnishing(parent, "LOBBY", "传舍辨伪台", 6, 9, 4.6, 1.35, 1, "东核信物，台下实心", STONE)
        self.furnishing(parent, "LOBBY", "辨印照鉴", 6.8, 9, .7, .48, .55, "台上支镜", BRONZE, "round", z+1)
        self.furnishing(parent, "LOBBY", "验毕存牒柜", 12.4, 1.4, 4, .55, 2.4, "北壁候取", WOOD, "rack")
        self.room(parent, "WAIT", "候旨廊", (-21, -24, 21, -15),
                  over=1, sides="N", ridge=8.2)
        for i in range(8):
            self.column(parent, "WAIT", "候旨廊"+str(i+1), -21+6*i, -15, z, 4.8)
        for i in (-1, 1):
            self.furnishing(parent, "WAIT", ("西" if i < 0 else "东")+"候旨长榻",
                            i*12, -21.5, 9, 1.2, .55, "面向后庭，廊中留传旨位", CLOTH, "bed")
        for j, v in enumerate((-16, 0, 16)):
            suffix = "甲乙丙"[j]
            start = len(self.rows)
            self.room(parent, "SUITE", "使馆"+suffix, (-57, v-7, -27, v+7),
                      fronts={"E": [(v, 3.2)]}, over=.8, ridge=8.5)
            self.wall(parent, "SUITE", suffix+"内寝隔", "y", -43, v-6.79, v+6.79,
                      z, 4.8, [(v, 3)], .32)
            self.furnishing(parent, "SUITE", suffix+"套间卧榻", -52, v-3.4, 3, 1.8, .64,
                            "内寝独用，床头在北", CLOTH, "bed")
            self.furnishing(parent, "SUITE", suffix+"行笥架", -54, v+4, 3.6, .75, 1.5, "内寝南侧", WOOD, "rack")
            self.furnishing(parent, "SUITE", suffix+"外间客案", -35, v-3, 3, 1.1, .84, "迎外客")
            self.furnishing(parent, "SUITE", suffix+"屏风", -38, v+3.8, 4, .28, 2.42,
                            "避开套门开扇", LAC, "screen")
            self.room(parent, "ATT", "随从房"+suffix, (27, v-7, 57, v+7),
                      fronts={"W": [(v, 3.2)]}, over=.8, ridge=8.5)
            for i, x in enumerate((34, 40, 46, 52)):
                self.furnishing(parent, "ATT", suffix+str(i+1)+"随从榻", x, v-4, 1.5, 2.3, .52,
                                "北壁靠榻，南侧通道", CLOTH, "bed")
            self.furnishing(parent, "ATT", suffix+"随从长几", 44, v+3.6, 9, .86, .8, "南侧共用")
            self.furnishing(parent, "ATT", suffix+"随行箱架", 55, v+2, .65, 6, 1.9, "东墙存行李", WOOD, "rack")
            for row in self.rows[start:]:
                token = row["id"].split("-")[2]
                row["fade_group"] = row["fade_group"].replace("_"+token+"_", "_"+token+"_"+"ABC"[j]+"_")


    def q4(self):
        self.frame, self.index = "D_WEN", 4
        c, parent = self.c, "D_WEN"
        z = c.z(parent)
        self.wx = [-27, -22.5, -17.5, -12.5, -7.8, -3.6, 3.6, 7.8, 12.5, 17.5, 22.5, 27]
        self.wy = [-10.5, -4.5, 4.5, 10.5]
        self.room(parent, "WEN", "文昌殿", (-23, -6.85, 23, 6.85),
                  fronts={"S": [(-15, 3.2), (0, 5.4), (15, 3.2)], "E": [(0, 3.4)], "W": [(0, 3.4)]},
                  thick=.48, opening=4.2, ridge=12, roof_piece=False, floor_piece=False)
        self.slab(parent, "WEN", "文昌殿回廊台基", (-28.5, -12, 28.5, 12), z-1, 1,
                  STONE, "Solid", "月台上皮 +11，南阶落院 +10", "floor", group="WEN_FLOOR")
        self.slab(parent, "WEN", "文昌殿重檐顶", bbox(0, 0, *c.land[parent]["size_m"][:2]),
                  z+4.8, 7.2, ROOF, "RoofShadow", "外柱挑 2000，明间挑空，附灯同切",
                  "roof", group="WEN_ROOF")
        for j, v in enumerate(self.wy):
            for i, x in enumerate(self.wx):
                edge = j in (0, 3) or i in (0, len(self.wx)-1)
                if edge or i in (4, 7):
                    self.column(parent, "WEN", f"{i+1}{'ABCD'[j]}", x, v, z, 4.8,
                                .86 if edge else .98, .5 if edge else .64)
        for x in (-15, 0, 15):
            self.add(parent, "WEN", ("西" if x < 0 else "东" if x else "中")+"御阶",
                     (x, 13.6, z-1), (5 if x else 7.2, 3.2, 1), STONE, "Solid",
                     "8 级，每级 125 × 400，南低北高", "steps")
        self.furnishing(parent, "WEN", "文昌帝君考校大案", 0, -.6, 6.8, 1.6, .96,
                        "朝南，案前至扇尖留回身，中央挑空", LAC)
        self.furnishing(parent, "WEN", "文昌判笔承架", -2.1, -.6, .56, .28, .48,
                        "案西承笔", BRONZE, "box", z+.96)
        self.furnishing(parent, "WEN", "考校呈卷", 1.7, -.6, .85, .52, .16,
                        "案东展卷", CLOTH, "box", z+.96)
        self.furnishing(parent, "WEN", "帝君坐榻", 0, -3.1, 2.9, 1.25, .6, "屏案之间", CLOTH, "bed")
        self.furnishing(parent, "WEN", "文运碑屏", 0, -5.8, 10.2, .52, 4.15,
                        "立于北壁前，屏顶低于梁底 650", "墨石·填金", "screen")
        for x, name in [(-15, "西"), (15, "东")]:
            self.furnishing(parent, "WEN", name+"侧校雠案", x, -3, 4.2, 1.1, .92, "供并案比勘")
            self.add(parent, "WEN", name+"廊悬灯", (x, -9, z+3.4), (.72, .72, 1.4),
                     "铜骨纱灯", "RoofShadow", "灯底 3400，避净口，随檐保影", "lamp", group="WEN_ROOF")
        self.wall(parent, "COURT", "文昌北垣", "x", -17, -60, 34, 10, 3.2, thick=.54)
        self.wall(parent, "COURT", "文昌西垣", "y", -60, -16.73, 74.73, 10, 4.8,
                  [(43, 4.8)], .54, clear=4.2)
        self.wall(parent, "COURT", "文昌东垣", "y", 34, -16.73, 74.73, 9, 3.8, thick=.54)
        self.wall(parent, "COURT", "文昌南垣", "x", 75, -60, 34, 9, 4.8,
                  [(-17, 5.4)], .54, clear=4.2, swing=-1)
        self.room("D_RECEIVE", "RECV", "收文厅", (-50.5, 30.5, -27.5, 55.5),
                  fronts={"W": [(43, 4.2)], "E": [(43, 4.2)], "N": [(-39, 3.2)]}, over=1.5, ridge=10)
        self.furnishing("D_RECEIVE", "RECV", "呈文登记长案", -39, 39.4, 8.2, 1.2, .94, "西门入，案南净道")
        self.furnishing("D_RECEIVE", "RECV", "同案牒匣", -40, 39.4, .82, .48, .25, "一案并收多份呈文", LAC,
                        "box", 10.94)
        self.furnishing("D_RECEIVE", "RECV", "案卷交发案", -39, 49, 5, 1, .92, "交两司，避开东门")
        for i, x in enumerate((-47, -42, -36, -31)):
            self.furnishing("D_RECEIVE", "RECV", ("州县", "城隍", "土地", "各司")[i]+"分案架",
                            x, 54, 3.6, .55, 2.6, "实深 550，面北取牍", WOOD, "rack")
        for key, kind, name, tags in [
                ("D_MERIT", "MERIT", "功名司", ["州学籍", "县学籍", "科举", "榜册", "覆核", "冒籍"]),
                ("D_BOOK", "BOOK", "仙籍司", ["仙籍总簿", "任期", "辖境", "水患", "考课", "批文"])]:
            r = c.localbox(parent, key)
            u, v = midrect(r)
            self.room(key, kind, name, expand(r, -1.5), fronts={"W": [(v, 3.6)]}, over=1.5, ridge=10)
            for j, tag in enumerate(tags):
                x = -3+5.6*j
                for i, dy in enumerate((-5.8, 5.8)):
                    self.furnishing(key, kind, tag+("北架" if i == 0 else "南架"), x, v+dy,
                                    4.2, .55, 2.6, f"{name}柜列，背封板计入实深", WOOD, "rack")
            self.furnishing(key, kind, "考课核案" if key == "D_BOOK" else "功名校榜案",
                            10, v, 5.2, 1.35, .94, "两侧取卷，西侧呈案", LAC)
            self.furnishing(key, kind, "仙籍总簿" if key == "D_BOOK" else "功名榜册",
                            9, v, .78, .48, .18, "核案上工作本", CLOTH, "box", c.z(key)+.94)
            self.furnishing(key, kind, name+"封牍台", 22, v, 3.4, 1.1, .9, "东端分送")
        self.slab(parent, "PAVE", "文昌内庭联坡", (-19.4, 46, -14.6, 58), 8.75, 1.25,
                  STONE, "Solid", "顶北 +10 至南 +9，净宽 4800，坡 1∶12，不接阁道", "floor", group="COURT_FLOOR")
        self.slab(parent, "PAVE", "西门接驿道斜铺", (-71, 40.9, -60, 45.1), 9.75, .75,
                  STONE, "Solid", "顶西 +10.50，东 +10，低侧平接门槛", "floor", group="COURT_FLOOR")
        self.slab(parent, "PAVE", "南门外转西石路", (-71, 76.9, -17, 81.1), 8.75, .58,
                  STONE, "Solid", "东接南门 +9，西入驿道 +9.33，再南下 I02", "floor", group="COURT_FLOOR")
        # 无独立 GALLERY 地标。借最近的文昌殿基点，GALLERY 分组独立，绝不随殿切顶。
        self.frame = None
        s = self.spans
        for i, (x, v) in enumerate(s.piers, 1):
            # 基脚按两岸整台的工作地坪或坡脚分级伸入岩座。
            bottom = 9 if x < -450 else (7 if x <= -360 else 1)
            self.add(parent, "PIER", f"阁道 P{i:02} 基脚", (x, v, bottom-1.4),
                     (s.pier_foot, s.pier_foot, 1.4), STONE, "CameraBounds",
                     "独立承台，净距取 3200 方形全脚", "base", group="GAL_BASE")
            self.add(parent, "PIER", f"阁道 P{i:02} 墩身", (x, v, bottom),
                     (2.4, 2.4, s.gal_bottom-bottom), STONE, "CameraBounds",
                     "方墩承至梁下，无攀行面", "mass", group="GAL_BASE")
        # 廊板接缝用裁边实形。室内梁底与桥下净空分别验算。
        cap = c.z("I05")
        for desc, sym, center, size, yaw, corners in gallery_parts(c):
            low, h, mat, cam, text, group = {
                "deck": (s.gal_bottom, s.gal_t, STONE, "Solid", "板宽 5200，按缝切角，禁抠行走面", "GAL_FLOOR"),
                "roof": (cap+4.8, 2.6, ROOF, "RoofShadow", "展檐 6600，独立廊顶保影", "GAL_ROOF"),
                "rail": (cap, 1.25, LAC, "Cutout", "厚 300，栏内面距轴 2000，无侧开口", "GAL_WALL")
            }[sym]
            self.add(parent, "DECK", desc, (*center, low), (*size, h), mat, cam,
                     text+"。裁边 mm "+json.dumps(corners, separators=(",", ":")), sym, yaw, group)
        self.arcade = []
        for i, (a, b) in enumerate(edges(s.deck)):
            n = ceil(dist(a, b)/5.2)
            for j in range(n):
                center = mix(a, b, (j+.5)/n)
                self.arcade.append(center)
                for sign in (-1, 1):
                    xy = plus(center, perp(a, b, sign*2.45))
                    self.add(parent, "GPOST", f"阁道 {i+1} 跨 {j+1:02}"+("北" if sign > 0 else "南")+"廊柱",
                             (*xy, cap), (.28, .28, 4.8), LAC, "Cutout",
                             "圆柱骑板边，与栏外面错开 10，柱头齐檐梁", "post",
                             degrees(atan2(b[1]-a[1], b[0]-a[0])), "GAL_WALL")


def solid_intersection(a, b, tolerance=.001):
    """俯视凸多边形分离轴复验，允许构件共边。"""
    for loop in (a, b):
        for i, j in edges([*loop, loop[0]]):
            u, v = perp(i, j, 1)
            p, q = ([x*u+y*v for x, y in poly] for poly in (a, b))
            if max(p) <= min(q)+tolerance or max(q) <= min(p)+tolerance:
                return False
    return True


# ---------- 完工复验与可定向触发的反例 ----------

def objects_in(m, sheet, origin, exclude=()):
    for o in m.plates[sheet]:
        sym = m.shapes[o["id"]]
        if sym not in exclude:
            yield o, bound(footprint(o, m.c.ref(origin))), sym


def check_layout(m):
    c = m.c
    # 由清册回算地面障碍，不让平面图另画一套缩小的门扇。
    skip = {"floor", "roof", "pad", "lintel", "steps", "stairs", "deck", "joint",
            "car", "pen", "grate", "basin", "pipe"}
    for index in range(1, 5):
        obs = [(o, b, sym, mm(o["world_cm"][2], 10), mm(o["world_cm"][2], 10)+o["size_mm"][2])
               for o, b, sym in objects_in(m, index, "D_NG", skip|{"mass"})]
        for (o, b, s, lo, hi), (o2, b2, t, lo2, hi2) in PAIRS(obs, 2):
            if hi <= lo2 or hi2 <= lo or not overlaps(expand(b, -.001), b2):
                continue
            # 折角栏榫、斜向廊柱需用裁口实形再检。
            need(s == t == "wall" or not solid_intersection(footprint(o), footprint(o2)),
                 "PROP_CLASH", (o["id"], o["name"], o2["id"], o2["name"]))
    check_hinges(m)
    for frame, kind, axis, line, u, width, swing, leaves in m.doors:
        ab = [bound(footprint(o, c.ref(frame))) for o in leaves]
        i = 0 if axis == "x" else 1
        need(abs(ab[1][i]-ab[0][i+2]-width) < EPS and width >= 2.8, "OPEN", leaves[0]["id"])
    m.actual = {}
    for tag, run, sheet, base, margin in [
            ("病马", m.h.to_vet, 2, "D_NG", .25),
            ("病马回栏", m.h.to_vet.reverse_walk(), 2, "D_NG", .25),
            ("逾轮回栏", m.h.test.reverse_walk(), 2, "D_NG", .25),
            *((tag+"返场", run.reverse_walk(), 2, "D_NG", .25) for tag, run in m.h.guest_runs.items()),
            *((tag, run, 2, "D_NG", .25) for tag, run in m.h.guest_runs.items()),
            ("白义", m.h.white, 2, "D_NG", .35), ("回身", m.h.return_turn, 2, "D_NG", .35),
            ("归栏", m.h.back, 2, "D_NG", .35), ("逾轮", m.h.test, 2, "D_NG", .25),
            ("急递", m.relay.run, 3, "D_POST", .3),
            *((k, run, 2, "D_NG", .5) for k, run in m.y.routes.items())]:
        bounds = expand(bound(run.points(15)), run.radius+2)
        obstacles = {o["id"]: b for o, b, s in objects_in(m, sheet, base, skip) if overlaps(b, bounds)}
        hit = run.clearance(obstacles)
        need(hit[0] >= margin, "ACTUAL_BARRIER", (tag, hit))
        m.actual[tag] = hit
    # 西门入，穿收文厅两门至内庭。西门闭时从南门经内庭到收文厅东口。
    m.walk = {
        "西门": [(-71, 43), (-60, 43), (-50.5, 43), (-27.5, 43), (-17, 43)],
        "南门": [(-71, 83), (-71, 79), (-17, 79), (-17, 75), (-17, 43)],
        "殿案": [(-17, 43), (-17, 20), (0, 20), (0, 12), (0, 3)],
        "功名": [(-17, 43), (-17, 36), (4, 36)], "仙籍": [(-17, 43), (-17, 62), (4, 62)]}
    ob = [(o["id"], b) for o, b, sym in objects_in(m, 4, "D_WEN", skip) if "DECK" not in o["id"]]
    for x in (-15, 15):
        m.walk["西侧门" if x < 0 else "东侧门"] = [(x, 20), (x, 2)]
    m.walk_gaps = {}
    for label, path in m.walk.items():
        hit = min((linebox(a, b, box), oid) for a, b in edges(path) for oid, box in ob)
        need(hit[0] >= 1.4-EPS, "WALK", (label, hit))
        m.walk_gaps[label] = hit[0]*2
    m.closed_west = reroute_wen(m, ob)
    m.porch = min(abs(m.wx[0])-23, abs(m.wy[0])-6.85)-.48/2-.86/2
    need(m.porch >= 2.8 and all(o["size_mm"][1] == 550 for o in m.plates[4]
                                if m.shapes[o["id"]] == "rack"), "AISLE")
    check_passages(m)
    m.outlets = as_built(m)
    need(m.count["PEN"] == 28 and m.count["RIG"] == 2 and
         len([o for o in m.rows if o["name"] == "礼车通行牌"]) == 1, "COUNT")
    return m


def as_built(m):
    """从交工路径、栏内边和实际道路净带放样。对面施工坐标与总控统一按世界整数毫米对照。"""
    c = m.c
    source = {"I02": "POST", "I05": "GALLERY", "I06": "GALLERY", "I07": "COACH",
              "I08": "WEST", "I18": "GOLD", "I19": "SHOULDER", "I20": "POST",
              "I37": "CREEK", "I38": "POST", "I39": "GOLD", "I40": "WEST",
              "I53": "COACH", "I57": "POST", "H05": "IN", "H06": "IN", "H08": "BROOK",
              "H09": "BROOK", "H10": "GREEN", "H11": "CLEAN"}
    built = {}
    for k, family in source.items():
        wet = family in c.runs
        refs = c.runs[family] if wet else c.alignments[family]
        path = c.wet(family) if wet else c.route(family)
        ix = refs.index(k)
        center = path[ix]
        if k in ("I53", "I07"):
            v = m.y.line if k == "I53" else m.y.stop
            pose = next(q for q in m.y.routes["S出"].points() if abs(q[1]-v)<EPS)
            center = (*c.shift("D_NG", pose[:2]), next(q[2] for q in m.y.grade if q[1] == v))
        elif k == "I37":
            _, center = crossing(c, "POST", "CREEK")
        if wet:
            width = c.n(k)
            lo, high = c.n(k, "bed_m"), c.n(k, "flood_m")+.8
        else:
            route = c.roads["ROCK" if k in {"I20", "I57"} else family]
            width = route["width_m"]
            lo, high = center[2], center[2]+min(route["clear_m"], c.ports[k]["clear_m"])
        # 法向必须按契约指定射线取向。部分接面由临区来向或相邻接面定向。
        first, last = c.points(c.ports[k]["direction_refs"])
        ux, uy = unit(first, last)
        xy = [(center[0]+sign*uy*width/2, center[1]-sign*ux*width/2) for sign in (1, -1)]
        pts = [tuple(round(x*1000) for x in center)]
        pts += [(round(x*1000), round(y*1000), round(level*1000))
                for level, ends in [(lo, xy), (high, xy[::-1])] for x, y in ends]
        if k in ("I05", "I06"):
            rails = [o for o in m.plates[4] if o["name"].startswith(k+" ") and m.shapes[o["id"]] == "rail"]
            corners = {tuple(p) for o in rails for p in cut_edges(o)}
            need(len(rails) == 2 and all(q[:2] in corners for q in pts[1:3]), "RAIL_FACE", k)
        need(pts == c.seams[k], "BUILT_MM", (k, pts, c.seams[k]))
        built[k] = dict(center_and_corners_mm=pts, line=family, direction_refs=c.ports[k]["direction_refs"],
                        width_mm=mm(width), low_mm=pts[1][2], high_mm=pts[3][2],
                        grade_in_pct=round(slope(path[ix-1], path[ix]), 8) if ix else None,
                        grade_out_pct=round(slope(path[ix], path[ix+1]), 8) if ix+1<len(path) else None)
    return built


def reroute_wen(m, obstacles, force=False):
    # 西门完全闭合，用南门到内庭，再逆穿收文厅东口。不得借阁道。
    closed = [*obstacles, ("西垣闭扇", bbox(-60, 43, .12, 4.92))]
    way = m.walk["西门"] if force else m.walk["南门"]+[(-27.5, 43), (-39, 43)]
    margin = min(linebox(a, b, r) for a, b in edges(way) for _, r in closed)
    need(margin >= 1.4, "WEST_LOCK", margin)
    return 2*margin


def check_hinges(m, misplaced=False):
    """门的完整 90° 扇域。先按外包排除，再以角点步距不大于 10 mm 复查近物。"""
    low = math.inf
    for frame, kind, axis, line, u, width, swing, leaves in m.doors:
        h = width/2+.06
        plate = int(leaves[0]["sheet"][-1])
        z = leaves[0]["world_cm"][2]/100
        z1 = z+leaves[0]["size_mm"][2]/1000
        skip = {"roof", "floor", "wall", "lintel", "door", "pipe", "pad", "steps", "stairs", "deck", "joint"}
        objs = {}
        for o, b, sym in objects_in(m, plate, frame, skip):
            zz = o["world_cm"][2]/100
            if zz >= z1 or zz+o["size_mm"][2]/1000 <= z:
                continue
            if misplaced and "药房净水盂" in o["name"]:
                b = bbox(-82.5, 85, .8, 1.6)
            objs[o["id"]] = b
        for sign, leaf in zip((-1, 1), leaves):
            center = u+sign*h
            x, y = (center, line) if axis == "x" else (line, center)
            nearby = {k: b for k, b in objs.items() if pointgap((x, y), b) <= h+1.6}
            if not nearby:
                continue
            radius = hypot(.06, h)
            count = ceil(pi*radius/.02)
            deduct = radius*pi/(4*count)
            for j in range(count+1):
                a = j*pi/(2*count)
                dx, dy = -sign*cos(a), swing*sin(a)
                yaw = atan2(dy, dx) if axis == "x" else atan2(dx, dy)
                for k, bb in nearby.items():
                    g = obb_gap((x, y, yaw), (0., h, .06), bb)-deduct
                    need(g > .02, "DOOR_SWEEP", (leaf["id"], k, g))
                    low = min(g, low)
    m.hinge_gap = low


def check_passages(m, blocked=False):
    """回读实体平面，实检受影响巷宽、三套来使住房和实际喉口。"""
    skip = {"roof", "floor", "lintel", "pipe", "pad", "steps", "car"}
    m.passages = {}
    def path_gap(tag, way, sheet, base, minw):
        obstacles = [(o["name"], bb) for o, bb, sym in objects_in(m, sheet, base, skip)]
        if blocked and sheet == 2:
            obstacles.append(("井台侵横巷", bbox(-49, 53.8, 1.6, 1.55)))
        d, name = min((2*linebox(a, b, bb), name) for name, bb in obstacles for a, b in edges(way))
        need(d+EPS >= minw, "PASSAGE", (tag, name, d))
        m.passages[tag] = (way, d, name)
    for tag, path, width in [
            ("厩间北巷", [(-92, 41), (-11, 41)], 5.5),
            ("厩间背巷", [(-92, 54), (-11, 54)], 3.6),
            ("西牵行", [(-92, 21), (-92, 73)], 5), ("东交缰", [(-11, 21), (-11, 73)], 5)]:
        path_gap(tag, path, 2, "D_NG", width)
    path_gap("迎宾候旨", [(0, 28.5), (0, -19)], 3, "D_HOST", 4)
    for direction, side in [(-1, "来使"), (1, "随从")]:
        for j, v in enumerate((-16, 0, 16)):
            way = [(0, 11.9), (11.5*direction, 11.9), (11.5*direction, 9),
                   (23*direction, 9), (23*direction, v), (-51 if direction < 0 else 44, v)]
            path_gap(side+"甲乙丙"[j], way, 3, "D_HOST", 2.8)
    for side in ("SUITE", "ATT"):
        need(len({o["fade_group"] for o in m.plates[3] if o["id"].split("-")[2] == side and
                  m.shapes[o["id"]] == "roof"}) == 3, "ROOM_GROUP", side)
    # 预备与退马的牵引（系柱前止）同放牧主流分侧，不横切急递 U 形扫掠。
    rel = m.relay
    rel.posts_gap = math.inf
    for sign in (-1, 1):
        support = [(21*sign, -11), (7*sign, -11), (7*sign, -5.6)]
        gap = min(seggap(a, b, e, g) for a, b in edges(support) for e, g in edges(rel.herd))
        d = min(dist(v, nearest(v, a, b)) for v in rel.run.points() for a, b in edges(support))
        rel.posts_gap = min(rel.posts_gap, gap-2*rel.rad, d-2*rel.rad-rel.run.step/2)
    need(rel.posts_gap > .2, "RELAY_POST", rel.posts_gap)
    # 试场接入后只抵点验位，核已放置栏、记时案、草架和横木。
    ob = {o["id"]: bb for o, bb, sym in objects_in(m, 1, "D_NG") if "-FIELD-" in o["id"]}
    m.field_gaps = {k: run.clearance(ob)[0] for k, run in (("逾轮", m.h.test), ("白义", m.h.white))}
    need(min(m.field_gaps.values()) > .25 and all(not overlaps(m.h.open_space, bb)
                                                   for bb in ob.values()), "FIELD_PROP", m.field_gaps)
    # 普通马在试场、诊室和客厩各自转身。以全姿态包络圆量至清册中最近实件。
    m.turnback = {}
    for name, route in [("病马", m.h.to_vet), ("逾轮", m.h.test), *m.h.guest_runs.items()]:
        nears = (bb for sheet in (1, 2) for o, bb, kind in objects_in(m, sheet, "D_NG",
                 skip|{"pen", "stairs", "deck", "joint"}))
        remaining = min(pointgap(route.end, bb) for bb in nears)-route.radius
        if name in m.h.guest_runs:
            remaining = min(remaining, 4.5-.12-route.radius)
        need(remaining > .3, "TURN_HORSE", name)
        m.turnback[name] = remaining
    # S 板面为划定的来车位。车在南位而 N 尚空的额外轨迹仅作几何反查，不放宽一牌约束。
    sg = m.c.local("D_NG", "D_SG")
    need(m.y.line-sg[1]-3.5-m.y.body[0] > 0 and m.y.stop-m.y.line > sum(m.y.body[:2]),
         "LINE_LENGTH")
    # 提筒与井台不得借用排间净宽，外联管必须能从源端逐点到达。
    need(all(row["size_mm"][1] == 160 for row in m.plates[2] if "-PIPE-" in row["id"]), "PIPE_SIZE")


def reject_cases(m):
    """只认指定故障码。算术异常或其他报错不能冒充测试通过。"""
    c = m.c
    bad = []
    def expect(title, code, action):
        try:
            action()
        except Fault as exc:
            need(exc.code == code, "WRONG_FAILURE", (title, code, exc))
            bad.append((title, code))
        else:
            raise Fault("ACCEPTED", title)

    def wrong_face(k, corner):
        trial = copy.deepcopy(c.d)
        side = trial["cross_zone_interfaces"][k]["ends"][1]
        pt = side["section_local_mm"][2] if corner else side["local_mm"]
        pt[2] += 1
        Control(trial).check()

    def wrong_object(field):
        o = copy.deepcopy(m.rows[0])
        if field == "local_m":
            o[field][0] = round(o[field][0]+.001, 3)
        else:
            o[field] = "FG_TG_D_HOST_02_ROOF"
        verify_rows(c, [o]+m.rows[1:])

    expect("I07 接面升高 1 mm", "FACE_MM", lambda: wrong_face("I07", False))
    expect("H06 右上角升高 1 mm", "FACE_MM", lambda: wrong_face("H06", True))
    expect("套车场东护栏内移 7 m，停车仍能摆下，回转擦栏", "CAR_WALL", lambda: Yard(c).check(trim=7))
    expect("压缩两位间距 3000，停稳不碰但回转擦车", "CAR_CAR", lambda: Yard(c, squeeze=3).check())
    expect("西口收窄至 3 m", "CAR_WALL", lambda: Yard(c).check(width=3))
    expect("南门梁下压到 5.6 m", "COACH_TOP", lambda: Yard(c).check(high=5.6))
    expect("南坡同时放第二辆车", "TOKEN", lambda: m.y.traffic(vehicles=2))
    expect("放车线精确停点错 1 mm", "I53", lambda: Yard(c).check(offset=.001))
    expect("两位均满仍放车上坡", "HOLD_FULL",
           lambda: m.y.traffic(arriving=True, north_busy=True, south_busy=True))
    expect("无牌放车", "TOKEN", lambda: m.y.traffic(token=False))
    expect("药房净水盂移回西门扇扫掠区", "DOOR_SWEEP", lambda: check_hinges(copy.copy(m), True))
    expect("牌在下端时先占南位", "SOUTH_HOLD", lambda: m.y.traffic(arriving=True, south_busy=True))
    expect("占用放车线候车", "TOKEN", lambda: m.y.traffic(line_free=False))
    expect("来车未清道即牵客马横穿", "UNHITCH", lambda: m.y.traffic(crossing=True))
    expect("改从试马场绕行", "NO_TEST_ROAD", lambda: m.y.traffic(use="D_TEST"))
    for key in ("DRINK", "GREEN_SRC", "PEACH_SRC"):
        expect("污排加管直连 "+key, "DIRTY_LINK", lambda k=key: Water(c).check(outlets=[k]))
    expect("净管嘴压至 +19.20 m", "SIPHON", lambda: Water(c).check(lip=19.2))
    expect("封闭塘削堤至 +15.30 m", "RIM", lambda: Water(c).check(rim=15.3))
    expect("拆掉高位提筒，强令低水自上厩台", "LIFT", lambda: Water(c).check(lift=False))
    expect("将提筒井移回厩间背巷", "PASSAGE", lambda: check_passages(copy.copy(m), blocked=True))
    for k in ("GAL_R", "D_WEN"):
        expect("阁道增梯至 "+k, "GALLERY_LINK", lambda target=k: Spans(c).check(stair=target))
    expect("阁道墩基移到引渠中心", "PIER", lambda: Spans(c).check(pier=c.ref("GAL_IN")[:2]))
    expect("石桥压低 0.40 m，东孔低于 5.50 m", "LOW_BEAM", lambda: Spans(c).check(deeper=.4))
    expect("把石涵改为直壁，西南出水穿墙", "CULVERT", lambda: Spans(c).check(straight=True))
    expect("文昌西门闭锁仍试从西门入", "WEST_LOCK", lambda: reroute_wen(m, [], True))
    expect("驿使门缩至 1.6 m", "RELAY", lambda: Dispatch(c).check(narrow=1.6))
    expect("驿西提栅只升至 +30.50，坡顶不足 5.50", "HERD_HEAD", lambda: Dispatch(c).check(lintel=30.5))
    expect("白义端栏收窄至 3.4 m", "WING", lambda: Herd(c).check(penwidth=3.4))
    expect("牧门缩窄至 3.6 m", "WING", lambda: Herd(c).check(gatewidth=3.6))
    expect("西北牧门闭锁，停牧并在栏前回身", "WING", lambda: Herd(c).check(locked=True))
    expect("单件局部 X 多计 1 mm", "OBJECT_MM", lambda: wrong_object("local_m"))
    expect("阙件误挂传舍二层", "FADE", lambda: wrong_object("fade_group"))
    m.negative = bad
    return bad


def build():
    c = load_control()
    m = Model(c, Herd(c).check(), Yard(c).check(), Water(c).check(), Spans(c).check(), Dispatch(c).check())
    check_layout(m)
    reject_cases(m)
    return m


# ---------- 纸面绘图。所有位置直接写入最外层 mm 坐标系，便于浏览器逐笔复量。 ----------

PAPER, WHITE, INK, MUTED = "#f7f6ef", "#fffef9", "#173d42", "#496563"
GRID, PALE, STONEF, ROCK = "#b1c3bd", "#e8efeb", "#d8dbd2", "#667977"
TEAL, SEAF, BLUE, WATERF = "#006762", "#c7e7df", "#175f84", "#aedce8"
COPPER, SAND, CLAY, RED = "#865018", "#f4e4bc", "#bc6835", "#9a3828"
VIOLET, LILAC, MEADOW, MOSS = "#634678", "#e4daeb", "#e0ebd1", "#527046"
NIL = "none"
CODES = [COPPER, TEAL, RED, VIOLET]


def fontwidth(s):
    def charwidth(ch):
        if unicodedata.east_asian_width(ch) in ("F", "W"):
            return 1.02
        if ch in "MW@%—×→↔←":
            return 1.
        if ch in " .,!|:·()[]":
            return .40
        if ch.isupper():
            return .79
        return .635
    return sum(charwidth(ch) for ch in s)


def esc(s):
    return html.escape(str(s), quote=True)


def attrs(**values):
    return " ".join(f'{k.replace("_","-")}="{esc(f(v) if type(v) in (float,int) else v)}"'
                    for k, v in values.items() if v is not None)


class Occupied:
    """候选文字只能落入笔线间的空白。终检另在 Edge 按真实字框遍历全部笔线。"""
    def __init__(self):
        self.cells = collections.defaultdict(list)
        self.boxes = []

    @staticmethod
    def bins(b):
        return itertools.product(range(floor(b[0]/52), floor(b[2]/52)+1),
                                 range(floor(b[1]/52), floor(b[3]/52)+1))

    def segment(self, a, b, weight):
        box = expand(bound((a, b)), weight/2)
        for ij in self.bins(box):
            self.cells[ij].append((a, b, weight/2))

    def free(self, r):
        if any(overlaps(r, b) for b in self.boxes):
            return False
        return not any(linehits(a, b, expand(r, h)) for k in self.bins(r)
                       for a, b, h in self.cells.get(k, ()))

    def leader(self, a, b):
        return not any(linehits(a, b, expand(q, 1)) for q in self.boxes)


class Panel:
    def __init__(self, page, tag, rect, title="", scale="", note="", size=17):
        self.page, self.tag = page, tag
        self.x, self.y, self.w, self.h = rect
        self.r, self.b = self.x+self.w, self.y+self.h
        self.rect = (self.x, self.y, self.r, self.b)
        self.bounds = expand(self.rect, -2)
        self.u = Occupied()
        self.geom, self.labels, self.pending = [], [], []
        self.role = "building"
        self.active = None
        page.panels.append(self)
        if title:
            x, y, w, _ = rect
            accent = page.accent
            self.box(x, y, w, self.h, WHITE, ROCK, .8, role="frame")
            self.box(x, y, w, 43, PALE, NIL)
            self.box(x, y, 52, 43, accent, NIL)
            self.line([(x, y+43), (self.r, y+43)], ROCK, .82, role="frame")
            self.text(x+26, y+21.5, tag, 16.5, WHITE, bold=True)
            space = min(185, w*.32) if scale else 0
            self.text(x+67, y+21.5, title, size, INK, "start", True, w-83-space)
            if scale:
                self.text(self.r-13, y+21.5, scale, 12.6, accent, "end", True, space-16)
            if note:
                self.text(x+17, y+62, note, 10.8, MUTED, "start", False, w-34)

    def stroke(self, stroke, width, dash=None, role=None):
        return attrs(stroke=stroke, stroke_width=width if stroke != NIL else None,
                     stroke_dasharray=dash, data_check=(role or self.role) if stroke != NIL else None)

    def addlines(self, points, weight):
        for a, b in edges(points):
            self.u.segment(a, b, weight)

    def box(self, x, y, w, h, fill=NIL, stroke=INK, sw=1, dash=None, role=None):
        need(min(w, h) > 0, "BOX", (self.tag, x, y, w, h))
        self.geom.append(f'<rect {attrs(x=x,y=y,width=w,height=h,fill=fill)} {self.stroke(stroke,sw,dash,role)}/>')
        if stroke != NIL:
            pts = rectpts((x, y, x+w, y+h))
            self.addlines(pts+pts[:1], sw)

    def rectbox(self, rect, *a, **kw):
        self.box(*rect[:2], *shape_rect(rect), *a, **kw)

    def poly(self, pts, fill=NIL, stroke=INK, sw=1, dash=None, role=None, closed=True):
        if len(pts) < 2:
            return
        tag = "polygon" if closed else "polyline"
        coords = " ".join(f"{f(p[0])},{f(p[1])}" for p in pts)
        self.geom.append(f'<{tag} points="{coords}" fill="{fill}" {self.stroke(stroke,sw,dash,role)}/>')
        if stroke != NIL:
            self.addlines(pts+pts[:1] if closed else pts, sw)

    def line(self, pts, color=INK, sw=1., dash=None, role=None):
        self.poly(pts, NIL, color, sw, dash, role, False)

    def circle(self, x, y, r, fill=NIL, stroke=INK, sw=.8, role=None, dash=None):
        self.geom.append(f'<circle {attrs(cx=x,cy=y,r=r,fill=fill)} {self.stroke(stroke,sw,dash,role)}/>')
        if stroke != NIL:
            self.addlines(arc(x, y, r, 0, 2*pi, 32), sw+r*.01)

    def text(self, x, y, label, size=11., color=INK, align="middle", bold=False, maxw=None, family="ui"):
        v = str(label)
        need(v.strip(), "LABEL", (self.tag, v))
        factor = fontwidth(v)*(1.035 if bold else 1.)
        if maxw:
            size = min(size, maxw/factor)
        font = "SimSun,STSong,serif" if family == "serif" else "Microsoft YaHei,SimHei,sans-serif"
        self.labels.append(f'<text {attrs(x=x,y=y,font_size=size,font_weight=700 if bold else 400,fill=color,text_anchor=align,font_family=font)}>{esc(v)}</text>')
        width = factor*size
        left = x-(width if align == "end" else width*.5 if align == "middle" else 0)
        self.u.boxes.append((left-1, y-size*.83-1, left+width+1, y+size*.83+1))

    def tag_at(self, x, y, label, size=10, color=INK, bold=True, travel=45, leader=False,
               limit=None, minfont=None, priority=1):
        self.pending.append((priority, x, y, str(label), size, color, bold, travel, leader,
                             limit, minfont or size*.76))

    def place(self):
        for _, x, y, label, size, color, bold, travel, leader, limit, minfont in sorted(
                self.pending, key=lambda q: q[0]):
            ok = False
            for font in [size, (size+minfont)/2, minfont]:
                width = fontwidth(label)*font*(1.055 if bold else 1.)
                ht = font*1.68
                step = max(2., font*.42)
                for j in range(ceil(travel/step)+1):
                    d = step*j
                    n = 1 if j == 0 else max(12, 4*ceil(pi*d/step/2))
                    for i in range(n):
                        angle = -pi/2+2*pi*i/n
                        u, v = x+d*cos(angle), y+d*sin(angle)
                        rect = bbox(u, v, width+3.4, ht+3)
                        if not (inside(rect[:2], limit or self.bounds) and
                                inside(rect[2:], limit or self.bounds) and self.u.free(rect)):
                            continue
                        if leader and d > max(10, size*1.25):
                            dx = min(max(x, rect[0]-.75), rect[2]+.75)
                            dy = min(max(y, rect[1]-.75), rect[3]+.75)
                            if not self.u.leader((x, y), (dx, dy)):
                                continue
                            if dist((x, y), (dx, dy)) > .2:
                                self.line([(x, y), (dx, dy)], color, .65, role="leader")
                        self.text(u, v, label, font, color, "middle", bold)
                        ok = True
                        break
                    if ok:
                        break
                if ok:
                    break
            need(ok, "LETTERING", (self.page.num, self.tag, label, x, y, limit))

    def arrow(self, a, b, color=RED, size=5, shaft=False):
        x, y = unit(a, b)
        m, n = b[0]-x*size, b[1]-y*size
        if shaft:
            self.line([a, b], color, .85, role="leader")
        self.poly([b, (m+y*.46*size, n-x*.46*size), (m, n), (m-y*.46*size, n+x*.46*size)],
                  color, color, .42, role="arrow")

    def bar(self, x, y, scale, units=5, n=5, size=9):
        w = 1000*units/scale
        for i in range(n):
            self.box(x+w*i/n, y, w/n, 4.5, INK if i % 2 == 0 else WHITE, INK, .6, role="scale")
        self.text(x, y-10, "0", size)
        self.text(x+w, y-10, f"{f(units)} m", size, INK, "end")

    def north(self, x, y, size=1.):
        self.poly([(x, y-19*size), (x+9*size, y+12*size), (x, y+6*size), (x-9*size, y+12*size)],
                  WHITE, INK, .9, role="north")
        self.poly([(x, y-19*size), (x, y+6*size), (x-9*size, y+12*size)], INK, NIL)
        self.text(x, y-30*size, "北", size*11, INK, bold=True)

    def dim(self, a, b, baseline, label, vertical=False, ref=None, size=8.6, color=COPPER, shift=0):
        x, y = sorted((a, b))
        def p(t, v):
            return (v, t) if vertical else (t, v)
        self.line([p(x, baseline), p(y, baseline)], color, .65, role="dim")
        for t in (x, y):
            self.line([p(t, baseline-3.6), p(t, baseline+3.6)], color, .65, role="dim")
            self.line([p(t-2.3, baseline+2.3), p(t+2.3, baseline-2.3)], color, 1.1, role="dim")
            if ref is not None:
                self.line([p(t, baseline), p(t, ref)], color, .43, role="dim")
        if vertical:
            self.text(baseline-5, (x+y)/2+shift, label, min(size, (y-x)*.48), color, "end", True)
        else:
            self.text((x+y)/2+shift, baseline-size*.98-1.4, label, size, color, bold=True, maxw=y-x-6)

    def datum(self, x, y, z, side=1, size=9):
        self.poly([(x, y), (x-4, y-6), (x+4, y-6)], RED, NIL)
        self.line([(x, y-6), (x+side*41, y-6)], RED, .68, role="dim")
        self.text(x+side*5, y-6-size, z if isinstance(z, str) else f"{z:+.2f}", size, RED,
                  "start" if side == 1 else "end", True)

    def rows(self, x, y, w, entries, gap=24, font=11.2, keyw=95, accent=None):
        for i, (key, value) in enumerate(entries):
            yy = y+i*gap
            self.text(x, yy, key, font, accent or self.page.accent, "start", True, keyw-9)
            self.text(x+keyw, yy, value, font, INK, "start", False, w-keyw)
        return y+gap*len(entries)

    def table(self, x, y, widths, rows, rh=26, fs=10., color=None):
        w = sum(widths)
        for j, row in enumerate(rows):
            cy = y+rh*j
            if j == 0 or j % 2 == 0:
                self.box(x, cy, w, rh, (color or INK) if j == 0 else PALE, NIL)
            u = x
            for i, (v, width) in enumerate(zip(row, widths)):
                self.text(u+7, cy+rh/2, v, fs, WHITE if j == 0 else (self.page.accent if i == 0 else INK),
                          "start", not (i and j), width-12)
                u += width
        self.line([(x, y+len(rows)*rh), (x+w, y+len(rows)*rh)], ROCK, .6, role="table")

    def close(self):
        self.place()
        return "\n".join([f'<g id="P{self.page.num}-{self.tag}" data-panel="{vec(self.rect," ")}">',
                          *self.geom, *self.labels, "</g>"])


class Page:
    def __init__(self, model, num, width, height, topic, subtitle, foot):
        self.m, self.num = model, num
        self.w, self.h, self.panels = width, height, []
        self.accent = CODES[num-1]
        self.ident = f"TG-D-{num:03}"
        self.title = topic
        self.subtitle = subtitle
        self.objects = set()
        self.warnings = []
        x, w = 25, width-50
        p = Panel(self, "HEAD", (x, 18, w, 101))
        p.box(x, 18, w, 99, INK, NIL)
        p.box(x, 18, 98, 99, self.accent, NIL)
        p.box(x+9, 27, 80, 81, NIL, "#f1dea8", 1, role="frame")
        p.box(x+13, 31, 72, 73, NIL, "#f1dea8", .6, role="frame")
        p.text(x+49, 67, "阙御驿文"[num-1], 47, WHITE, bold=True, family="serif")
        p.text(x+132, 53, topic, 36, WHITE, "start", True, w*.55)
        p.text(x+134, 94, subtitle, 14.5, "#c9ddd7", "start", False, w*.62)
        p.text(x+w-30, 54, self.ident, 34, WHITE, "end", True)
        p.text(x+w-30, 92, "K8   /   天宫营造图册     ·     西北区     /     建筑施工     02", 14, "#f4dfa7", "end")
        p = Panel(self, "SIGN", (x, height-84, w, 66))
        p.box(x, height-84, w, 66, WHITE, ROCK, .9, role="frame")
        p.box(x, height-84, 12, 66, self.accent, NIL)
        p.text(x+31, height-62, foot, 13, INK, "start", True, w*.64)
        p.text(x+31, height-36, "定位与标高 m  /  构件与尺寸 mm  /  世界轴 +X 东、+Y 南、+Z 上  /  100% 输出按分图标尺量取",
               11.8, MUTED, "start")
        p.text(x+w-19, height-62, f"L_TG_XiBei    ·    {model.c.d['contract_version']}    /    {model.c.digest[:12]}",
               12, MUTED, "end")
        p.text(x+w-19, height-35, f"{width} × {height} mm      单件 {len(model.plates[num])}      图 {num} / 4",
               13, self.accent, "end", True)

    def panel(self, tag, rect, title, scale="", note=""):
        return Panel(self, tag, rect, title, scale, note)

    def xml(self):
        body = [p.close() for p in self.panels]
        data = dict(sheet=self.ident, source=self.m.c.digest, control=self.m.c.d["contract_version"],
                    layer=LV, units="mm", axes="+X east +Y south +Z up")
        if self.num == 1:
            data.update(interfaces_world_mm=self.m.c.seams, parcels_m=self.m.c.tiles,
                        setting_out=self.m.outlets, plan_origin_mm=self.origin, plan_scale=500,
                        routes_m={k: self.m.c.route(k) for k in self.m.c.alignments},
                        channels_m={k: self.m.c.wet(k) for k in self.m.c.runs},
                        landmark_cm={k: v["world_cm"] for k, v in self.m.c.land.items()})
        xml = "\n".join([
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w}mm" height="{self.h}mm" '
            f'viewBox="0 0 {self.w} {self.h}" role="img" aria-labelledby="title desc" lang="zh-CN">',
            f'<title id="title">{self.ident}  {esc(self.title)}</title>',
            f'<desc id="desc">{esc(self.subtitle)}。世界米制，构件毫米制。放大可读分图轴号与剖切。</desc>',
            f'<metadata>{esc(json.dumps(data,ensure_ascii=False,separators=(",",":")))}</metadata>',
            '<style>text{dominant-baseline:central}*{stroke-linejoin:round;stroke-linecap:round}</style>',
            f'<rect x="0" y="0" width="{self.w}" height="{self.h}" fill="{PAPER}"/>', *body, '</svg>\n'])
        root = ET.fromstring(xml)
        need(len(list(root.iter(NS+"text"))) >= 50, "TEXT_COUNT", self.ident)
        need(all(inside(p.rect[:2], (0, 0, self.w, self.h)) and
                 inside(p.rect[2:], (0, 0, self.w, self.h)) for p in self.panels), "SHEET", self.ident)
        need(all(not overlaps(a.rect, b.rect) for a, b in PAIRS(self.panels, 2)), "PANEL", self.ident)
        return xml


class Plan:
    """北向上，图中 1 m 实占 1000 / 分母 个纸面毫米。"""
    def __init__(self, p, scale, origin_x, origin_y, frame=None):
        self.p, self.s, self.scale = p, 1000/scale, scale
        self.ox, self.oy, self.frame = origin_x, origin_y, frame
        self.m, self.c = p.page.m, p.page.m.c
        self.base = self.c.ref(frame) if frame else (0, 0, 0)

    def at(self, q):
        return self.ox+q[0]*self.s, self.oy+q[1]*self.s

    def x(self, x):
        return self.ox+x*self.s

    def y(self, y):
        return self.oy+y*self.s

    def r(self, rect):
        return (*self.at(rect[:2]), *self.at(rect[2:]))

    def pt(self, k):
        q = self.c.ref(k)
        return q[0]-self.base[0], q[1]-self.base[1]

    def plot(self, key):
        return bbox(*self.pt(key), *self.c.land[key]["size_m"][:2])

    def poly(self, pts, *args, **kw):
        self.p.poly([self.at(q) for q in pts], *args, **kw)

    def line(self, pts, *args, **kw):
        self.p.line([self.at(q) for q in pts], *args, **kw)

    def box(self, rect, *args, **kw):
        self.p.rectbox(self.r(rect), *args, **kw)

    def dot(self, pos, radius, *args, **kw):
        self.p.circle(*self.at(pos), radius*self.s, *args, **kw)

    def tag(self, xy, label, size=10, color=INK, **kw):
        self.p.tag_at(*self.at(xy), label, size, color, **kw)

    def roomtag(self, rect, label, size=12, color=INK, **kw):
        self.p.tag_at(*self.at(midrect(rect)), label, size, color, travel=max(shape_rect(rect))*self.s*.53,
                      limit=self.r(rect), **kw)

    def grid(self, xs, ys, rect, color=GRID, sw=.55):
        l, t, r, b = rect
        for x in xs:
            self.line([(x, t), (x, b)], color, sw, "9 4 1 4", "axis")
        for y in ys:
            self.line([(l, y), (r, y)], color, sw, "9 4 1 4", "axis")

    def axes(self, xs, ys, full=True, fs=9, off=0, xlabels=None, ylabels=None, leftoff=0,
             total_shift=0, first_shift=0):
        p = self.p
        x1, x2 = self.x(xs[0]), self.x(xs[-1])
        y1, y2 = self.y(ys[0]), self.y(ys[-1])
        if full:
            self.grid(xs, ys, (xs[0], ys[0], xs[-1], ys[-1]), "#b9bfb3", .5)
        for i, u in enumerate(xs):
            x = self.x(u)
            a = y1-23-off
            p.line([(x, a+10), (x, y1)], CLAY, .6, "7 4 1 4", "axis")
            p.circle(x, a, 10, WHITE, RED, .85, "axis")
            p.text(x, a, xlabels[i] if xlabels else str(i+1), fs, RED, bold=True)
        for j, v in enumerate(ys):
            y = self.y(v)
            a = x1-23-off-leftoff
            p.line([(a+10, y), (x1, y)], CLAY, .6, "7 4 1 4", "axis")
            p.circle(a, y, 10, WHITE, RED, .85, "axis")
            p.text(a, y, ylabels[j] if ylabels else chr(65+j), fs, RED, bold=True)
        for a, b in edges(xs):
            p.dim(self.x(a), self.x(b), y2+28+off, str(round((b-a)*1000)), ref=y2+off+2, size=fs,
                  shift=first_shift if a == xs[0] else 0)
        for a, b in edges(ys):
            p.dim(self.y(a), self.y(b), x2+48+off, str(round((b-a)*1000)), True, x2+off+2, fs)
        p.dim(x1, x2, y2+54+off, f"{round((xs[-1]-xs[0])*1000)}", ref=y2+28+off, size=fs+1, shift=total_shift)
        # 总进深标在右侧独立尺寸带。
        p.dim(y1, y2, x2+106+off, f"{round((ys[-1]-ys[0])*1000)}", True, x2+48+off, fs+1)

    def section(self, a, b, name):
        p = self.p
        x, y = self.at(a)
        u, v = self.at(b)
        for sign, (i, j) in enumerate(((x, y), (u, v))):
            direction = 1 if sign == 0 else -1
            dx, dy = unit((x, y), (u, v))
            p.line([(i, j), (i+dx*direction*16, j+dy*direction*16)], RED, 2, role="section")
            p.arrow((i+dy*14, j-dx*14), (i, j), RED, 6, True)
            p.tag_at(i-dx*direction*12, j-dy*direction*12, name, 10, RED, travel=23, priority=0)

    def band(self, path, width, fill=SAND, edge=COPPER, sw=.9, arrows=False, dash=None, role="road"):
        # 无封堵的宽度带。两侧轮廓在折角取交点。
        pts = [tuple(q[:2]) for q in path]
        sides = ruled(pts, width/2)
        self.poly(sides[0]+list(reversed(sides[1])), fill, NIL)
        if edge != NIL:
            for side in sides:
                self.line(side, edge, sw, dash, role)
        if arrows:
            for a, b in edges(pts):
                if dist(a, b)*self.s > 24:
                    self.p.arrow(self.at(a), self.at(mix(a, b, .64)), edge, min(7, width*self.s*.85))

    def trace(self, path, color, sw=1.7, dash=None, repeat=1):
        self.line(path, color, sw, dash, "route")
        for a, b in edges(path):
            if dist(a, b)*self.s > 22:
                for i in range(repeat):
                    self.p.arrow(self.at(a), self.at(mix(a, b, (i+.58)/repeat)), color, max(5, 3.5*sw))

    def sweep(self, run, fill, color, spacing=16, show=True, sw=1.25):
        # 每段分别描出外侧角点与内侧轴边。每个采样子弧使用相邻车身凸包填色，
        # 放大至 1:50 时也能读出内轮差。净距仍按全部姿态和速度界，不按显示抽稀。
        for poses, r, loss in run.parts:
            if not r:
                a, b = poses[0], poses[-1]
                p, q = hull(a, run.body), hull(b, run.body)
                path = [p[0], q[1], q[2], p[3]]
                self.poly(path, fill, NIL)
                continue
            selected = poses[:-1:4]+[poses[-1]]
            # 弧内缘是向心侧轴点。外缘先后由前后角点控制。
            for a, b in edges(selected):
                self.poly(convex(hull(a, run.body)+hull(b, run.body)), fill, NIL)
        for poses, r, loss in run.parts:
            for sign in (-1, 1):
                pts = []
                for x, y, angle in poses[:-1:5]+[poses[-1]]:
                    m = run.body[2]*sign
                    h = run.body[1] if r*sign < 0 else 0
                    pts.append((x+h*cos(angle)-m*sin(angle), y+h*sin(angle)+m*cos(angle)))
                self.line(pts, color, .72, "4 2", "sweep")
        self.line(run.points(spacing), color, sw, "8 3 2 3", "route")
        for poses, r, loss in run.parts:
            p = poses[len(poses)//2]
            v = cos(p[2]), sin(p[2])
            self.p.arrow(self.at(p), self.at(plus(p, v)), color, 6)
        if show:
            for pose in (run.start, run.end):
                self.poly(hull(pose, run.body), NIL, color, 1.2, role="sweep")

    def place_items(self, index, parents=None, types=None, area=None, skip=(), labels=False):
        def keep(row):
            if parents and row["building"] not in parents:
                return False
            if types and row["id"].split("-")[2] not in types:
                return False
            if self.m.shapes[row["id"]] in skip:
                return False
            return area is None or all(inside(q, area) for q in footprint(row, self.base))
        layers = {"floor": 0, "deck": 0, "roof": 1, "pad": 2, "pen": 3, "base": 4,
                  "wall": 4, "mass": 5, "door": 6, "lintel": 6, "post": 8, "box": 9}
        active = [o for o in self.m.plates[index] if keep(o)]
        visible = {o["id"] for o in active}
        for o in sorted(active, key=lambda o: layers.get(self.m.shapes[o["id"]], 7)):
            self.item(o)
        for frame, kind, axis, line, u, width, swing, leaves in self.m.doors:
            if leaves[0]["id"] not in visible:
                continue
            half = width/2+.06
            for sign in (-1, 1):
                pts = []
                for j in range(17):
                    t = j*pi/32
                    a = u+sign*half*(1-cos(t))
                    b = line+swing*half*sin(t)
                    pt = self.c.shift(frame, (a, b) if axis == "x" else (b, a))
                    pts.append((pt[0]-self.base[0], pt[1]-self.base[1]))
                self.line(pts, RED, .72, "3 2", "door")
        if labels:
            for o in active:
                if self.m.shapes[o["id"]] in ("table", "stove"):
                    center = midrect(bound(footprint(o, self.base)))
                    self.tag(center, o["name"], 8.1, INK, travel=58, leader=True, priority=4)
        return active

    def item(self, o):
        ident = o["id"]
        sym = self.m.shapes[ident]
        poly = footprint(o, self.base)
        l, t, r, b = bound(poly)
        x, y = (l+r)/2, (t+b)/2
        p = self.p
        p.page.objects.add(ident)
        p.geom.append(f'<g data-object="{ident}"><title>{ident}  {esc(o["name"])}  '
                      f'{vec(o["size_mm"]," × ")} mm  ·  Z{f(o["world_cm"][2]/100)} m</title>')
        sw = min(1.3, max(.55, self.s*.07))
        if sym in ("floor", "deck", "joint"):
            self.poly(poly, "#f8f3e4", "#93a099", sw*.8)
        elif sym == "pipe":
            self.line([mix(poly[0], poly[3], .5), mix(poly[1], poly[2], .5)],
                      TEAL, .16*self.s, "4 3", "pipe")
        elif sym == "pad":
            self.poly(poly, "#faf1d1", COPPER, sw, "5 2", "stall")
        elif sym == "roof":
            self.poly(poly, NIL, "#8b947d", sw*.66, "6 3", "projection")
        elif sym == "wall":
            self.poly(poly, INK, INK, .8)
        elif sym == "pen":
            tag = ident.split("-")[2]
            if tag == "PEN":
                info = self.m.h.pens[int(ident.split("-")[3])-1]
                opening, north = info[-1], info[-2] == "N"
            else:
                opening, north = 3.6, False
            fy, by = (t, b) if north else (b, t)
            self.poly(poly, "#fcf1da" if not north else "#faf3df", NIL)
            self.line([(x-opening/2, fy), (l, fy), (l, by), (r, by), (r, fy), (x+opening/2, fy)],
                      INK, max(1.3, .12*self.s), role="building")
            self.line([(x-opening/2, fy), (x+opening/2, fy)], CLAY, .75, "4 2", "door")
        elif sym in ("base", "mass"):
            self.poly(poly, STONEF, INK, sw)
            if min(r-l, b-t)*self.s > 20:
                self.box(expand((l, t, r, b), -.16), NIL, ROCK, .64)
        elif sym in ("door", "screen"):
            self.poly(poly, CLAY if sym == "door" else VIOLET, RED, sw*.8, role="door")
        elif sym == "lintel":
            self.poly(poly, NIL, RED, .55, "3 2", role="door")
        elif sym in ("post", "round", "lamp", "basin"):
            radius = min(r-l, b-t)/2
            color = BLUE if sym == "basin" else RED if sym in ("post", "lamp") else COPPER
            self.dot((x, y), radius, STONEF if sym == "basin" else RED if sym == "post" else SAND,
                     color, sw*.9)
            if sym == "basin":
                radius -= .8 if "净水" in o["name"] else .4
                self.dot((x, y), radius, "#e7c8ad" if "蓄" not in o["name"] else WATERF,
                         CLAY if "蓄" not in o["name"] else BLUE, sw)
            elif radius*self.s > 6:
                self.dot((x, y), radius*.7, NIL, color, .68)
        elif sym == "steps":
            self.poly(poly, STONEF, ROCK, sw)
            for i in range(1, 8):
                self.line([(l, t+(b-t)*i/8), (r, t+(b-t)*i/8)], ROCK, .58)
        elif sym == "car":
            self.car((x-cos(radians(o["yaw_deg"])), y, radians(o["yaw_deg"])), RED)
        elif sym == "stairs":
            self.poly(poly, SAND, COPPER, .7)
            for i in range(1, 10):
                self.line([mix(poly[0], poly[1], i/10), mix(poly[3], poly[2], i/10)], COPPER, .46)
        elif sym == "trough":
            self.poly(poly, WATERF if "TAP" in ident else SAND, BLUE if "TAP" in ident else COPPER, sw)
            if self.s > 9:
                self.box(expand((l, t, r, b), -.115), NIL, MUTED, .46)
        else:
            fill = {"rack": "#cabea4", "bed": "#e9e5d2", "stove": STONEF,
                    "rail": "#b4905a", "grate": STONEF, "box": SAND}.get(sym, "#e8c388")
            color = INK if sym == "grate" else COPPER
            self.poly(poly, fill, color, sw, role="fixture")
            if sym == "bed":
                self.box((l+.1, t+.12, r-.1, t+.32*(b-t)), WHITE, COPPER, .5)
            if sym == "stove":
                self.dot((x, y), .75, WHITE, ROCK, sw)
                self.dot((x, y), .5, INK, ROCK, .5)
            if sym in ("rack", "grate"):
                horiz = (r-l) >= (b-t)
                for i in range(1, 6):
                    a, k = l+(r-l)*i/6, t+(b-t)*i/6
                    self.line([(a, t), (a, b)] if horiz else [(l, k), (r, k)], color, .55, role="fixture")
            if sym == "table" and self.s >= 10:
                for u in (l+.18, r-.18):
                    for v in (t+.16, b-.16):
                        self.dot((u, v), .075, COPPER, NIL)
        p.geom.append("</g>")

    def car(self, pose, color, fill="#fbf3de"):
        x, y, a = pose
        c, s = cos(a), sin(a)
        def rot(u, v):
            return x+u*c-v*s, y+u*s+v*c
        self.poly(hull(pose, self.m.y.body), fill, color, 1.45, role="sweep")
        self.poly([rot(u, v) for u, v in rectpts((-3.2, -1.2, 1.0, 1.2))], SAND, color, .95)
        for v in (-1.36, 1.36):
            self.line([rot(-1.3, v), rot(1.3, v)], INK, 2.5, role="sweep")
            self.line([rot(.9, v*.6), rot(5, v*.6)], color, .8, role="sweep")
        self.line([rot(0, -1.6), rot(0, 1.6)], INK, .8, role="sweep")
        self.p.arrow(self.at(rot(2, 0)), self.at(rot(4.8, 0)), color, min(9, self.s*.8), True)


def convex(points):
    def chain(seq):
        out = []
        for p in seq:
            while len(out) >= 2:
                a, b = out[-2:]
                if (b[0]-a[0])*(p[1]-a[1]) > (p[0]-a[0])*(b[1]-a[1])+EPS:
                    break
                out.pop()
            out.append(p)
        return out
    pts = sorted(set(points))
    return chain(pts)[:-1]+chain(reversed(pts))[:-1]


def ruled(points, half):
    pts = [points[0]]
    for p in points[1:]:
        if dist(p, pts[-1]) > EPS:
            pts.append(p)
    offsets = [perp(a, b, half) for a, b in edges(pts)]
    normals = [offsets[0]]
    for a, b in edges(offsets):
        u, v = a[0]+b[0], a[1]+b[1]
        m = (u*u+v*v)/(2*half**2)
        normals.append((u/m, v/m) if m > .01 else b)
    normals.append(offsets[-1])
    return tuple([(p[0]+sign*v[0], p[1]+sign*v[1]) for p, v in zip(pts, normals)] for sign in (-1, 1))


# ---------- 立面、剖面、控制线与节点大样 ----------

def timber(p, x, floor_y, scale, axes, height=4.8, ridge=9.6, over=1.5, level=0, cut=False,
           openings=(), col=.5, show_dims=True, mode="hall", girder=0., call=True,
           opening_height=3.6, stall_h=2.2, facing="S", columns=None, long_cut=False,
           floor_size=None, post_base=.86):
    """axes 按实长，x 在第一轴。坡檐按廊深出挑，剖切面画柱础、穿枋及分层举折。"""
    s = 1000/scale
    l, r = axes[0], axes[-1]
    span = r-l
    left, right = x, x+span*s
    base, beam, top = floor_y, floor_y-height*s, floor_y-ridge*s
    ghost = "#dfd8c5"
    a, b = left-over*s, right+over*s
    floor_span, floor_h = floor_size or (span+.42, .32)
    sill = (left+right-floor_span*s)/2
    p.box(sill, base, floor_span*s, floor_h*s, STONEF, INK, 1.15)
    foundation = (floor_h+.24)*s
    p.box(sill-3, base+floor_h*s, floor_span*s+6, .24*s, ghost, ROCK, .7)
    p.line([(a-14, base+foundation), (b+14, base+foundation)], INK, 1.3, role="section")
    for i in range(int((b-a)/9)):
        x0 = a+i*9
        p.line([(x0, base+foundation), (x0-4, base+foundation+5)], GRID, .55, role="section")
    xs = [left+(u-l)*s for u in axes]
    posts = xs[:] if columns is None else [left+(u-l)*s for u in columns]
    if mode == "stable":
        posts = []
        if cut:
            # 房前的口柱是立面投影，背墙为实板。剖切通过开口轴，只有前端有柱。
            back = right-.12*s if facing == "N" else left
            posts = [left if facing == "N" else right]
            p.box(back, base-stall_h*s, .12*s, stall_h*s, INK, INK, .72)
    if not cut:
        for i, (u, v) in enumerate(edges(xs)):
            gap = v-u
            if mode == "stable":
                # 栏间尺寸给分格。两口柱的内缘决定真净宽，柱础不伸进口内。
                mouth = openings[i]*s
                cx = (u+v)/2
                posts.extend((cx-mouth/2-col*s/2, cx+mouth/2+col*s/2))
                for u1, u2 in ((u, cx-mouth/2), (cx+mouth/2, v)):
                    p.box(u1, base-stall_h*s, u2-u1, stall_h*s, "#ecddc1", COPPER, .82)
                    for k in range(1, 5):
                        xx = u1+(u2-u1)*k/5
                        p.line([(xx, base-stall_h*s), (xx, base)], COPPER, .47)
                p.line([(cx-mouth/2, base-.1*s), (cx+mouth/2, base-.1*s)], TEAL, .7, "3 2")
            elif i not in openings:
                if gap > 0:
                    p.box(u, beam, gap, base-beam, "#efe5d2", ROCK, .8)
                    p.box(u+.13*gap, beam+.14*(base-beam), gap*.74, (base-beam)*.60,
                          "#e2ebe0", COPPER, .95)
                    for k in range(1, 7):
                        xx = u+gap*(.13+.74*k/7)
                        p.line([(xx, beam+.14*(base-beam)), (xx, beam+.74*(base-beam))], COPPER, .55)
                    for yy in (.25, .62):
                        p.line([(u+.13*gap, beam+yy*(base-beam)), (v-.13*gap, beam+yy*(base-beam))],
                               COPPER, .55)
            elif openings[i]:
                net = openings[i]*s
                cx = (u+v)/2
                for x1, x2 in ((u, cx-net/2), (cx+net/2, v)):
                    if x2 > x1:
                        p.box(x1, beam, x2-x1, base-beam, "#dac2a1", RED, .8)
                doorhead = base-min(opening_height, height)*s
                p.box(cx-net/2, beam, net, doorhead-beam, LAC_COLOR, RED, .8)
                p.line([(cx-net/2, doorhead), (cx+net/2, doorhead)], INK, .9)
    for xx in posts:
        if mode != "stable":
            p.box(xx-post_base*s/2, base-.22*s, post_base*s, .22*s, STONEF, INK, .85)
        p.box(xx-col*s/2, beam, col*s, (height-(0 if mode == "stable" else .22))*s,
              INK if cut and mode != "stable" else "#954a34", INK, 1)
        for step in range(3):
            w = (.81+.38*step)*s
            p.box(xx-w/2, beam-(step+1)*.18*s, w, .18*s, CLAY if not cut else INK, INK, .58)
    p.box(left-.9*s, beam-.84*s, right-left+1.8*s, .30*s, "#794432", INK, .85)
    p.box(a, beam-1.04*s, b-a, .2*s, COPPER, INK, .85)
    # 檐口下沿的水平标高保留，折线轮廓与屋脊均在计算外廓以内。
    eave = beam-1.04*s
    peak = top+.25*s
    dx = b-a
    inset = dx*(.46 if cut and not long_cut else .16)
    if mode == "stable":
        inset = dx*(.49 if cut else .08)
    contour = [(a, eave-.42*s), (a+.18*inset, eave-.24*s), (a+.62*inset, eave-.34*(eave-peak)),
               (a+inset, peak), (b-inset, peak), (b-.62*inset, eave-.34*(eave-peak)),
               (b-.18*inset, eave-.24*s), (b, eave-.42*s)]
    p.poly(contour+[(b, eave), (a, eave)], "#f5e4c6" if cut else "#7f9992", INK, 1.3, role="section")
    if cut:
        middle = (a+b)/2
        for n in (() if long_cut else (1, 2)):
            v = eave-(eave-peak)*n/3
            w = dx*(.5 if n == 1 else .24)
            p.box(middle-w/2, v, w, .18*s, COPPER, INK, .7)
            for sign in (-1, 1):
                p.line([(middle+sign*w*.35, v+.18*s), (middle+sign*w*.35, v+(eave-peak)/3)], INK, 2.2)
        if long_cut:
            for q in (.3, .68):
                h = eave-q*(eave-peak)
                u = a+inset*(.38+.62*q)
                v = b-inset*(.38+.62*q)
                p.box(u, h, v-u, .18*s, COPPER, INK, .64)
            for xx in xs[1:-1]:
                if a+inset <= xx <= b-inset:
                    p.line([(xx, peak), (xx, eave)], INK, 1.6)
            p.line([(a, eave), (a+inset, peak), (b-inset, peak), (b, eave)], INK, 1.6)
        else:
            p.line([(middle, peak), (middle, eave)], INK, 2)
            p.line([(a, eave-.2*s), (middle, peak), (b, eave-.2*s)], INK, 1.6)
        if mode == "stable":
            post = stall_h < 2.2
            fw, dep, high = (.7, 1, .85) if post else (.66, .55, .78)
            sign = -1 if facing == "N" else 1
            start = (left if sign > 0 else right)+sign*dep*s
            p.box(start-fw*s/2, base-high*s, fw*s, high*s, SAND, COPPER, .9)
            horse_elevation(p, (left+right)/2+sign*.3*s, base, s, facing=sign)
        p.line([(a, beam+.2*s), (b, beam+.2*s)], RED, .72, "5 3", "cut")
    else:
        for i in range(1, 4):
            q = [mix((u, eave), (u, v), i/4) for u, v in contour]
            p.line(q, "#cfdfd7", .54)
        n = max(4, round((dx-2*inset)/6))
        for i in range(n+1):
            xx = a+inset+(dx-2*inset)*i/n
            p.line([(xx, peak), (xx, eave)], "#476a66", .55)
    if mode in ("double", "central"):
        # 重檐上层坐于下层短柱，屋脊与下檐仍取同一控制外廓。
        low = beam-3.35*s
        plate = min(2.6*s, dx*.075)
        p.box(a+plate, low, dx-2*plate, .2*s, INK, INK, .8)
        for xx in xs[1:-1]:
            if a+plate < xx < b-plate:
                p.box(xx-.16*s, low+.2*s, .32*s, .86*s, RED, INK, .82)
        if mode == "double":
            profile_pts = [(a+plate, low-.24*s), (a+inset-.9*s, low-.36*s),
                           (a+inset, peak), (b-inset, peak), (b-inset+.9*s, low-.36*s), (b-plate, low-.24*s)]
            p.poly(profile_pts+[(b-plate, low), (a+plate, low)], "#607f77", INK, 1.15)
            for j in range(n+1):
                xx = a+inset+(dx-2*inset)*j/n
                p.line([(xx, peak), (xx, low)], "#3e635f", .55)
            p.line([(a, eave-.3*s), (a+inset, low+1.1*s), (b-inset, low+1.1*s), (b, eave-.3*s)], INK, .86)
    p.box(a+inset-.62*s, top, dx-2*inset+1.24*s, .24*s, INK, INK, .55)
    if show_dims:
        for u, v in edges(xs):
            p.dim(u, v, base+foundation+27, str(round((v-u)/s*1000)), ref=base+foundation+7, size=8.2)
        if len(xs) > 2:
            p.dim(left, right, base+foundation+52, str(round(span*1000)), ref=base+foundation+27, size=9.5)
        p.dim(beam, base, a-12, str(round(height*1000)), True, a-2, 8.4)
        p.dim(top, base, a-56, str(round(ridge*1000)), True, None, 8.4)
    if call:
        p.datum(b+8, base, level)
        p.datum(b+8, beam, level+height)
        p.datum(b+8, top, level+ridge)
    return a, top, b, base


LAC_COLOR = "#935439"


def room_section(p, x, base, kind, axis, cutline, axes, towards=-1, scale=80,
                 room=None, dims=True, call=True, want=()):
    """直接剖清册实体。axis 指纸面横向的局部轴。深色实切，浅色为视线向内的陈设投影。"""
    m = p.page.m
    frame, _, name, b, z, net, ridge, over = next(
        v for v in m.rooms if v[1] == kind and (room is None or room == v[2]))
    a = 0 if axis == "x" else 1
    k = 1-a
    s = 1000/scale
    need(b[k] < cutline < b[k+2] and (kind == "WEN" or (b[a], b[a+2]) == (axes[0], axes[-1])),
         "SECTION_AXIS", (kind, axes, cutline))
    fwidth = (57 if a == 0 else 24, 1) if kind == "WEN" else None
    result = timber(p, x, base, scale, axes, net, ridge, 2 if kind == "WEN" else over,
                    z, True, columns=(), mode="central" if kind == "WEN" else "slice",
                    show_dims=dims, long_cut=(a == 0), call=call, floor_size=fwidth)
    def extent(t):
        return x+(t-axes[0])*s
    blocks = []
    selected = set()
    skip = {"floor", "roof", "steps", "stairs", "joint"}
    for o, rect, sym in objects_in(m, p.page.num, frame, skip):
        if o["id"].split("-")[2] != kind or (kind != "WEN" and not inside(midrect(rect), expand(b, .01))):
            continue
        near = rect[k] <= cutline <= rect[k+2]
        depth = (midrect(rect)[k]-cutline)*towards
        if not near and (depth < 0 or sym in ("wall", "lintel", "door")):
            continue
        if near:
            selected.add(o["name"])
        y = base-(o["world_cm"][2]/100-z)*s
        w, h = (rect[a+2]-rect[a])*s, o["size_mm"][2]/scale
        blocks.append((near, -depth, o["id"], o["name"], sym, extent(rect[a]), y-h, w, h))
    need(all(any(t in n for n in selected) for t in want), "MISSED_SECTION", (kind, cutline, selected, want))
    p.geom.append(f'<g data-cut="{esc(name)}" data-fixed="{"v" if k else "u"}={cutline}" data-scale="{scale}">')
    for near, depth, ident, title, typ, left, top, w, h in sorted(blocks):
        edge, sw = (INK, 1.04) if near else ("#938877", .64)
        shade = {"wall": INK, "base": STONEF, "post": LAC_COLOR, "door": RED, "lintel": INK,
                 "bed": LILAC, "screen": VIOLET, "round": TEAL, "box": COPPER, "rack": SAND,
                 "table": CLAY}.get(typ, STONEF) if near else "#eee7d8"
        p.geom.append(f'<g data-projection="{ident}"><title>{esc(title)} / {"剖切" if near else "投影"}</title>')
        if typ in ("table", "bed"):
            height = h*(.28 if typ == "table" else .52)
            p.box(left, top, w, height, shade, edge, sw)
            for ratio in (.1, .9):
                p.box(left+w*ratio-.072*s, top+height, .144*s, h-height, shade, edge, sw*.75)
        else:
            p.box(left, top, w, h, shade, edge, sw)
            if typ == "rack":
                for j in range(1, 6):
                    p.line([(left, top+h*j/6), (left+w, top+h*j/6)], edge, sw*.7)
            elif typ == "post":
                for j in range(3):
                    dx = (.43+.15*j)*s
                    mid = left+w/2
                    p.box(mid-dx, top-(j+1)*.18*s, dx*2, .18*s, shade, edge, sw*.7)
        p.geom.append("</g>")
    p.geom.append("</g>")
    return result


def horse_elevation(p, x, y, s, color=COPPER, facing=1):
    pts = [(-1.46, -1.38), (-1.24, -1.56), (.45, -1.58), (.88, -2.20), (1.03, -2.46),
           (1.13, -2.23), (1.58, -1.94), (1.49, -1.76), (1.17, -1.81), (.95, -1.18),
           (.77, -.87), (.88, 0), (.72, 0), (.48, -.86), (.28, -.84), (.07, -.15),
           (-.06, -.10), (.06, -.94), (-.78, -.93), (-1.17, -.53), (-1.06, 0), (-1.24, 0),
           (-1.41, -.62), (-1.2, -.93), (-1.29, -1.16), (-1.66, -.55)]
    p.poly([(x+facing*u*s, y+v*s) for u, v in pts], color, INK, .49, role="figure")


def section_ground(p, x, y, w, depth=15):
    p.box(x, y, w, depth, "#e9e8d9", NIL)
    p.line([(x, y), (x+w, y)], INK, 1.3, role="section")
    for i in range(1, int(w/9)):
        p.line([(x+9*i, y), (x+9*i-6, y+min(8, depth))], "#a9ada0", .6, role="section")


def profile(p, rect, pts, labels, color=TEAL, high=None, bed=None, fs=9, unit="m",
            zmin=None, zmax=None, station=True):
    """横轴为折线累计平距，纵轴为世界高程。标出轮廓上下限及每一处坡折。"""
    x, y, w, h = rect
    s0 = [0]
    for a, b in edges(pts):
        s0.append(s0[-1]+dist(a, b))
    z = [q[2] for q in pts]
    low = float(floor(min(bed or z)-.2)) if zmin is None else zmin
    upper = float(ceil(max(high or z)+.2)) if zmax is None else zmax
    px = lambda d: x+w*d/s0[-1]
    py = lambda v: y+h*(upper-v)/(upper-low)
    for i in range(3):
        mark = low+(upper-low)*i/2
        p.line([(x, py(mark)), (x+w, py(mark))], GRID, .54, "4 4", "grid")
        p.text(x-8, py(mark), f"{mark:+g}", fs*.9, MUTED, "end")
    seq = [(px(d), py(v)) for d, v in zip(s0, z)]
    if bed:
        lower = [(px(d), py(v)) for d, v in zip(s0, bed)]
        p.poly(seq+list(reversed(lower)), WATERF if color != RED else "#f6d5bf", NIL)
        p.line(lower, ROCK, .9, role="bed")
    if high:
        p.line([(px(d), py(v)) for d, v in zip(s0, high)], RED if color != RED else COPPER,
               .9, "5 3", "flood")
    p.line(seq, color, 1.6, role="section")
    p.line([(x, y), (x, y+h), (x+w, y+h)], INK, .84, role="axis")
    for i, (d, point, label) in enumerate(zip(s0, seq, labels)):
        a, b = point
        if len(seq) > 16 and not label:
            continue
        p.line([(a, b), (a, y+h)], GRID, .64, "3 3", "axis")
        p.circle(a, b, 2.1, WHITE, color, .8, "node")
        if label:
            p.tag_at(a, b-12, f"{label} {z[i]:+.2f}", fs, color, travel=min(87, w*.27), leader=True,
                     limit=(x-12, y-23, x+w+16, y+h+2), minfont=fs*.8)
    if station:
        p.text(x, y+h+15, "0", fs, MUTED)
        p.text(x+w/2, y+h+15, f"累计平距  {s0[-1]:.3f} {unit}", fs, MUTED)
        p.text(x+w, y+h+15, f"{s0[-1]:.2f}", fs, MUTED, "end")
    return s0[-1]


def object_view(p, x, baseline, scale, dims, label, typ, color=COPPER):
    """正投影及侧投影，横向标出宽、实深，左给净高。"""
    a, b, h = (v/scale for v in dims)
    gap = 46
    t = baseline-h
    p.text(x, t-28, label, 11.6, color, "start", True)
    for u, w in [(x, a), (x+a+gap, b)]:
        p.line([(u-7, baseline), (u+w+7, baseline)], INK, .9, role="section")
        if typ == "rack":
            p.box(u, t, w, h, SAND, INK, .88)
            for j in range(1, 6):
                y = baseline-h*j/6
                p.line([(u, y), (u+w, y)], COPPER, 1.1)
            if u == x:
                for i in (1, 2, 3):
                    p.line([(u+w*i/4, t), (u+w*i/4, baseline)], COPPER, .8)
        elif typ == "seat":
            p.box(u, t, w, h, LILAC, VIOLET, 1.5)
            p.box(u-.04*w, baseline-h*.1, w*1.08, h*.1, STONEF, INK, 1.)
            if w > 30:
                for j in range(6):
                    i = u+w*(.2+.12*j)
                    p.line([(i, t+.2*h), (i, t+.76*h)], VIOLET, .95, "2 2")
        else:
            p.box(u, t, w, h*.18, SAND, INK, .94)
            p.box(u+w*.06, t+h*.18, w*.88, h*.15, CLAY, INK, .65)
            for frac in (.1, .9):
                p.box(u+frac*w-2.5, t+h*.33, 5, h*.67, COPPER, INK, .68)
        p.dim(u, u+w, baseline+25, str(round(w*scale)), ref=baseline+4)
    p.dim(t, baseline, x-9, str(dims[2]), True, x-3)


# ---------- TG-D-001 ----------

def site_map(p):
    m, c = p.page.m, p.page.m.c
    a = Plan(p, 500, p.x+93+2120, p.y+122+1800)
    p.page.origin = [a.ox, a.oy]
    for i, box in enumerate(c.tiles):
        a.box(box, ("#f3efe2", "#edf2e8", "#f5f2e6", "#eef3ed")[i], NIL)
        a.grid(range(ceil(box[0]/50)*50, box[2], 50), range(ceil(box[1]/50)*50, box[3], 50),
               box, "#bdcbc3", .45)
        a.box(box, NIL, TEAL, 1.25, "10 4", "parcel")
    for u in range(-1050, -279, 50):
        p.text(a.x(u), a.y(-900)-15, str(u), 9.6, MUTED)
    for v in range(-900, -339, 50):
        p.text(a.x(-280)+16, a.y(v), str(v), 9.8, MUTED, "start")
    p.north(a.x(-323), a.y(-858), 1.6)
    p.bar(a.x(-460), a.y(-831), 500, 50, 5, 10)
    a.box(c.box("D_FIELD"), MEADOW, MOSS, 1.2, "6 3", "field")
    a.box(c.box("D_TEST"), SAND, COPPER, .8, role="field")
    for k in LAND:
        if k in ("D_FIELD", "D_TEST", "D_STONE"):
            continue
        rect = c.box(k)
        style = c.land[k]["arch_style"]
        a.box(rect, "#f0d399" if style == "ROC" else "#d6e4da", INK, 1.15)
        if k in ("D_NE", "D_SW"):
            a.box(expand(rect, -3), NIL, COPPER, .85)
            a.dot(a.pt(k), 4.8, WHITE, COPPER, 1.1)
        if k in ("D_POST", "D_HOST"):
            a.box(expand(rect, -3), NIL, ROCK, .73)
    for k in ["GOLD", "WEST", "SHOULDER", "STABLE", "COACH", "CREEK", "POST"]:
        a.band(c.route(k), c.roads[k]["width_m"], "#ead4aa" if k != "CREEK" else SEAF,
               COPPER if k != "CREEK" else TEAL, .78, arrows=k != "POST")
    a.band(c.points(["I20", "I57"]), c.roads["ROCK"]["width_m"], "#e6d7ef", VIOLET, 1, True)
    for name, seq in c.runs.items():
        color = RED if name == "DIRTY" else TEAL if name == "GREEN" else BLUE
        pts = c.wet(name)
        width = {"IN": 9, "BROOK": 4, "CLEAN": 2, "MED": 1, "WASH": 1, "GREEN": 3, "DIRTY": 1.4}[name]
        a.band(pts, width, WATERF if color == BLUE else "#e8bc9e" if color == RED else SEAF,
               color, .78, True, "4 2" if name in ("MED", "WASH") else None, role="water")
    for k in ("DRINK", "STORE", "SAND", "TREAT"):
        a.dot(a.pt(k), c.n(k)/2, WATERF if k in ("DRINK", "STORE") else "#e8bc9e",
              BLUE if k in ("DRINK", "STORE") else RED, 1, "water")
    a.box(c.box("D_STONE"), NIL, INK, 1.4)
    a.band(c.route("GALLERY"), c.roads["GALLERY"]["width_m"], LILAC, VIOLET, 1.35, True)
    # 两条本地牵行线止于既有牧门和试场，不续至车道。
    for run, col in [(m.h.white, TEAL), (m.h.test, MOSS)]:
        a.line([c.shift("D_NG", pt[:2]) for pt in run.points(30)], col, 1.35, "5 2", "lead")
    for k in PORTS:
        x, y = c.ref(k)[:2]
        col = BLUE if k[0] == "H" else RED
        face = m.outlets[k]["center_and_corners_mm"]
        p.geom.append(f'<g data-interface="{k}"><title>{k} {esc(c.ports[k]["name"])}</title>')
        a.line([tuple(i/1000 for i in v[:2]) for v in face[1:3]], col, 2, role="face")
        p.box(a.x(x)-3.2, a.y(y)-3.2, 6.4, 6.4, WHITE, col, 1, role="face")
        p.geom.append("</g>")
        a.tag((x, y), k, 11, col, travel=83, leader=True, priority=0, minfont=9.5)
    for k in LAND:
        label = c.land[k]["name"]
        if k == "D_NG":
            label = "监北门"
        elif k == "D_SG":
            label = "监南门"
        a.tag(a.pt(k), label, 12.5, INK, travel=95, leader=True, minfont=9.5)
    for k, title, col in [("DRINK", "饮马塘 +13", BLUE), ("TREAT", "封闭净水塘", RED),
                          ("POST_CUL", "石涵", BLUE), ("STORE", "蓄水池", BLUE),
                          ("GREEN_SRC", "翠水独泉", TEAL), ("GAL_IN", "W2 引渠", BLUE)]:
        a.tag(a.pt(k), title, 11, col, travel=91, leader=True, priority=2)
    for xy, title, col in [((-1018, -844), "露天金阶", COPPER), ((-1014, -735), "西岔往娄宿", COPPER),
                           ((-970, -669), "西磴", COPPER), ((-689, -890), "W3 北渠", BLUE),
                           ((-793, -807), "桥下牧道", TEAL), ((-462, -552), "驿道南折", COPPER),
                           ((-390, -452), "架空阁道", VIOLET), ((-907, -810), "F 共线 30 m", VIOLET),
                           ((-1035, -835), "D 一区", TEAL), ((-392, -864), "D 二区", TEAL),
                           ((-378, -789), "D 三区", TEAL), ((-386, -541), "D 四区", TEAL)]:
        a.tag(xy, title, 10.6, col, travel=76, leader=True, priority=3)
    # 凹口内只放读图索引，不画 TG-E、TG-F 实体。
    p.text(a.x(-838), a.y(-867), "TG-F  ·  书库与工场", 14, VIOLET, bold=True)
    p.text(a.x(-838), a.y(-849), "I20 分车，I57 收弯后由 D 续驿道", 11.6, MUTED)
    p.text(a.x(-838), a.y(-834), "H08 主溪与 H11 北渠各自接入", 10.4, BLUE)
    x, y = a.x(-1049), a.y(-583)
    p.text(x, y, "读图索引", 21, INK, "start", True)
    p.line([(x, y+22), (x+997, y+22)], GRID, .85, role="frame")
    p.rows(x, y+57, 990, [
        ("用地", f"四块相接，共 {c.area:,} m²。网格 50 m，虚界只示施工分工，边线不砌墙。"),
        ("北口", "I18 上金阶抵 I39。往东由驿道入关，南行经 I40 西分 I19，续南往 I08。"),
        ("西溪", "H08 → 桥西孔 → 草场西岸 → 饮马塘 → H09。桃园西独涵由 E 续接。"),
        ("清渠", "H11 贴驿西墙北折，绕北墙，自驿传间石涵穿驿道。至监内低池分供三支。"),
        ("南坡", "I53 与 I07 之间 15 m 同高。坡上单车通行，持牌驶离，不在放车线上排队。"),
        ("阁道", "I05 接紫微西垣廊门，越 W2 再越驿道至 I06。北廊及监南车道上跨由 E 承接。"),
        ("东南", "文昌西接 I38，南门沿接路归 I02，下至三台道。H05 入引渠，H06 东北进宫。")],
        gap=33, font=13.1, keyw=102)
    x0 = x
    for i, (col, title) in enumerate([(COPPER, "车马道"), (TEAL, "牵行道"), (BLUE, "水带与湿口"),
                                      (RED, "封闭排沟"), (VIOLET, "架空与共线")]):
        u = x0+i*197
        p.line([(u, y+310), (u+43, y+310)], col, 3.6, role="legend")
        p.text(u+56, y+310, title, 12.4, col, "start", True)
    for i, title in enumerate(("002    御马监  /  双车与出栏", "003    天厩驿  /  传舍", "004    文昌宫  /  阁道")):
        p.text(x+338*i, y+368, title, 13, INK, "start", True, 315)
    p.text(x, y+425, "西南缺口由 TG-E 承接    ·    本图不铺设瑶池宫、蟠桃园或西磴下段", 12, MUTED, "start")
    p.dim(a.x(-1060), a.x(-280), p.b-26, "780 000  /  东西最大投影", size=10.8)


def bridge_detail(p):
    m, c = p.page.m, p.page.m.c
    spans = m.spans
    deck = c.box("D_STONE")
    x0, y0 = p.x+83, p.y+355
    s = 20
    X = lambda x: x0+(x-deck[0])*s
    Y = lambda z: y0+(19-z)*s
    p.text(x0, p.y+89, "A—A   南望北  /  西孔行水，东孔行马", 13, INK, "start", True)
    for name, box in spans.masonry.items():
        a, b = X(box[0]), X(box[2])
        p.box(a, Y(spans.soffit), b-a, Y(16.8)-Y(spans.soffit), STONEF, INK, 1.5)
        for v in range(1, 8):
            yy = Y(16.8+v)
            p.line([(a, yy), (b, yy)], ROCK, .62)
            xx = a+(b-a)*(.33 if v % 2 else .66)
            p.line([(xx, yy), (xx, yy+19.4)], ROCK, .57)
    p.box(x0, Y(26), 38*s, s*spans.bridge_t, STONEF, INK, 1.55)
    for k in range(1, 19):
        p.line([(x0+k*2*s, Y(26)), (x0+k*2*s, Y(spans.soffit))], ROCK, .55)
    p.line([(x0, Y(26)), (x0+760, Y(26))], COPPER, 2.4)
    p.line([(x0, Y(27.15)), (x0+760, Y(27.15))], ROCK, 1)
    for i in range(20):
        p.box(x0+2*s*i-1.75, Y(27.25), 3.5, 1.25*s, ROCK, INK, .6)
    wx, gx = c.ref("POST_BR")[0], c.ref("I37")[0]
    u, v = map(X, spans.wet_span)
    p.poly([(u, Y(20.5)), (X(wx-3.2), Y(20)), (X(wx-2.5), Y(17)),
            (X(wx+2.5), Y(17)), (X(wx+3.2), Y(20)), (v, Y(20.5)), (v, Y(16.8)), (u, Y(16.8))],
           "#e4e3d9", INK, 1)
    p.box(X(wx-2.5), Y(19), 5*s, 2*s, WATERF, BLUE, .72)
    p.line([(X(wx-2.8), Y(19.6)), (X(wx+2.8), Y(19.6))], RED, .9, "6 3", "flood")
    p.text(X(wx), Y(18.04), "W3   +19.00", 9.6, BLUE, bold=True)
    p.dim(Y(spans.soffit), Y(19.6), X(wx+.65), "5200", True, size=9.1)
    p.tag_at(X(wx-4.3), Y(22.3), "汛 +19.60", 10.2, BLUE)
    u, v = map(X, spans.dry_span)
    section_ground(p, u, Y(19), v-u, 2.2*s)
    p.box(X(gx-2), Y(24.5), 4*s, 5.5*s, NIL, TEAL, 1.1, "5 3", "clearance")
    horse_elevation(p, X(gx), Y(19), s)
    p.text(X(gx), Y(23.25), "I37", 11, TEAL, bold=True)
    p.dim(Y(spans.soffit), Y(19), X(gx+4.4), "5800", True, size=9.6)
    p.dim(X(gx-2), X(gx+2), Y(15.4), "4000", ref=Y(16.7), size=9.3)
    p.dim(X(wx-2.5), X(wx+2.5), Y(15.4), "5000", ref=Y(16.7), size=9.3)
    p.dim(x0, x0+760, Y(29), "38 000", size=10.3)
    for a, b in edges([deck[0], *spans.wet_span, *spans.dry_span, deck[2]]):
        p.dim(X(a), X(b), Y(13.9), str(round((b-a)*1000)), ref=Y(14.95), size=9.2)
    p.datum(x0-8, Y(26), 26, -1)
    p.datum(x0-8, Y(24.8), 24.8, -1)
    p.datum(x0-8, Y(17), 17, -1)
    # 沿东孔牧道看桥面横断，南侧地面逐段下行。
    x = p.x+980
    p.text(x, p.y+75, "B—B   沿牧道看桥面横断", 13, INK, "start", True)
    p.box(x, Y(26), 200, 1.2*s, STONEF, INK, 1.6)
    for u in (x, x+180):
        p.box(u, Y(27.15), 20, 1.15*s, ROCK, INK, 1.1)
    p.dim(x, x+200, Y(31.2), "10 000", size=10)
    p.dim(x+20, x+180, Y(22.8), "8000 净", size=9.5)
    p.box(x+68, Y(30.8), 64, 4.8*s, NIL, RED, 1.05, "4 2", "clearance")
    for u in (x+76, x+124):
        p.box(u-4, Y(27.26), 8, 1.26*s, INK, INK)
    p.box(x+73, Y(29.3), 54, 2.3*s, SAND, COPPER, 1.15)
    p.poly([(x+68, Y(29.3)), (x+100, Y(30.14)), (x+132, Y(29.3))], CLAY, RED, .9)
    p.line([(x-45, Y(19)), (x+100, Y(19)), (x+270, Y(19-8.5/24))], INK, 1.6)
    p.line([(x-45, Y(24.5)), (x+100, Y(24.5)), (x+270, Y(24.5-8.5/24))], TEAL, .85, "5 3", "clearance")
    p.dim(Y(24.5), Y(19), x+40, "5500", True, size=9)
    horse_elevation(p, x+112, Y(18.98), s)
    p.datum(x+213, Y(26), 26)
    p.datum(x+213, Y(24.8), 24.8)
    p.datum(x-38, Y(19), 19, -1)
    p.text(x+90, Y(17), "北入  +19.00     →    南降至 +18.00", 10.5, TEAL)
    p.bar(x, Y(14), 50, 5)
    p.rows(p.x+30, p.y+515, p.w-60, [
        ("西孔", f"梁底 +{spans.soffit:.2f}，中线汛空 {spans.cross['POST_BR']:.3f} m。北缘计水面纵坡，剩 {spans.wet_edge:.3f} m。西台避让出孔斜溪，最近湿边 {spans.stone['西台'][0]:.3f} m。"),
        ("东孔", "牧道 4000 × 5500，路面 +19.00。限界顶 +24.50，梁底另余 300。桥板厚 1200，南侧出孔按 4.167% 降至草场。"),
        ("桥上", "石栏内缘净宽 8000。驿道在 +26.00 面连续过桥，东西两孔均无通往桥面的楼梯。剖面中马、车为比例外廓示意。"),
        ("分流", "急递由驿南西门入、东门出。牧群从驿西门下行，平行段与桥面车道水平净隔 2000，唯一投影交点在 I37。")],
        31, 12.1, 80)


def tower_detail(p):
    m, c = p.page.m, p.page.m.c
    a = Plan(p, 100, p.x+191, p.y+262, "D_SW")
    a.axes([-9, -3, 3, 9], [-9, -3, 3, 9], False, 8.2, 30)
    a.place_items(1, types={"SW"}, skip={"mass", "round"})
    a.box((-12, -12, 12, 12), NIL, INK, 1)
    a.tag((0, 2), "西南阙", 12, INK)
    a.tag((3, -2), "验符案", 9.3, COPPER, leader=True)
    p.text(p.x+27, p.y+91, "揭顶  /  奎木狼侧", 13, INK, "start", True)
    p.north(p.x+352, p.y+108, .95)
    # 收分台身与银盘，支座、珠径、总高均按未夸张 1:100。
    x, y, s = p.x+625, p.y+519, 10
    def q(points, fill):
        p.poly([(x+a*s, y-b*s) for a, b in points], fill, INK, .98)
    timber(p, x-90, y, 100, [-9, -6, 6, 9], 5.2, 8, 2.9, 26, False,
           {1: 4}, .62, False, call=False, opening_height=4.4, columns=[-6, 6],
           post_base=1, floor_size=(18.8, .32))
    q([(-8.8, 8), (8.8, 8), (6.8, 22), (-6.8, 22)], "#e4b863")
    for i in range(1, 7):
        v = y-80-20*i
        p.line([(x-88+i*20/7, v), (x+88-i*20/7, v)], COPPER, .5)
    for a in (-1, 1):
        p.line([(x+a*68, y-80), (x+a*54, y-220)], COPPER, 1.2)
    p.box(x-78, y-240, 156, 20, CLAY, INK, 1)
    for k in range(7):
        p.box(x-73+22.5*k, y-235, 10, 15, SAND, COPPER, .5)
    q([(-10, 24), (-10, 25.2), (-7.6, 25), (-3.2, 29), (3.2, 29), (7.6, 25), (10, 25.2), (10, 24)], "#bc8e36")
    for a in (-1, 1):
        for k in range(5):
            p.line([(x+a*(6+6*k), y-289), (x+a*(16+15*k), y-242)], SAND, .68)
    p.box(x-30, y-340, 60, 50, "#d9a547", COPPER, 1)
    q([(-5, 36), (-4.6, 34.9), (-2.4, 34), (2.4, 34), (4.6, 34.9), (5, 36)], "#d5e3e5")
    p.circle(x, y-380, 20, "#f6f5d9", INK, 1.2)
    p.circle(x-5, y-385, 7, WHITE, "#d0c899", .45)
    p.dim(y-400, y, x-151, "40 000", True, size=10)
    for h, label in [(40, "+66.00  珠顶"), (36, "+62.00  银盘"), (29, "+55.00  正脊"),
                     (22, "+48.00  斗栱"), (8, "+34.00  退台"), (0, "+26.00  值堂")]:
        p.datum(x+128, y-h*s, label, 1, 9.6)
    p.dim(x-120, x+120, y+39, "24 000", ref=y+9, size=10)
    p.rows(p.x+23, p.y+472, 361, [("两阙", "同制，东北阙值堂反向开门。"),
                                    ("下层", "墙厚 800，梁下净高 5200。"),
                                    ("上部", "实心收分，非可走层。"),
                                    ("阙顶", "银盘 Ø10000，月珠 Ø4000。")],
           26, 10.8, 64)
    p.text(p.x+437, p.b-36, "东北阙靠壁宿，双阙之间无连梁，不借邻星。", 10.5, INK, "start")
    # 露天金阶折展。8 × 10 踏按真实跑长绘制。
    xx, yy = p.x+885, p.y+230
    p.text(xx, p.y+94, "金阶展开  /  横纵 1∶200", 13, COPPER, "start", True)
    a, b, end = c.route("GOLD")
    line = [(xx, yy)]
    for d, z in m.stairs:
        line.append((xx+d*5, yy-(z-a[2])*5))
        for j in range(10):
            line.extend([(line[-1][0], line[-1][1]-.75), (line[-1][0]+1.8, line[-1][1]-.75)])
    line.append((xx+dist(a, b)*5, yy-60))
    p.poly(line+[(line[-1][0], yy+13), (xx, yy+13)], SAND, COPPER, .7)
    p.datum(xx, yy, a[2], -1)
    p.datum(line[-1][0]+6, yy-60, b[2])
    p.dim(xx, line[-1][0], yy+44, f"平距 {dist(a,b):.3f} m", ref=yy+17, size=10)
    p.rows(xx, yy+86, 550, [
        ("I18", "起于 +14，8 跑 × 10 级，踏高 150，踏深 360。"),
        ("歇台", f"中间七段各 6000。首尾平段各 {m.landing:.3f} m。"),
        ("I39", f"升足 12 m，折向东南平走 {dist(b,end):.3f} m。"),
        ("I40", "西磴行 75 m 至岔口，+24。向西升往 I19。"),
        ("I20", "往东驿路 47 m 至分流，+24.80。"),
        ("I57", "共用 30 m 以 4% 抬升，归 +26 后接驿桥。")],
        31, 11.9, 60)
    p.bar(xx, p.b-56, 100, 10)
    p.bar(xx+215, p.b-56, 200, 20)
    p.text(xx+413, p.b-56, "阶净宽 8000", 10.5, COPPER, "start", True)


def field_detail(p):
    m, c = p.page.m, p.page.m.c
    a = Plan(p, 250, p.x+52+365*4, p.y+98-3*4, "D_NG")
    field, test = a.plot("D_FIELD"), a.plot("D_TEST")
    a.box(field, MEADOW, MOSS, .9, "6 3", "field")
    # 食草、点验和候牧各自留口。西岸至马塘段按同源折点画出。
    points = [a.pt(k) for k in ("POST_BR", "FIELD", "DRINK", "H09")]
    a.band(points, 4, WATERF, BLUE, 1, True, role="water")
    for k, fill, color in [("DRINK", WATERF, BLUE), ("TREAT", "#eed0ab", RED), ("SAND", "#eed0ab", RED)]:
        a.dot(a.pt(k), c.n(k)/2, fill, color, 1.2, "water")
    a.band([a.pt(k) for k in ("DRAIN", "SAND", "TREAT")], 1.4, "#eed0ab", RED, 1, True, role="water")
    a.band([a.pt("I37"), (-269, 21), (-269, 32)], 4, SEAF, TEAL, 1, True)
    a.line([(-297, 44), (-252, 44), (-222, 34)], MOSS, 1.2, "8 4", "field")
    a.line([(-222, 34), (-222, 84), (-195, 106)], MOSS, 1.2, "8 4", "field")
    a.box(test, "#efe8cd", COPPER, 1, "6 3", "field")
    for radius, col in [(12, COPPER), (7, MOSS)]:
        pts = arc(-169, 137, radius, -pi/2, pi/2)+arc(-187, 137, radius, pi/2, 3*pi/2)
        a.poly(pts, SAND if radius == 12 else MEADOW, col, 1)
    a.box(m.h.open_space, NIL, TEAL, .84, "4 2", "clearance")
    a.dot(m.h.white.end[:2], 9, "#c9e4c9", TEAL, 1.2, "clearance")
    for i in (-1, 1):
        a.poly([(-194, 53), (-195.9, 53+i*2), (-195.5, 53+i*4.4),
                (-193, 53+i*2.8), (-192.3, 53)], WHITE, INK, .85)
    a.poly(hull(m.h.white.end, m.h.wing), NIL, TEAL, .7, "3 1", "sweep")
    a.dot(m.h.white.end[:2], hypot(1.9, 4.4), NIL, RED, .6, "sweep", "3 2")
    a.place_items(1, types={"FIELD"})
    a.line([(-122, 8), (-122, 19.9)], INK, 2)
    a.line([(-122, 26.1), (-122, 70.5)], INK, 2)
    a.line([(-122, 75.5), (-122, 131)], INK, 2)
    for run, col in [(m.h.white, TEAL), (m.h.test, RED)]:
        seq = [v for v in run.points(8) if v[0] < -107]
        a.line(seq, col, 1.7, "6 3", "lead")
        a.p.arrow(a.at(seq[0]), a.at(seq[8]), col, 6)
    # 精确岸边端点，不按池心间距标注。
    left, right = a.pt("DRINK"), a.pt("TREAT")
    d = dist(left, right)
    first, last = mix(left, right, c.n("DRINK")/2/d), mix(right, left, c.n("TREAT")/2/d)
    a.line([first, last], RED, .9, "6 4", "dim")
    p.arrow(a.at(last), a.at(first), RED, 7)
    p.arrow(a.at(first), a.at(last), RED, 7)
    for xy, title, col in [((-265, 33), "北牧区  /  驿马", MOSS), ((-186, 73), "东牧区  /  展翼", TEAL),
                           ((-258, 89), "共用草甸   +18.00", MOSS), ((-178, 137), "试马场", COPPER),
                           ((-178, 157), "观马台", COPPER), ((-348, 136), "饮马塘", BLUE),
                           ((-145, 175), "净水塘  /  封边", RED), ((-131, 23), "西北牧门", TEAL),
                           ((-126, 76), "西南马门", RED), ((-242, 160), "两塘水边净距 181.762 m", RED),
                           ((-333, 185), "H09 南出", BLUE), ((-268, 17), "北牧门", TEAL),
                           ((-184, 42), "Ø18 m 净地", TEAL), ((-140, 116), "逾轮点验", RED)]:
        a.tag(xy, title, 12.3, col, travel=64, leader=True)
    for i in range(24):
        x = -314+5.6*i
        v = 177+(i % 3)*1.6
        a.dot((x, v), 2.8, "#ceddbf", MOSS, .64, "field")
        a.dot((x-1, v-1), .68, MOSS, NIL)
    a.tag((-245, 171), "南缘隔林   /   林南为桃园方向", 11, MOSS, travel=28)
    p.north(p.x+77, p.y+160, 1.3)
    p.bar(p.x+65, p.b-91, 250, 25)
    p.rows(p.x+240, p.b-109, p.w-268, [
        ("展翼", f"收翼沿北口下牧，至东牧区 18 × 18 m 空地展开。翼宽 8.8 m，旋扫后余 {m.h.spread_gap:.3f} m。"),
        ("点验", "逾轮从东组经西南马门步牵，场口保持 6000。只验牵入，环道不作礼车道。"),
        ("岸线", "虚线量两塘最近边缘。污水止于 +16.00 围堤内，清塘从 H09 顺独涧南下。")],
        32, 11.5, 65)


def reach_profiles(p):
    c, m = p.page.m.c, p.page.m
    for i, (key, title, labels, color) in enumerate([
            ("BROOK", "W3  主溪与饮马塘", ["H08", "西孔", "西岸", "饮马塘", "H09"], BLUE),
            ("CLEAN", "W3  北渠至分槽", ["H11", "", "绕北", "转南", "石涵", "蓄池", "分槽", "低井"], TEAL),
            ("DIRTY", "W4  洗马独排", ["排沟", "沉沙", "封塘"], RED),
            ("GREEN", "W5  翠水独泉", ["监东南", "H10"], TEAL)]):
        x, y = p.x+70, p.y+104+197*i
        points = c.wet(key)
        p.text(x, y, title, 13.8, color, "start", True)
        p.text(p.r-52, y, f"常水降差  {points[0][2]-points[-1][2]:.3f} m", 11.6, MUTED, "end")
        profile(p, (x, y+46, p.w-128, 102), points, labels, color,
                [c.n(k, "flood_m") for k in c.runs[key]], [c.n(k, "bed_m") for k in c.runs[key]], fs=10.2)
    p.rows(p.x+32, p.b-133, p.w-66, [
        ("读数", "上虚线为槽内汛位，实线为常水，灰线为渠底。横轴为平距，竖轴按各支水位单独展开。"),
        ("西溪", "南向流入 H09。两孔之间设独立石墩，马群从溪东下穿，不涉水。"),
        ("净污", "分槽、马医、洗马各取清供。W4 排沟仅接沉沙池与封闭塘，满塘停止冲洗、封边清运。"),
        ("断面", "引渠和驿道架空见 004，北渠穿驿道见 003，提筒、断空与封堤见 002。")],
        29, 11.5, 75)


def face_table(p):
    c = p.page.m.c
    rows = [["缝号", "交接点", "X / Y / Z  ·  m", "净宽 × 高", "实坡 %", "下缘 / 上缘"]]
    for k in PORTS:
        r = c.ports[k]
        pts = c.seams[k]
        rows.append([k, r["name"], vec(c.ref(k), " / "), f'{f(r["width_m"])} × {f(r["clear_m"])}',
                     f"{c.grades[k]:.3f}", f"{f(pts[1][2]/1000)} / {f(pts[3][2]/1000)}"])
    p.table(p.x+25, p.y+84, [78, 194, 241, 124, 104, 164], rows, 37, 13.1)
    p.rows(p.x+28, p.b-130, p.w-54, [
        ("路口", "接口横断面按自身宽高放样，接续各支不平均路宽。I20 至 I57 由 F 铺设。"),
        ("水口", "Z 为常态水面，断面下缘自渠底起，上缘按表中预留高量取。"),
        ("基准", f"层原点 ({vec(c.level['origin_m'])}) m。20 缝 × 5 点，双端还原残差 0 mm。"),
        ("交接", "左右边与正向基准见手册，图内 metadata 同存四角的世界毫米坐标。")],
        29, 11.5, 68)


def sheet1(m):
    q = Page(m, 1, 3280, 3930, "西北天门  ·  双阙与驿桥", "奎壁山口至文昌   /   四块用地、二十处接面、石桥双孔与水系纵断",
             "ROC 关隘水工   /   01 定位    02 驿桥    03 双阙    04 牧区    05 水位    06 接缝    07 山口    08 上下孔位    09 折涵与阙顶")
    site_map(q.panel("01", (25, 137, 1740, 1328), "西北区定位总平面", "1∶500",
                     "世界轴网 50 m   ·   蓝色湿断面 / 朱色道路断面   ·   深绿虚线为四块放样分界"))
    bridge_detail(q.panel("02", (1785, 137, 1470, 670), "驿道石桥  /  双孔立体交叉", "1∶50"))
    tower_detail(q.panel("03", (1785, 827, 1470, 638), "双阙值堂、金阙正立面与露天金阶", "1∶100 / 200"))
    field_detail(q.panel("04", (25, 1485, 1150, 1040), "共用草场与试马场  /  西岸水边", "1∶250",
                         "北口接桥孔，东口接监。红线为逾轮牵行，蓝绿线为白义出栏。"))
    reach_profiles(q.panel("05", (1195, 1485, 1080, 1040), "水系折展纵断  /  常水、汛位与渠底", "双轴 m"))
    face_table(q.panel("06", (2295, 1485, 960, 1040), "接口断面与坡折检索", "m / %"))
    pass_plan(q.panel("07", (25, 2545, 1740, 1281), "双阙夹道与金阶  /  值堂分向开门，关后平地东西分行", "1∶100",
                      "自山外朝东南上行。两阙值堂分别面向金阶终点两侧的平地。八跑行迹依同一轴转 45°。"))
    stone_plan(q.panel("08", (1785, 2545, 745, 1281), "驿道石桥双层定位", "1∶80"))
    crown_plan(q.panel("09", (2550, 2545, 705, 1281), "石涵折点与银盘承座", "1∶50 / 100"))
    return q


# ---------- Edge。临时页面只读几何；不隐藏、不改字、不移动构件。 ----------

DOM = r"""
addEventListener("load",async()=>{
 await document.fonts.ready;
 const s=document.querySelector("svg"), v=s.viewBox.baseVal;
 const frame=[v.x,v.y,v.x+v.width,v.y+v.height];
 const errors={clips:[],overlaps:[],lines:[],empty:[],geometry:[]};
 const boxes=[], bins=new Map(), roles={}; let count=0, edges=0;
 const inBox=(r,b,t=0)=>r[0]>=b[0]-t&&r[1]>=b[1]-t&&r[2]<=b[2]+t&&r[3]<=b[3]+t;
 const overlap=(a,b)=>a[0]<b[2]&&a[2]>b[0]&&a[1]<b[3]&&a[3]>b[1];
 const ext=(r,w)=>[r[0]-w,r[1]-w,r[2]+w,r[3]+w];
 function cells(r,callback){
   for(let x=Math.floor(r[0]/55);x<=Math.floor(r[2]/55);x++)
    for(let y=Math.floor(r[1]/55);y<=Math.floor(r[3]/55);y++)callback(x+":"+y);
 }
 function hits(a,b,r){
   let lo=0,hi=1;
   for(let k=0;k<2;k++){
     const d=b[k]-a[k];
     if(!d){if(a[k]<r[k]||a[k]>r[k+2])return false;continue;}
     const p=(r[k]-a[k])/d,q=(r[k+2]-a[k])/d;
     lo=Math.max(lo,Math.min(p,q));hi=Math.min(hi,Math.max(p,q));
     if(lo>hi)return false;
   }
   return true;
 }
 function checkCircle(o,r){
   const [x,y,radius]=o.c;
   const lo=Math.hypot(Math.max(0,r[0]-x,x-r[2]),Math.max(0,r[1]-y,y-r[3]));
   const hi=Math.hypot(Math.max(Math.abs(r[0]-x),Math.abs(x-r[2])),Math.max(Math.abs(r[1]-y),Math.abs(y-r[3])));
   return lo<=radius+o.w&&hi>=radius-o.w;
 }
 function register(item,range){
   edges++;roles[item.role]=(roles[item.role]||0)+1;
   cells(ext(range,item.w),k=>{if(!bins.has(k))bins.set(k,[]);bins.get(k).push(item);});
 }
 const asBox=el=>{let r=el.getBBox();return [r.x,r.y,r.x+r.width,r.y+r.height];};
 const lim=el=>el.closest("[data-panel]")?.dataset.panel.split(" ").map(Number)||frame;
 const id=el=>el.closest("[data-panel]")?.id||"PAGE";
 for(const el of s.querySelectorAll("rect,circle,polygon,polyline,line,ellipse,path")){
   const cs=getComputedStyle(el), b=asBox(el);
   const clip=lim(el);
   if(!inBox(b,frame,.01)||!inBox(b,clip,.01))errors.geometry.push([id(el),b,clip,el.tagName]);
   if(cs.stroke==="none")continue;
   count++;const role=el.dataset.check||el.tagName;
   const w=parseFloat(cs.strokeWidth)/2;
   if(el.tagName==="circle"){
     register({role,w,c:[el.cx.baseVal.value,el.cy.baseVal.value,el.r.baseVal.value]},b);
     continue;
   }
   let q;
   if(el.tagName==="rect") q=[[b[0],b[1]],[b[2],b[1]],[b[2],b[3]],[b[0],b[3]],[b[0],b[1]]];
   else if(el.tagName==="polygon"||el.tagName==="polyline"){
     q=Array.from(el.points,e=>[e.x,e.y]);
     if(el.tagName==="polygon")q.push(q[0]);
   }else throw Error("Unsupported geometry "+el.tagName);
   for(let i=1;i<q.length;i++){
     let a=q[i-1],z=q[i];
     register({a,z,w,role},[Math.min(a[0],z[0]),Math.min(a[1],z[1]),Math.max(a[0],z[0]),Math.max(a[1],z[1])]);
   }
 }
 for(const el of s.querySelectorAll("text")){
   const t=el.textContent,p=id(el),r=ext(asBox(el),.28);
   const cs=getComputedStyle(el);
   if(!t.trim()||!el.getComputedTextLength()||el.getBoundingClientRect().height<1||
      cs.visibility!=="visible"||cs.display==="none"||+cs.opacity===0)errors.empty.push([p,t]);
   if(!inBox(r,frame)||!inBox(r,lim(el)))errors.clips.push([p,t,r]);
   for(const q of boxes)if(overlap(r,q.r))errors.overlaps.push([p,t,q.t,r,q.r]);
   let seen=new Set();
   cells(r,key=>{
     for(const e of (bins.get(key)||[])){
       if(seen.has(e))continue;seen.add(e);
       if(e.c?checkCircle(e,r):hits(e.a,e.z,ext(r,e.w)))
         errors.lines.push([p,t,e.role,r,e.c||e.a,e.z]);
     }
   });
   boxes.push({t,r});
 }
 const result={texts:boxes.length,strokes:count,segments:edges,roles,fonts:document.fonts.status,
               edge:navigator.userAgent.match(/Edg\/([\d.]+)/)?.[1],diagnostics:{}};
 for(const [k,arr] of Object.entries(errors)){
   result[k]=arr.length;
   if(arr.length)result.diagnostics[k]=arr.slice(0,60);
 }
 const out=document.createElement("pre");out.id="qa";out.textContent=JSON.stringify(result);
 document.body.replaceChildren(out);
});
"""


def edge_bin():
    paths = [os.getenv("EDGE_PATH"), shutil.which("msedge"), shutil.which("microsoft-edge")]
    paths += [str(Path(os.environ[k])/"Microsoft/Edge/Application/msedge.exe")
              for k in ("ProgramFiles(x86)", "ProgramFiles", "LOCALAPPDATA") if k in os.environ]
    for path in paths:
        if path and Path(path).is_file():
            return str(path)
    raise FileNotFoundError("未找到 Microsoft Edge，请设置 EDGE_PATH")


def browser(directory, page, *flags):
    proc = subprocess.run([edge_bin(), "--headless=new", "--disable-gpu", "--no-first-run",
                           "--no-default-browser-check", "--disable-extensions", "--disable-background-networking",
                           "--hide-scrollbars", "--force-device-scale-factor=1",
                           "--user-data-dir="+str(directory/"profile"), *flags, page.as_uri()],
                          capture_output=True, timeout=180, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    need(proc.returncode == 0, "EDGE", proc.stderr[-1000:].decode("utf-8", "replace"))
    return proc.stdout.decode("utf-8", "replace")


def read_dom(t, markup, script):
    page = t/"measure.html"
    page.write_bytes(('<!doctype html><meta charset="utf-8"><style>body{margin:0}</style><body>'+
                      markup+"<script>"+script+"</script>").encode("utf-8"))
    dom = browser(t, page, "--window-size=2400,1800", "--virtual-time-budget=6000", "--dump-dom")
    match = re.search(r'<pre id="qa">(.*?)</pre>', dom, re.S)
    need(match, "EDGE_DOM", dom[-440:])
    return json.loads(html.unescape(match[1]))


def edge_measure(svg, snapshot=True):
    root = ET.fromstring(svg)
    width, height = (ceil(float(root.get(k)[:-2])*96/25.4) for k in ("width", "height"))
    with tempfile.TemporaryDirectory(prefix="K8-TGD-Edge-") as tmp:
        t = Path(tmp)
        if snapshot:
            original, capture = t/"view.svg", t/"snapshot.png"
            original.write_bytes(svg.encode("utf-8"))
            browser(t, original, f"--window-size={width},{height}", "--screenshot="+str(capture))
            head = capture.read_bytes()[:24]
            need(head[:8] == b"\x89PNG\r\n\x1a\n" and struct.unpack(">II", head[16:24]) == (width, height)
                 and capture.stat().st_size > 100000, "EDGE_PNG", (width, height, head))
        metrics = read_dom(t, svg, DOM)
        need(metrics["texts"] == len(list(root.iter(NS+"text"))) and metrics.get("edge") and
             metrics["fonts"] == "loaded" and metrics["roles"]["building"] > 0, "EDGE_COUNT", metrics)
    need(not Path(tmp).exists(), "TEMP", tmp)
    return dict(metrics, width=width, height=height)


def edge_check(svg, name):
    result = edge_measure(svg)
    need(not result["diagnostics"], "EDGE_CHECK", (name, result["diagnostics"]))
    print(f"PASS Edge {name}  {result['width']}×{result['height']}  "
          + "  ".join(f"{k}={result[k]}" for k in ("texts", "segments", "clips", "overlaps", "lines", "empty", "geometry"))
          + "  临时截图已清理")
    return result


# ---------- TG-D-002 ----------

def yard_surface(a, yard):
    l, t, r, b = yard.box
    a.box(yard.box, "#fbf2da", NIL)
    a.box((-4, 109, l, 130), "#fbf2da", NIL)
    a.box((-4, 130, 3, 132), "#fbf2da", NIL)
    a.line([(-4, 132), (-4, 109), (l, 109)], COPPER, 1.15, role="road")
    a.line([(3, 132), (3, 130), (l, 130)], COPPER, 1.15, role="road")
    a.line([(l, 109), (l, 110)], INK, 1.3)
    a.line([(l, 118), (l, 130)], INK, 1.3)


def yard_plan(p):
    m, c = p.page.m, p.page.m.c
    h, y = m.h, m.y
    a = Plan(p, 80, p.x+1640, p.y+175, "D_NG")
    a.axes([-122, -101, -80, -50, -20, 0, 19.5, 54, 90.5],
           [0, 12, 23, 30, 38, 44, 52, 56, 64, 73, 85, 99, 114, 130, 143, 155, 171],
           False, 10, 51)
    a.box((-122, 0, 93, 143), "#f7f6ec", NIL)
    a.box((-99, 143, 25, 155), "#f7f6ec", NIL)
    a.box(a.plot("D_BARN"), "#edf3e3", MOSS, .91, "9 4", "parcel")
    a.box(a.plot("D_GUEST"), "#fbf0d3", COPPER, .86, "9 4", "parcel")
    a.box(a.plot("D_WASH"), "#e1efe9", TEAL, 1.25, role="parcel")
    a.box((-64, 1, -37, 18), "#f1eee2", ROCK, .85, "8 4", "parcel")
    # 西墙在沉沙池北侧折回。东南墙回收，不把翠水泉眼包进车场。
    for wall in [[(-122, 19.9), (-122, 0), (-8, 0)], [(8, 0), (93, 0), (93, 143),
                 (25, 143), (25, 155), (8, 155)], [(-8, 155), (-99, 155),
                 (-99, 133), (-122, 133), (-122, 75.5)], [(-122, 70.5), (-122, 26.1)]]:
        a.line(wall, INK, 6)
    for xx in [-92, -11]:
        a.band([(xx, 21), (xx, 73)], 5, "#efe7ce", "#b69d6f", .67)
    a.band([(-92, 73), (-92, 96.5), (-60, 96.5), (-60, 90)], 4, "#e8e4ed", VIOLET, .67)
    a.band([(-127, 23), (0, 23)], 7.2, "#f0e8d6", "#b69d6f", .72)
    a.band([(-127, 73), (-93, 73), (-85, 69), (-11, 69)], 5, "#eee1be", "#b69d6f", .72)
    a.band([(-92, 41), (-11, 41)], 5.5, "#f2ebd9", "#b69d6f", .65)
    a.band([(-92, 54), (-11, 54)], 3.6, "#f2ebd9", "#b69d6f", .65)
    for v, end, w in [(7, 48, 4), (43.5, 83, 3), (56, 83, 3), (70.5, 83, 4), (83.5, 83, 2.8)]:
        a.band([(0, v), (end, v)], w, "#efe5c8", "#baac8d", .65)
    a.poly([(-4, -7), (-4, 3.5), (-3, 10), (-3, 109), (3, 109), (3, 10), (4, 3.5), (4, -7)], SAND, NIL)
    for sign in (-1, 1):
        a.line([(4*sign, -7), (4*sign, 3.5), (3*sign, 10), (3*sign, 109)], COPPER, .96, role="road")
    a.band([(0, 131.99), (0, 173)], 6, SAND, COPPER, .96)
    yard_surface(a, y)
    a.band([(-69, 129), (-30, 129), (-30, 114), (-4, 114)], 4, "#ede8db", COPPER, .62)
    a.box((-12.8, 6, -8.2, 18), PALE, TEAL, .8, "5 2", "parcel")
    a.box((-48, 75, -15, 97), "#f7ecd4", ROCK, .8, "7 4", "parcel")
    # 西墙退口容纳沉沙池，盖沟在墙下独穿。
    for k in ("D_MED", "D_OFF", "D_COACH", "D_SG", "D_NG"):
        a.box(a.plot(k), NIL, ROCK, 1, "7 4", "parcel")
    a.place_items(2, area=(-128, -8, 96, 176), skip={"pipe"})
    # 马匹位置与双向扫掠另以 02、05 放大；全院只画车轴与走向，以免盖住清供。
    for run, color in [(y.routes["N出"], COPPER), (y.routes["S入"], RED), (y.routes["S出"], TEAL)]:
        part = [pt for pt in run.points(10) if pt[1] <= y.line]
        a.line(part, color, 1.7, "9 5", "sweep")
        for i in range(55, len(part), 86):
            p.arrow(a.at(part[i-1]), a.at(part[i]), color, 8)
    for run, color in [(h.white, TEAL), (h.test, RED)]:
        seq = [q for q in run.points(6) if q[0] > -127]
        a.line(seq, color, 2.25, "8 3", "lead")
        for i in range(32, len(seq), 65):
            p.arrow(a.at(seq[i-1]), a.at(seq[i]), color, 8)
    for run in (h.to_vet, h.guest_runs["客一"]):
        pts = run.points(6)
        a.line(pts, VIOLET, 1.85, "6 3", "lead")
        for j in range(13, len(pts), 50):
            p.arrow(a.at(pts[j-1]), a.at(pts[j]), VIOLET, 7)
    for name in ("客二", "客三", "客四"):
        run = h.guest_runs[name]
        a.line([q for q in run.points(4) if q[0] <= run.end[0]+2.8], VIOLET, 1.14, "5 3", "lead")
    # 管网为地下投影，支槽各自断流。脏水只到西南墙外封塘。
    for run in (["STORE", "BARN_W", "TROUGH"], ["BARN_W", "VET"], ["BARN_W", "WASH_TAP"]):
        a.trace([a.pt(k) for k in run], BLUE, 1.95, "7 4")
    for tag, branch in m.rain.branches.items():
        a.line(branch, BLUE, 1.1, "5 3", "pipe")
    a.trace([a.pt(k) for k in ("DRAIN", "SAND")]+[(-127, 150.7083)], RED, 2.45)
    a.trace([a.pt("GREEN_SRC"), (46, 169)], TEAL, 2.9)
    a.dot(a.pt("GREEN_SRC"), 1.5, SEAF, TEAL, 1.5, "water")
    a.dot(a.pt("VET"), .32, WATERF, BLUE, .9)
    a.trace([(-88, -4.095), a.pt("STORE")], BLUE, 2.1, "8 3")
    for k, (x, v) in enumerate([a.pt("I53"), a.pt("D_SG"), a.pt("D_NG")]):
        w = 3 if k != 2 else 4
        a.line([(x-w, v), (x+w, v)], RED, 2.1, "8 2", "face")
    # 实际分隔栏逐一标注，别名另占一行。
    for tag, i, name, rect, side, width in h.pens:
        u, v = midrect(rect)
        if tag == "御厩":
            a.tag((u, v-1.05), name, 11.7, INK, minfont=10, travel=26, limit=a.r(rect), priority=0)
            a.tag((u, v+.96), ALIASES[i], 9.1, RED, minfont=8.5, travel=32, limit=a.r(rect), priority=0)
        else:
            a.roomtag(rect, name, 10.6, INK, priority=0)
    for xy, caption in [((-83.6, 34), "御厩 08"), ((-83.6, 48), "乘马 08"),
                        ((-83.6, 60), "备用 06"), ((-56, 19.1), "静厩 02"), ((-54, 111.3), "客马厩 04")]:
        a.tag(xy, caption, 12, TEAL, leader=True, travel=68, minfont=10)
    for xy, caption, color in [
        ((-8, -4.6), "北门  +26.00", RED), ((-101, 12), "蓄水池", BLUE),
        ((-87, 2), "驿传间涵来水", BLUE), ((-75, 8), "隔离诊治", TEAL),
        ((-74, 23), "回身 02", TEAL), ((-113, 23), "西北牧门", TEAL), ((-113, 73), "西南马门", RED),
        ((-93, 45), "西牵行道", COPPER), ((-13, 47), "交缰", COPPER), ((-11, 62), "交岗", COPPER),
        ((-53, 6), "隔离值庐", TEAL), ((-99, 50), "分槽渠", BLUE), (m.rain.lift, "提筒", BLUE),
        ((-72, 41), "北巷", COPPER), ((-67, 69), "南巷", COPPER),
        ((-77, 82), "药房", TEAL), ((-63, 87), "马医馆", TEAL), ((-61, 96), "诊治口", VIOLET),
        ((-31, 84), "诊治场  +22.00", INK), ((-103, 112), "洗马场  +19.00", TEAL),
        ((-95, 106), "清供断空", BLUE), ((-95, 116), "独排", RED), ((-119, 144), "沉沙池", RED),
        ((-105, 149), "至净水塘", RED), ((-36, 133), "接马位", COPPER), ((-12, 114), "清道后牵马", VIOLET),
        ((-38, 151), "南门  +20.00", RED), ((9, 170), "I53 放车线  /  向南接 I07", RED),
        ((10, 150), "一牌", COPPER), ((46, 155), "翠水独泉 → H10", TEAL),
        ((0, 80), "车道", COPPER), ((7, 6), "核籍", INK), ((44, 26), "监署正堂  +25.00", INK),
        ((43, 20), "造父公案", COPPER), ((67, 17), "马籍房", TEAL), ((67, 32), "值守交接", COPPER),
        ((24, 49), "医助", TEAL), ((43, 50), "官舍", INK), ((26, 65), "草库", INK),
        ((51, 65), "料库", INK), ((77, 65), "煮料房", RED), ((40, 79), "养马力士院", INK),
        ((75, 79), "夜值房", INK), ((31, 89), "鞍辔库", INK), ((66, 89), "东车棚", INK),
        ((50, 100), "靠棚待发", RED), ((50, 131), "南半进车", RED), ((15, 111), "西口", COPPER),
        ((65, 114), "套车场  +21.00", TEAL), ((35, 137), "扫掠见 05", TEAL)]:
        a.tag(xy, caption, 12.5, color, travel=73, minfont=9.2, leader=True, priority=2)
    a.section((-75.2, 27), (-75.2, 40), "A2")
    a.section((-60.5, 9), (-60.5, 18), "A1")
    a.section((-76.25, 42), (-76.25, 53), "A3")
    a.section((-75, 55), (-75, 66), "A4")
    a.section((-67.5, 113), (-67.5, 127), "A5")
    a.section((43, 9), (43, 43), "B")
    a.section((27, 20), (81, 20), "B1")
    a.section((7, 103), (7, 159), "C")
    p.north(p.r-106, p.y+121, 1.35)
    p.bar(p.x+207, p.b-242, 80, 10, 5, 10)
    p.rows(p.x+470, p.b-243, 1050, [
        ("马籍", "静 2、御 8、乘 8、备 6、客 4。近院 28 栏，不把千匹总籍画进本监。"),
        ("值守", "昼 16、夜 8。各岗错时交接，归队留位，静厩满时隔栏诊视。")], 28, 12, 67)
    p.rows(p.x+2270, p.b-241, 543, [("过道", "灰紫为诊治与交马，来车清道后再牵客马。"),
                                 ("排水", "蓝虚线为清供投影，朱实线独排，南墙避开翠水。")], 28, 12.4, 68)


def white_detail(p):
    m, c = p.page.m, p.page.m.c
    h = m.h
    a = Plan(p, 50, p.x+68+122*20, p.y+112-10*20, "D_NG")
    a.box((-124, 19.9, -70, 26.1), "#eef2e4", NIL)
    a.line([(-122, 10), (-122, 19.9)], INK, 7.2)
    a.line([(-122, 26.1), (-122, 38)], INK, 7.2)
    a.dot(a.pt("STORE"), 5.4, STONEF, INK, 1)
    a.dot(a.pt("STORE"), 5, WATERF, BLUE, .85)
    a.line([a.pt("STORE"), (-101, 38)], BLUE, 1.35, "6 3", "pipe")
    a.sweep(h.return_turn, "#f2deb5", COPPER)
    local = Motion(h.white.start, h.fold).at_y(26).turn(-3).at_x(-122.3)
    a.sweep(local, "#cce7dd", TEAL)
    a.place_items(2, area=(-125, 10, -70, 39))
    a.dot(h.ring[:2], h.ring[2], NIL, COPPER, .85, "sweep", "6 3")
    a.poly(hull(h.return_turn.end, h.fold), NIL, RED, 1.4)
    a.poly(hull(h.return_turn.parts[1][0][75], h.fold), NIL, RED, .89, "5 3")
    a.dot(h.ring[:2], .14, COPPER, NIL)
    for xy, title, color in [((-114, 23), "收翼西出", TEAL), ((-123, 17), "门垛", INK),
                             ((-75.2, 34), "白义", INK), ((-81, 34), "贴壁端槽", BLUE),
                             ((-82, 27), "回身", RED), ((-79, 18), "半径 3000", COPPER),
                             ((-101, 12), "蓄水池", BLUE), ((-105, 36), "地下清供", BLUE)]:
        a.tag(xy, title, 11, color, travel=69, leader=True)
    p.dim(a.y(19.9), a.y(26.1), a.x(-122.72), "6200", True, size=9)
    p.dim(a.x(-80), a.x(-70.4), a.y(39.6), "9600", ref=a.y(38.3), size=9.5)
    p.dim(a.x(-78), a.x(-72.4), a.y(29.1), "5600", size=8.7, shift=-19)
    p.text(p.x+678, p.y+94, "沿实际牵行轴折展   /   标高 m", 12.2, TEAL, "start", True)
    profile(p, (p.x+689, p.y+135, 396, 100), h.white_grade, h.white_labels, TEAL, fs=8.7)
    # 门洞正投影。内框为收翼实体，两侧色块各加一名牵护，箭头不借用净宽。
    cx, ground = p.x+255, p.y+615
    p.text(cx, p.y+466, "牧门横剖  /  1∶50", 11.3, TEAL, bold=True)
    p.line([(cx-98, ground), (cx+98, ground)], INK, 1.2)
    for sign in (-1, 1):
        p.box(cx+sign*71-9, ground-96, 18, 96, STONEF, INK, .95)
        p.box(cx+sign*32-6, ground-40, 12, 40, SAND, COPPER, .7)
    p.box(cx-80, ground-105.6, 160, 9.6, LAC_COLOR, INK, .95)
    p.box(cx-38, ground-74, 76, 74, NIL, TEAL, .8, "4 2", "clear")
    p.box(cx-26, ground-74, 52, 74, SEAF, TEAL, .92)
    p.text(cx, ground-39, "2600", 9.5, TEAL, bold=True)
    p.dim(ground-96, ground, cx-89, "4800", True, size=9.2)
    p.dim(ground-74, ground, cx+132, "3700", True, size=8.8)
    p.dim(cx-62, cx+62, ground+25, "净 6200", ref=ground+3, size=9.5)
    p.text(p.x+566, p.y+527, "断面复量  /  mm", 11, TEAL, "start", True)
    p.rows(p.x+566, p.y+560, 280, [("翼收", "2600 + 600 × 2 = 3800"),
                                      ("端栏", "5600 − 3800 = 1800"),
                                      ("门宽", "6200 − 3800 = 2400"),
                                      ("门高", "4800 − 3700 − 158 ≈ 942")], 29, 10.1, 53)
    p.bar(p.x+143, p.y+680, 50, 5)
    p.rows(p.x+36, p.y+748, p.w-70, [
        ("折返", f"白义收翼宽 2600，两侧各留 600 牵护，扫宽 3800，前伸 1900、后伸 1700。折翼高 3700。"),
        ("最窄", f"端栏单侧 ≥ {h.hits['放牧'][0]:.3f} m，门垛 ≥ {h.gate_margin:.3f} m，回身离端槽 ≥ {h.tap_margin:.3f} m。门上余 {h.head:.3f} m。"),
        ("姿态", "青带为放牧，赭带为栏前折返，朱框为中途与掉头姿态。闭门时停牧回转，严禁在门洞展翼。"),
        ("坡折", "出厩坪 +24，西北牧门 +22.50，东牧区落至 +18，最大 8.333%。展翼实测见 001 之 04。")],
        36, 12.9, 89)


def stable_sections(p):
    h = p.page.m.h
    for j, (tag, rect, widths, facing, names) in enumerate(h.rows):
        w = rect[3]-rect[1]
        x, y = p.x+58+222*j, p.y+248
        z = 21 if j == 4 else 24
        p.text(x+54, p.y+84, f"A{j+1}   {tag}  /  {len(widths)} 栏", 13, TEAL, bold=True)
        timber(p, x, y, 80, [0, w], 4.8, 8, .45 if not j else .6,
               z, True, col=.32, show_dims=False, mode="stable", call=False, facing=facing)
        p.dim(x, x+w*12.5, y+37, str(int(w*1000)), ref=y+16, size=9)
        p.dim(y-60, y, x-12, "4800", True, size=8.9)
        p.text(x+54, y+72, f"地坪 +{z}   /   {'北' if facing == 'N' else '南'}出", 10.6, INK)
    p.line([(p.x+25, p.y+352), (p.r-25, p.y+352)], GRID, .81, role="frame")
    p.text(p.x+30, p.y+388, "御厩北面展开  /  西端加宽，马名依实体从西向东标注", 13, INK, "start", True)
    x, y = p.x+122, p.y+552
    grid = [0, *itertools.accumulate(h.rows[1][2])]
    timber(p, x, y, 80, grid, 4.8, 8, .6, 24, False, {i: (5.6 if i == 0 else 3.6)
           for i in range(8)}, .32, True, "stable")
    for i, (u, v) in enumerate(edges(grid)):
        p.text(x+(u+v)*6.25, y+88, HORSES[i], 10.8, RED if i < 4 else TEAL, bold=True)
    p.rows(p.x+35, p.b-109, p.w-75, [
        ("开向", "静厩两位在隔离值庐南侧，器具独用。乘马厩朝北巷交缰，备用厩西四休整、东二归队。"),
        ("间距", "三排进深 8000，排边间隔 6000 / 4000，实净 5680 / 4000。两端牵行带各 5000。"),
        ("净空", "实栏板高 2200、隔板厚 120、口柱 320 方。普通净口 3600，白义 5600。梁下 4800，切顶 4600。")],
        32, 11.8, 72)
    p.bar(p.r-169, p.y+630, 80, 5)


def office_sections(p):
    m = p.page.m
    x, y = p.x+120, p.y+268
    p.text(p.x+26, p.y+82, "监署正堂南立面", 13, INK, "start", True)
    timber(p, x, y, 80, [30, 34, 39, 45, 52, 58, 62, 66, 70, 74, 78],
           4.8, 12, 2, 25, False, {2: 4.8, 7: 3.6}, columns=[34, 52, 62, 74], floor_size=(48.48, .32))
    # 右为门洞非房屋净高。
    u = p.x+876
    p.text(u, p.y+83, "南门横断", 13, INK, "start", True)
    p.box(u, y-137.5, 200, 56.25, "#8a9991", INK, 1.3)
    for off in (0, 137.5):
        p.box(u+off, y-81.25, 62.5, 81.25, STONEF, INK, 1.2)
    p.box(u+80, y-60, 40, 60, SAND, RED, 1.05, "5 3", "clearance")
    p.line([(u-5, y), (u+205, y)], INK, 1.4)
    p.dim(u+62.5, u+137.5, y+28, "6000", ref=y+5, size=9)
    p.dim(y-81.25, y, u-10, "6500", True, size=9)
    p.text(u+95, y+58, "净高另余 1250", 10, RED, bold=True)
    p.text(p.x+27, p.y+370, "B—B   北至南  /  穿造父座与公案", 13, INK, "start", True)
    p.text(p.x+478, p.y+370, "B1—B1   西至东  /  正堂、马籍房  ·  浅色为北侧投影", 13, INK, "start", True)
    left_view = room_section(p, p.x+68, p.y+580, "OFF", "y", 43, [12, 16, 36, 40],
                             dims=False, call=False, want=("公案", "御者坐榻", "门楣"))
    right_view = room_section(p, p.x+511, p.y+580, "OFF", "x", 20, [30, 34, 52, 58, 62, 74, 78],
                              dims=False, call=False, want=("公案", "籍房隔"))
    # 两张独立剖面连基础延长线也不得相接，避免误读成两栋连檐。
    need(right_view[0]-left_view[2] >= 2*14+10, "SECTION_GAP")
    p.dim(p.y+520, p.y+580, p.x+37, "4800", True, size=8.4)
    for v0, v1 in edges([12, 16, 36, 40]):
        v = p.x+68+(v0-12)*12.5
        p.dim(v, v+(v1-v0)*12.5, p.y+614, str((v1-v0)*1000), ref=p.y+593, size=8.2)
    p.dim(p.x+68, p.x+418, p.y+639, "28000", ref=p.y+614, size=9.5)
    for u0, u1 in edges([30, 34, 52, 58, 62, 74, 78]):
        u = p.x+511+(u0-30)*12.5
        p.dim(u, u+(u1-u0)*12.5, p.y+614, str((u1-u0)*1000), ref=p.y+593, size=8.2)
    p.dim(p.x+511, p.x+1111, p.y+639, "48000", ref=p.y+614, size=9.5)
    p.rows(p.x+32, p.y+669, 905, [
        ("正堂", "梁下 +29.80，檐挑 2000，脊顶 +37。东隔墙厚 360。朱线切顶，柱础随地面保留。"),
        ("核籍", "西明间由造父统调，东籍房核马籍与料。先交班再接马，轮牧趁内道空档入厩。")],
        31, 11.4, 65)
    p.bar(p.r-196, p.b-53, 80, 10)


def yard_sweep(p):
    m, c, y = p.page.m, p.page.m.c, p.page.m.y
    a = Plan(p, 80, p.x+212, p.y+139-85*12.5, "D_NG")
    a.axes([0, 19.5, 46, 52, 69, 90.5], [85, 96, 102, 114, 126, 143, 155, 171], False, 9.2, 16, leftoff=93)
    a.band([(0, 129), (0, 176.5)], 6, SAND, COPPER, .84)
    yard_surface(a, y)
    a.box(y.box, NIL, INK, 1.45, "7 4", "parcel")
    # 先铺进车，再铺两种出场。重合部分用不同色轴线复描。
    colors = {"S入": ("#bedfd7", TEAL), "N入": ("#dcebe7", "#577f72"),
              "N出": ("#f7dfb3", COPPER), "S出": ("#efcaba", RED)}
    for k, (fill, col) in colors.items():
        move = copy.copy(y.routes[k])
        move.parts = []
        for poses, radius, loss in y.routes[k].parts:
            poses = [pt for pt in poses if pt[1] <= y.line+EPS]
            if len(poses) >= 2:
                move.parts.append((poses, radius, loss))
        move.end = move.parts[-1][0][-1]
        a.sweep(move, fill, col, 16, False, 1.3)
    for k, (_, col) in colors.items():
        a.line([pt for pt in y.routes[k].points(8) if pt[1] <= y.line+EPS], col, 1.45,
               "7 4" if k.endswith("出") else "3 3", "route")
    a.place_items(2, types={"SHED", "TACK", "EDGE", "SG", "PAD", "TOKEN"})
    for key, pose in y.park.items():
        a.car(pose, RED if key == "S" else COPPER)
    # 最不利姿态保留在真实发生点。
    for tag, rec, color in (("甲", y.clear["N入"], TEAL), ("乙", y.other["S出"], RED),
                            ("丙", y.clear["S出"], COPPER)):
        a.poly(hull(rec[2], y.body), NIL, color, 1.9, "5 2", "sweep")
        a.tag(rec[2], tag, 12, color, leader=True, travel=89, priority=0)
    for x, v, r in [(69, 114, 12), (12, 126, 12)]:
        a.dot((x, v), .2, INK, NIL)
        a.line([(x, v), (x+r, v)], INK, .95, "5 3", "dim")
        a.tag((x+6, v-1.5), "R12", 11, INK)
    for pos, text, col in [((57, 89), "东车棚", INK), ((30, 89), "鞍辔库", INK),
                           ((51, 95), "N 待发", COPPER), ((51, 128), "S 进车", RED),
                           ((19.5, 110), "西口 8000", RED), ((1, 152), "南门", INK),
                           ((-1, 171), "I53", RED), ((30, 114), "卸驾过道", VIOLET)]:
        a.tag(pos, text, 12, col, travel=77, leader=True)
    a.line([(-3, 171), (3, 171)], RED, 2, role="face")
    p.bar(p.x+488, p.y+1215, 80, 10)
    # 只标车辆控制外包，轮轴为运动基点，不凭造型补造正式礼制参数。
    cx, base = p.x+606, p.y+1108
    p.text(p.x+468, p.y+936, "礼车控制外廓  /  轴基点与南门限界  1∶50", 13.2, INK, "start", True)
    p.box(cx-70, base-96, 180, 96, "#f9efd4", COPPER, 1.1, "6 2", "clear")
    p.line([(cx-70, base), (cx+110, base)], INK, 1.2)
    p.line([(cx, base-103), (cx, base+4)], RED, 1, "5 2", "axis")
    p.circle(cx, base-14, 14, NIL, COPPER, 1.45)
    p.circle(cx, base-14, 2.5, COPPER, INK, .61)
    p.arrow((cx+15, base-39), (cx+96, base-39), RED, 7)
    p.text(cx+55, base-62, "前向", 11, COPPER, bold=True)
    p.dim(cx-70, cx, base+24, "3500", ref=base+6, size=10)
    p.dim(cx, cx+110, base+24, "5500", ref=base+6, size=10)
    p.dim(cx-70, cx+110, base+51, "9000", ref=base+24, size=10)
    p.dim(base-96, base, cx-80, "4800", True, size=10)
    cx += 283
    for sign in (-1, 1):
        p.box(cx+sign*68-8, base-130, 16, 130, STONEF, INK, .95)
    p.box(cx-76, base-144, 152, 14, ROCK, INK, 1.)
    p.box(cx-32, base-96, 64, 96, SAND, COPPER, 1.1)
    p.box(cx-32, base-105, 64, 9, LILAC, VIOLET, .94)
    p.text(cx, base-44, "礼车", 11, COPPER, bold=True)
    p.dim(cx-32, cx+32, base+24, "3200", ref=base+6, size=10)
    p.dim(cx-60, cx+60, base+51, "6000", ref=base+6, size=10)
    p.dim(base-130, base, cx-84, "6500", True, size=10)
    p.rows(p.x+1000, p.y+968, 340, [
        ("轴点", "朝向向东为 0°，向南 90°。"),
        ("侧余", "直行每侧净 1400。"),
        ("紫带", "俯仰附加 450。"),
        ("顶余", "6500 − 4800 − 450 = 1250。"),
        ("停位", f"两车停稳相隔 {y.park_gap:.2f} m。"),
        ("放车", "轴点过线后，车尾尚余 3500。")], 33, 11.6, 65)
    # 与 I53 同轴的纵坡，横向以累计平距计，竖向按 +20 到 +26 展开。
    x, top = p.x+1505, p.y+105
    p.text(x, top, "四条全程扫掠  /  另一车按实停位占用", 14.3, INK, "start", True)
    rows = [["工况", "平距 m", "姿态数", "固定余 m", "车间余 m"]]
    for name, run in y.routes.items():
        rows.append([name, f"{run.distance:.3f}", str(len(run.points())), f"{y.clear[name][0]:.3f}",
                     f"{y.other[name][0]:.3f}"])
    p.table(x, top+31, [75, 108, 96, 130, 123], rows, 35, 11.8)
    p.rows(x, top+247, 533, [
        ("甲", f"北位来车回转，距车棚 ≥ {y.clear['N入'][0]:.3f} m。"),
        ("乙", f"南位先出，绕北车时余 ≥ {y.other['S出'][0]:.3f} m。"),
        ("丙", f"西出南折，距外缘 ≥ {y.clear['S出'][0]:.3f} m。"),
        ("车体", "前悬 5500 / 后悬 3500，宽 3200，高 4800。"),
        ("车位", "N 朝西，S 朝东。各净 12000 × 6000。"),
        ("行驶", "全程前进，轴半径 12000，步长 ≤ 40。"),
        ("修正", "每段扣半步角点速度界，最大 29.54 mm。"),
        ("图例", "青入，赭为 N 出，朱为 S 出。虚框标姿态。")],
        36, 11.3, 64)
    p.text(x, top+565, "C—C   监内主道至 I07  /  横纵 m", 13.6, INK, "start", True)
    profile(p, (x+44, top+633, 466, 148), y.grade,
            ["北门", "", "长厩", "", "场口", "", "", "南门", "", "I07"], COPPER, fs=9.3)
    p.rows(x, top+855, 524, [
        ("坡折", "场坪 +21 至南门 +20，20 m 降 1 m。"),
        ("南门", "道路净 6000，扣俯仰 450，顶余 1250。"),
        ("放行", "坡上仅一车，整车离坡才交牌。"),
        ("上端", "两位均满留牌，先清场再放上坡车。"),
        ("让道", "车身全入场，方可向西过道入客厩。"),
        ("闭锁", "无牌即留场，不借试马场绕行。"),
        ("界限", "到 I07 交接，坡下回车场由 TG-E 复验。")],
        36, 11.6, 67)
    p.text(p.x+76, p.b-57, "双车停放不等于坡上会车。两车同时在场时，西口、南门、放车线仍依次单放。",
           13, RED, "start", True)


def hydraulic_detail(p):
    m, c, w = p.page.m, p.page.m.c, p.page.m.rain
    a = Plan(p, 160, p.x+1060, p.y+113-2*6.25, "D_NG")
    p.text(p.x+38, p.y+81, "给排水平面  /  1∶160", 13.7, INK, "start", True)
    for k in ("D_BARN", "D_MED", "D_GUEST", "D_WASH"):
        a.box(a.plot(k), PALE, ROCK, .76, "7 4")
    for tag, rect, _, _, _ in m.h.rows:
        a.box(rect, "#fff7e4", INK, .82)
        a.roomtag(rect, tag, 10.2)
    a.line([(-122, 0), (-122, 133), (-99, 133), (-99, 155), (-13, 155)], INK, 2.5)
    a.line([(-92.85, 2), a.pt("STORE")], BLUE, 2.2, role="pipe")
    for key in ("CLEAN", "MED", "WASH", "DIRTY"):
        seq = c.runs[key]
        if key == "CLEAN":
            seq = sub(seq, "STORE", "TROUGH")
        a.trace([a.pt(k) for k in seq], RED if key == "DIRTY" else BLUE, 2.2,
                None if key == "DIRTY" else "6 2")
    a.place_items(2, types={"PIPE"})
    for key, pts in w.branches.items():
        a.trace(pts, BLUE if key == "提筒井" else TEAL, 1.48, "4 3")
    a.place_items(2, types={"BASIN", "TAP", "HEAD", "WASH"})
    a.line([a.pt("WASH_TAP"), a.pt("DRAIN")], COPPER, 1.2, "1 5", "dim")
    for pt, name, color in [
        (a.pt("STORE"), "蓄水池 +22", BLUE), (a.pt("BARN_W"), "分槽渠", BLUE),
        (w.lift, "提筒  +26.40", TEAL), (a.pt("VET"), "医馆取水", BLUE),
        (a.pt("TROUGH"), "低井 +20.90", BLUE), (a.pt("WASH_TAP"), "清口", BLUE),
        (a.pt("DRAIN"), "排沟", RED), (a.pt("SAND"), "沉沙池", RED),
        (a.pt("TREAT"), "封闭净水塘", RED), ((-68, 84), "马医馆", INK),
        ((-95, 129), "墙下独涵", RED), ((-17, 89), "独送客厩", TEAL)]:
        a.tag(pt, name, 11, color, travel=75, leader=True)
    p.north(p.x+120, p.y+193, 1.3)
    p.bar(p.x+90, p.b-121, 160, 20)
    p.rows(p.x+320, p.b-213, 670, [
        ("低位", "低井经 32 m 浸没管接东端提筒，水位 +20.90。横巷不立井。"),
        ("提水", f"三厩提升 {w.rise:.2f} m，马医提升 {w.vet_rise:.2f} m。无提筒即停供。"),
        ("分管", "高箱以 Ø160 洁管分至厩端，管底入地，立支管出槽。"),
        ("隔离", "静厩独槽、马医独盂。洗马另有净管，专口断开。"),
        ("界线", "蓝为低位清供，绿为提水后管，朱为洗马排沟。")],
        33, 11.7, 75)
    x, y = p.x+1080, p.y+100
    p.text(x, y, "D—D   分槽渠低井、提筒及端槽  /  1∶50 折剖", 14, INK, "start", True)
    # 清供低井与厩台，各水平段分开表示，竖向按同一尺。
    X = x+84
    Y = lambda z: y+180+(24-z)*20
    section_ground(p, X-38, Y(24), 325)
    p.box(X, Y(26.22), 26, (26.22-20.9)*20, "#f4e6c6", INK, 1.1)
    p.box(X-3, Y(27.12), 32, 18, WATERF, INK, 1.25)
    p.box(X-42, Y(20.9), 68, 14, WATERF, BLUE, 1.05)
    p.line([(X-41, Y(21.2)), (X-2, Y(21.2))], RED, .85, "4 3", "flood")
    p.arrow((X+13, Y(20.9)), (X+13, Y(26.2)), TEAL, 6, True)
    p.line([(X+29, Y(26.4)), (X+49, Y(26.4)), (X+49, Y(23.35)),
            (X+226, Y(23.35)), (X+226, Y(25.15)), (X+246, Y(25.15))], TEAL, 2.25, role="pipe")
    p.box(X+236, Y(24.92), 16, .92*20, WATERF, BLUE, 1.25)
    p.box(X+252, Y(28.8), 7, 4.8*20, INK, INK)
    p.dim(Y(26.4), Y(20.9), X+103, "5500", True, shift=-26)
    p.datum(X-6, Y(27.12), "+27.12", -1)
    p.datum(X+269, Y(24), "+24.00")
    p.datum(X+34, Y(20.9), "+20.90")
    p.text(X+185, Y(27.1), "工作水面 +26.40", 10.6, TEAL)
    p.text(X+169, Y(22.25), "端管 Ø160", 10.5, TEAL)
    p.rows(x+446, y+73, 497, [
        ("槽口", "高箱底 +26.22，槽唇高 920，末端高出槽唇 230。"),
        ("用水", "槽水不回流。静厩器具独用，污具不返清井。"),
        ("洗马", "由分槽渠另引至净嘴，不经高箱饮槽。"),
        ("落差", "水位为总控静态工况，未折算流量及沿程损失。")],
        41, 11.8, 69)
    p.line([(x, y+320), (p.r-42, y+320)], GRID, .8, role="frame")
    p.text(x, y+354, "E—E   洗马净嘴与排沟  /  1∶40", 14, INK, "start", True)
    X = x+73
    Y = lambda z: y+530+(19-z)*25
    section_ground(p, X-25, Y(19), 333)
    p.line([(X-20, Y(20.2)), (X, Y(20.2)), (X, Y(19.6))], BLUE, 6, role="pipe")
    p.line([(X, Y(19.6)), (X+120, Y(19.6))], BLUE, .8, "5 4", "dim")
    p.box(X+232.5, Y(19), 35, 35, WHITE, INK, 1.15)
    p.box(X+232.5, Y(18.3), 35, 17.5, "#e4be98", RED, .83)
    p.line([(X+160, Y(18.7)), (X+268, Y(18.7))], RED, .75, "5 3", "flood")
    p.dim(Y(19.6), Y(18.7), X+145, "900", True, size=8.6, shift=-10)
    p.dim(X, X+250, Y(21.8), "10 000  /  不连管", size=10)
    p.datum(X-29, Y(19.6), "+19.60", -1)
    p.datum(X+273, Y(18.7), "+18.70")
    p.text(X+61, Y(17.4), "敞坪 +19.00", 10, COPPER)
    p.rows(x+446, y+410, 500, [
        ("断空", f"下唇 +19.60 减汛位 +18.70 为 {w.air:.3f} m。"),
        ("限值", "要求 ≥ 600，另余 300。清水只落入洗马用具。"),
        ("平隔", f"W3 与 W4 槽边最近 {w.banks['W3'][0]:.3f} m，限值 6 m。"),
        ("独排", "冲洗后入排沟，再至沉沙池，不设回水管。")],
        41, 11.8, 69)
    p.line([(x, y+621), (p.r-42, y+621)], GRID, .8, role="frame")
    p.text(x, y+657, "F—F   墙外净水塘  /  1∶50  封闭盆地", 14, INK, "start", True)
    X = x+52
    Y = lambda z: y+781+(16-z)*20
    p.poly([(X-24, Y(14.5)), (X-16, Y(16)), (X, Y(16)), (X, Y(11)), (X+360, Y(11)),
            (X+360, Y(16)), (X+376, Y(16)), (X+385, Y(14)), (X+385, Y(10)),
            (X-24, Y(10))], STONEF, INK, 1.36, role="section")
    p.box(X, Y(14), 360, 60, "#eed1ac", RED, .85)
    p.line([(X, Y(14.8)), (X+360, Y(14.8))], RED, .96, "5 3", "flood")
    p.dim(X, X+360, Y(17.7), "18 000", size=9.7)
    p.dim(Y(16), Y(14.8), X+75, "1200", True, size=8.7)
    p.text(X+201, Y(12.7), "常水 +14.00   /   底 +11.00", 11, INK)
    p.datum(X+366, Y(16), "+16.00")
    p.text(X+225, Y(15.42), "汛位 +14.80", 9.5, RED)
    p.rows(x+516, y+724, 425, [
        ("塘堤", "最高水位距堤顶 1200。"),
        ("处置", "满塘停洗，清运。不得溢流。"),
        ("下游", "封底、封边，无出水口。"),
        ("复验", "改来水量、堤高、床底后重算。")],
        38, 11.7, 72)
    p.table(x, p.b-245, [196, 230, 220, 260],
            [["隔离对象", "水边净距 m", "距净水塘 m", "限值 m（塘）"]]+
            [[tag, f"{w.banks[group][0]:.3f}", f"{w.ponds[key]:.3f}", str(limit)]
             for tag, group, key, limit in [("W3 饮马塘", "W3", "DRINK", 150),
                       ("W5 翠水泉", "W5", "GREEN_SRC", 140), ("W6 桃园泉", "W6", "PEACH_SRC", 140)]],
            37, 12.4)
    p.text(x, p.b-55, "第二列量两水系通长最近边。第三列只量独泉或塘的外缘。", 11.5, MUTED, "start")


def sheet2(m):
    q = Page(m, 2, 4230, 4115, "御马监  ·  分厩与车驾", "全院揭顶   /   二十八栏、隔离值守、双车扫掠与清污分流",
             "CIV 驿监    /    01 全院    02 白义    03 五厩    04 正堂与南门    05 套车场    06 给排水")
    yard_plan(q.panel("01", (25, 137, 3000, 2470), "御马监全院  /  北门轴为局部零点，东正南正", "1∶80",
                      "轴 6 / A 对 D_NG   ·   牵行左右绕厩，监署在东，车出南门   ·   门扇按全开位置，点划线为屋檐投影"))
    white_detail(q.panel("02", (3045, 137, 1160, 910), "白义（挟翼）  /  北出、回身与牧门", "1∶50"))
    stable_sections(q.panel("03", (3045, 1067, 1160, 790), "A1 至 A5   五处厩舍独立剖面与御厩展开", "1∶80"))
    office_sections(q.panel("04", (3045, 1877, 1160, 730), "监署与南门  /  立面、纵剖、限界", "1∶80"))
    yard_sweep(q.panel("05", (25, 2627, 2080, 1383), "套车场  /  靠棚待发、南半进车与 I53 放车线", "1∶80",
                       "西口一次只放一车   ·   实色为车体扫掠，虚线为轴轨   ·   甲乙丙为最不利姿态"))
    hydraulic_detail(q.panel("06", (2125, 2627, 2080, 1383), "W3 供水与 W4 独立排沟  /  管网、断空、沉沙及封闭塘", "分图示尺"))
    return q


# ---------- TG-D-003 ----------

def post_plan(p):
    m, c, d = p.page.m, p.page.m.c, p.page.m.relay
    a = Plan(p, 80, p.x+668, p.y+630, "D_POST")
    a.box(a.plot("D_POST"), "#f4f0e2", NIL)
    a.axes([-36, -30, -17, -9, 0, 9, 17, 30, 36], [-29, -24, -15, 3, 10, 22, 29], False, 9, first_shift=19)
    for i in range(10):
        u = -30+6*i
        p.dim(a.x(u), a.x(u+6), a.y(-33.2), "6000", ref=a.y(-32.5), size=8.5)
    a.band([a.pt(k) for k in ("H11", "ELBOW", "NORTH_D", "POST_DITCH", "POST_CUL")]+
           [mix(a.pt("POST_CUL"), a.pt("STORE"), 12/26)],
           2, WATERF, BLUE, 1.1, True, role="water")
    a.band([(-47, 53), (-19, 53), (18, 48), (48, 42), (59, 42)], 8, SAND, COPPER, 1.25)
    a.band([(-17, 30), (-17, d.stops[0][1])], 5, SAND, COPPER, .95)
    a.band([(17, 30), (17, d.stops[1][1])], 5, SAND, COPPER, .95)
    a.place_items(1, types={"CUL"})
    a.line([c.shift("D_POST", pt, -1)[:2] for pt in m.spans.cul_axis], BLUE, 1.6, "6 3", "water")
    a.band(d.herd[:6]+[(-47, 45)], 4, SEAF, TEAL, 1.18, True)
    a.sweep(d.run, "#f4deae", RED, 10, False, 1.8)
    a.place_items(3, parents={"D_POST"})
    a.line(d.run.points(10), RED, 1.72, "8 4", "lead")
    a.trace([(-17, 43), (-17, 11)], RED, 1.55)
    a.trace([(17, 12), (17, 40)], RED, 1.55)
    a.trace([(-21, -11), (-7, -11), (-7, -5.6)], COPPER, 1.5, "5 3")
    a.trace([(21, -11), (7, -11), (7, -5.6)], COPPER, 1.5, "5 3")
    a.line([(-22, -15), (-22, 18)], TEAL, .8, "6 3", "field")
    for i in range(10):
        a.tag((-27+6*i, -19.1), f"驿 {i+1:02}", 10, TEAL if i < 2 else INK, travel=12)
    for pos, name, col in [
        ((0, -27), "院北  /  驿马长厩", INK), ((-26, 5), "西侧牵牧", TEAL),
        ((-32, 22), "西墙牧门", TEAL), ((-40, 43), "下桥孔", TEAL),
        ((-17, 31), "西门  /  入驿", RED), ((17, 31), "东门  /  出驿", RED),
        ((-7, -3), "退马", COPPER), ((7, -3), "备马", COPPER), ((0, 3), "换乘", RED),
        ((0, 13.5), "急文值房", INK), ((-6, 14), "漏刻", COPPER), ((0, 16), "符节案", COPPER),
        ((7, 16), "急递架", COPPER), ((-5, 19), "簿桌", COPPER), ((20, -38), "W3 北渠", BLUE),
        ((48, 41), "石涵", BLUE), ((42, 20), "驿传间", BLUE), ((-44, 26), "H11", BLUE),
        ((-7, 50), "驿道  +26.00", COPPER), ((37, 48), "至传舍", COPPER)]:
        a.tag(pos, name, 12.2, col, leader=True, travel=75, minfont=9.6)
    a.section((1.25, -28), (1.25, 26), "A")
    a.section((-12, 16), (12, 16), "D")
    p.north(p.x+74, p.y+136, 1.15)
    p.bar(p.x+76, p.b-71, 80, 10)
    p.rows(p.x+286, p.b-121, p.w-322, [
        ("东行", "急文由西门牵入，退马、验符、换乘后东出。两门净宽各 4800，开扇贴侧，全程 X 不回折。"),
        ("下牧", f"西墙退进 6000，斜口提栅底 +31.60，最不利净高 {d.gate_clear:.3f} m。两股牵行净隔 ≥ {d.sep:.3f} m。"),
        ("水线", "H11 入清渠，从院西外折至北墙，转南出驿传间。石涵口在换乘道以东，详 05。")],
        32, 12.2, 77)


def host_plan(p):
    m, c = p.page.m, p.page.m.c
    a = Plan(p, 80, p.x+934, p.y+594, "D_HOST")
    a.box(a.plot("D_HOST"), "#f6f1e3", NIL)
    a.axes([-62, -57, -43, -27, -19, 0, 19, 27, 57, 62], [-28.5, -23, -15, -9, 0, 9, 18, 23, 28.5],
           False, 9.7, 14, total_shift=-104)
    a.band([(-70, 41), (70, 41)], 8, SAND, COPPER, .95, False)
    a.band([(0, 24), (0, 41), (0, 55)], 8, SAND, COPPER, .95)
    a.band([(0, 24), (0, -16)], 5.4, "#f4ead2", COPPER, .7)
    for xx in (-23, 23):
        a.band([(xx, -19), (xx, 21)], 4.8, "#f4ead2", COPPER, .7)
    a.band([(-23, 9), (23, 9)], 3.2, "#f4ead2", COPPER, .7)
    a.band([(-23, -18), (23, -18)], 4, "#f4ead2", COPPER, .7)
    a.place_items(3, parents={"D_HOST"})
    a.place_items(2, types={"NG"}, skip={"table"})
    a.trace([(0, 41), (0, 20), (0, 9), (0, -11), (0, -18)], RED, 1.52, "7 3")
    for sign in (-1, 1):
        a.trace([(0, 11.9), (11.5*sign, 11.9), (11.5*sign, 9), (23*sign, 9),
                 (23*sign, 0), (31*sign, 0)], TEAL, 1.44, "7 4")
    a.line([(0, 41), (0, 58.4)], RED, 1.7, "8 3 1 3", "axis")
    a.line([(-4, 55), (4, 55)], RED, 1.7, role="face")
    for j, v in enumerate((-16, 0, 16)):
        name = "甲乙丙"[j]
        for xy, label, col in [((-50.4, v), "内寝 "+name, VIOLET),
                               ((-35, v+.5), "来使客舍 "+name, INK),
                               ((42, v-.2), "随从房 "+name, INK)]:
            a.tag(xy, label, 12.3, col, travel=58)
        a.tag((-53, v-3.5), "卧榻", 9.1, COPPER, leader=True, travel=40)
    for pos, name, col in [
        ((0, -19.5), "后院候旨廊", INK), ((-12, -21.5), "西榻", COPPER),
        ((12, -21.5), "东榻", COPPER), ((-4, -7), "候旨庭", TEAL),
        ((0, 4), "迎宾堂", INK), ((-5.5, 9), "登记案", COPPER),
        ((6, 9), "辨伪台", COPPER), ((12.4, 1.4), "存牒柜", COPPER),
        ((-22, 20), "西翼", VIOLET), ((23, 20), "东翼", TEAL),
        ((1, 27.8), "传舍南正门", RED), ((-34, 41), "西往天厩驿", COPPER),
        ((32, 41), "驿道向东  /  文昌", COPPER),
        ((0, 41), "POST_E", RED), ((0, 55), "御马监北门  +26.00", RED)]:
        a.tag(pos, name, 13, col, travel=92, minfont=10, leader=True)
    p.dim(a.y(28.5), a.y(55), a.x(63), "26 500", True, size=11.3)
    a.section((1, -25), (1, 23), "B")
    a.section((-58, -3), (-26, -3), "C")
    a.section((-22, 9), (22, 9), "E")
    a.section((-52, -9), (-52, 9), "F")
    a.section((25, -4), (59, -4), "G")
    p.north(p.x+71, p.y+134, 1.15)
    p.bar(p.x+81, p.b-135, 80, 10)
    p.rows(p.x+90, p.b-89, 1670, [
        ("迎使", "正门轴 X = −560，馆门中线至监北门中线 26.50 m。跨驿道先入堂，西案登记、东台辨信物，再按身份分往两翼。"),
        ("留馆", "来使每套单独开门，外间会客、内寝收行笥。随从分房。传旨从前堂至后廊，不必穿过客房。")],
        37, 13, 95)


def underpass_plan(p):
    m, c, d = p.page.m, p.page.m.c, p.page.m.relay
    a = Plan(p, 100, p.x+286+8290, p.y+165+8270)
    creek = c.route("CREEK")
    a.band([(-856, -799), *c.route("POST")[4:7], (-704, -799.405)], 8, SAND, COPPER, 1.1)
    a.band(c.wet("BROOK")[:2]+[mix(c.ref("POST_BR"), c.ref("FIELD"), .2)],
           5, WATERF, BLUE, .95, True, role="water")
    a.band(creek, 4, SEAF, TEAL, 1, True)
    a.trace(creek, TEAL, 1.2, "6 3")
    a.box(c.box("D_STONE"), NIL, INK, 1.2, "8 3")
    for name, rect in m.spans.masonry.items():
        a.box(rect, STONEF, INK, 1)
    # 西墙台阶式退口与北渠转角。
    path = [c.shift("D_POST", q[:2]) for q in d.herd[1:4]]
    a.band(path, 4, SEAF, TEAL, 1, True)
    a.line([(-724, -834), (-724, -832), (-718, -832)], INK, 3.7)
    a.line([(-718, -824.5), (-718, -823), (-704, -823)], INK, 3.7)
    a.band([a.pt("H11"), a.pt("ELBOW"), (-728, -834)], 2, WATERF, BLUE, 1, True, role="water")
    # 西门换马在另一侧，交点单独圈出。
    a.band([(-705, -823), (-705, c.ref("D_POST")[1]+d.stops[0][1])], 4.8, SAND, COPPER, 1)
    a.dot(a.pt("I37"), 1.0, WHITE, RED, 1, "face")
    for xy, name, col in [
        (a.pt("POST_BR"), "西孔 W3", BLUE), (a.pt("I37"), "东孔 I37", TEAL),
        (a.pt("H08"), "H08", BLUE), (a.pt("H11"), "H11", BLUE),
        (creek[0], "退入西墙", TEAL), (creek[1], "+22.50", TEAL), (creek[2], "+21.00", TEAL),
        (creek[3], "+19.00", TEAL), (creek[-1], "北牧区  +18", MOSS),
        ((-778, -799), "驿道净 8000  /  +26.00", COPPER), ((-778, -807), "牧道净 4000  /  沿溪东岸西行", TEAL),
        ((-705, -816), "入驿", RED), ((-792, -791), "平行段净隔 2000", RED)]:
        a.tag(xy, name, 11.6, col, leader=True, travel=123, minfont=9)
    p.dim(a.x(-829), a.x(-731), a.y(-813), "98 000  /  落差 2000", size=10.6)
    p.north(p.x+383, p.y+122, 1.05)
    p.bar(p.x+1010, p.b-109, 100, 10)
    p.rows(p.x+470, p.y+575, 792, [
        ("换乘", f"西入东出的轴行程 {d.run.distance:.3f} m。最近门扇 ≥ {d.hit[0]:.3f} m。"),
        ("牧群", f"逐匹牵引，4 m 道内全向包络半径 {d.rad:.3f} m，尚余 {d.margin:.3f} m。"),
        ("桥下", "不在车面过街。东孔穿越后下至北牧门，两孔详剖见 001。")], 31, 11.7, 75)
    p.text(p.x+37, p.b-43, "上游清渠只在驿西外向北折，距牧道外缘至少 1.881 m。入口受控步牵，不作驰行坡道。",
           11.7, MUTED, "start")


def post_elevations(p):
    x, y = p.x+129, p.y+256
    p.text(p.x+30, p.y+82, "天厩驿  /  驿马长厩南面", 14.2, TEAL, "start", True)
    timber(p, x, y, 80, list(range(0, 61, 6)), 4.8, 8.6, 1, 26, False,
           {i: 3.6 for i in range(10)}, .32, True, "stable", stall_h=2.15)
    p.text(p.x+1020, p.y+82, "传舍  /  迎宾堂南面", 14.2, TEAL, "start", True)
    timber(p, p.x+1140, y, 80, [-19, -15, -6, 6, 15, 19], 4.8, 10, 1.5, 26,
           False, {2: 5.4}, columns=[-15, -6, 6, 15], col=.46, post_base=.8, floor_size=(38.48, .32))
    p.line([(p.x+25, p.y+355), (p.r-25, p.y+355)], GRID, .76, role="frame")
    p.text(p.x+28, p.y+390, "A—A   北厩与漏刻值房  /  南北折剖", 13.6, INK, "start", True)
    p.text(p.x+992, p.y+390, "B—B   候旨廊、后庭与迎宾堂", 13.6, INK, "start", True)
    y = p.y+575
    timber(p, x, y, 80, [0, 9], 4.8, 8.6, 1, 26, True, col=.32,
           mode="stable", call=False, stall_h=2.15)
    room_section(p, x+34*12.5, y, "CLOCK", "y", 1.25, [10, 22],
                 want=("符节验印案", "勘合铜印匣", "门楣"))
    for k, gap, origin in [(25, 9, x), (15, 9, p.x+1099)]:
        u, v = origin+gap*12.5, origin+(gap+k)*12.5
        p.line([(u+16, y), (v-16, y)], INK, 1.2, role="section")
        p.text((u+v)/2, y+36, f"{k} 000", 10, COPPER, bold=True)
    x = p.x+1099
    room_section(p, x, y, "WAIT", "y", 1, [-24, -15], call=False, want=("北墙",))
    room_section(p, x+24*12.5, y, "LOBBY", "y", 1, [0, 3, 15, 18], want=("门楣",))
    p.rows(p.x+30, p.b-105, 1540, [
        ("驿院", "院北厩地坪 +26.00，梁下 +30.80。院南值房北向开门，南墙两门净高 4600，商旅不穿西牧口。"),
        ("传舍", "正门净 6000 × 4500，堂南门净 5400 × 3600。前堂和候旨廊分别切顶，后庭宽向保留传旨位。")],
        34, 12, 84)
    p.bar(p.r-199, p.b-55, 80, 10)


def culvert_profile(p):
    m, c = p.page.m, p.page.m.c
    x, y = p.x+436, p.y+237
    p.text(p.x+30, p.y+79, "牧道全坡  /  院内牵行起点至草场北门", 13.4, INK, "start", True)
    profile(p, (p.x+69, p.y+137, p.w-145, 114), m.relay.down,
            ["厩", "", "", "牧口", "", "东岸", "孔北", "I37", "草场"], TEAL, fs=10.2)
    p.text(p.x+32, p.y+321, "驿传间石涵  /  1∶50  顺水纵剖", 13, INK, "start", True)
    # 宽 2.60，厚 1，北 6 + 斜出 10。顺水剖取实际斜交投影，非横路净宽。
    z = lambda h: p.y+445+(25-h)*20
    u, s = p.x+87, m.spans
    p.box(u, z(26), 320, 20, STONEF, INK, 1.4)
    p.line([(u+120, z(25)), (u+120, z(26))], RED, 1.25, role="section")
    points = sorted(q[1][1] for side in ruled(c.route("POST"), 4) for a, b in edges(side)
                    for i, j in edges(s.cul_axis) if (q := intersection(a, b, i, j)))
    proj = [u+120+(v+810)*20*(1 if v <= -810 else 10/(s.cul_axis[-1][1]+810)) for v in points]
    for q in proj:
        p.box(q-1.5, z(26.4), 3, 8, ROCK, INK, .6)
    p.dim(*proj, z(28.5), f"斜交投影  {round((proj[1]-proj[0])*50)}", ref=z(26.8), size=9)
    def level(field):
        get = (lambda key: c.n(key, field)) if field else c.z
        v0 = get("POST_CUL")
        return [(u+120+d*20, z(v0+abs(d)*(get(k)-v0)/dist(c.ref(k), c.ref("POST_CUL")) if d else v0))
                for k, d in [("POST_DITCH", -7.3), ("POST_CUL", 0), ("STORE", 11.2)]]
    p.line(level("flood_m"), RED, .85, "5 3", "flood")
    p.poly(level(None)+level("bed_m")[::-1], WATERF, BLUE, .96, role="water")
    p.dim(z(25), z(23.6), u+120, "1400", True, size=8.8)
    p.datum(u+329, z(26), 26)
    p.datum(u-6, z(25), 25, -1)
    for x1, x2, name in [(u, u+120, "6000"), (u+120, u+320, "10 000")]:
        p.dim(x1, x2, z(19.6), name, ref=z(21), size=9.5)
    p.text(u+155, p.b-49, "北  →  POST_CUL 折向西南  →  蓄水池", 10.5, BLUE)
    x = p.x+513
    p.text(x, p.y+321, "横断  /  1∶50", 13, INK, "start", True)
    p.box(x, z(26), 80, 20, STONEF, INK, 1.2)
    for off in (0, 66):
        p.box(x+off, z(25), 14, 80, STONEF, INK, .9)
    p.box(x+20, z(23), 40, 20, WATERF, BLUE, .8)
    p.line([(x+14, z(23.6)), (x+66, z(23.6))], RED, .9, "4 3", "flood")
    p.dim(x+14, x+66, z(20), "2600", size=8.5)
    p.rows(p.x+683, p.y+352, p.w-722, [
        ("桥孔", "主溪走西孔。牧道走东孔，净高 5800。"),
        ("坡段", f"陡处 {m.relay.maxgrade:.3f}%，逐匹牵行。I37 后下坡 4.167%。"),
        ("清渠", "北墙外净带 2000，涵底 +22.00，常水 +23.00，汛 +23.60。"),
        ("盖板", f"板底 +25.00，中线余 1.400 m。上游端保守余 {m.spans.cul_edge:.3f} m。"),
        ("支路", "出涵到低池 +22.00。饮槽提水与洗马断空见 002 之 06。"),
        ("涵壁", f"折口按毫米裁角。水边至壁 ≥ {s.bore_placed*1000:.1f} mm，两端超出车道 ≥ {s.mouth_margin:.3f} m。")],
        40, 12.1, 80)


def suites_detail(p):
    p.text(p.x+32, p.y+83, "C—C   西翼来使独套  /  外间与内寝", 13.7, INK, "start", True)
    room_section(p, p.x+120, p.y+257, "SUITE", "x", -3, [-57, -43, -27],
                 room="使馆乙", want=("内寝隔", "套间卧榻", "外间客案"))
    p.rows(p.x+636, p.y+112, p.w-695, [
        ("客舍", "甲乙丙三套分门。每套 30 × 14 m，内外以 320 厚隔墙分开，内门净宽 3000。"),
        ("随从", "房列在东，每间北壁设榻，南摆共几。登记、辨伪与存牒均留在迎宾堂。"),
        ("候旨", "后廊八柱七间，开间 6000。中间留空，西东分榻，太微来人不必穿寝。"),
        ("视线", "套间各自控顶。闭门阻断视线和拾取，打开内门才看内寝。"),
        ("构造", "院墙实厚 500，迎宾堂厚 480，客房厚 420。普通门全开净 3200 × 3600。")],
        38, 12.1, 85)
    p.line([(p.x+30, p.y+351), (p.r-30, p.y+351)], GRID, .78, role="frame")
    p.text(p.x+33, p.y+386, "陈设正侧投影  /  1∶20", 13, INK, "start", True)
    object_view(p, p.x+112, p.y+580, 20, (4200, 1150, 920), "符节验印案", "table")
    object_view(p, p.x+572, p.y+580, 20, (5600, 1150, 920), "来使登记长案", "table")
    object_view(p, p.x+1091, p.y+580, 20, (4600, 1350, 1000), "传舍辨伪台", "table")
    object_view(p, p.x+1555, p.y+580, 20, (4000, 550, 2400), "验毕存牒柜", "rack")


def post_sections(p):
    """补齐两院平面上的 D 至 G 剖切，与 A 至 C 形成正交复核。"""
    for off in (707, 1728, 2456):
        p.line([(p.x+off, p.y+70), (p.x+off, p.b-25)], GRID, .8, role="frame")
    for off, label, detail in [
            (35, "D—D   漏刻值房  /  西至东", "剖过验印案与章匣。西侧漏刻投影，东侧急文架避门。"),
            (755, "E—E   迎宾堂  /  西至东", "来使由南门进，西案登记、东台辨伪。两端通往客舍和随从房。"),
            (1773, "F—F   乙套内寝  /  北至南", "北侧卧榻与南侧行笥架，内门见 C—C。"),
            (2503, "G—G   乙套随从房  /  西至东", "北排四榻分别剖切。两翼独立开门、分组切顶。")]:
        p.text(p.x+off, p.y+84, label, 14, TEAL, "start", True)
        p.text(p.x+off, p.b-43, detail, 12.3, INK, "start")
    base = p.y+269
    room_section(p, p.x+203, base, "CLOCK", "x", 16, [-9, 0, 9],
                 want=("符节验印案", "勘合铜印匣", "分路架"))
    room_section(p, p.x+944, base, "LOBBY", "x", 9, [-19, -15, -6, 6, 15, 19],
                 want=("登记长案", "辨伪台", "照鉴", "西门楣", "东门楣"))
    room_section(p, p.x+1971, base, "SUITE", "y", -52, [-7, 0, 7], room="使馆乙",
                 want=("套间卧榻",))
    room_section(p, p.x+2667, base, "ATT", "x", -4, [27, 34, 40, 46, 52, 57],
                 room="随从房乙", want=tuple(str(j)+"随从榻" for j in range(1, 5)))
    p.bar(p.r-202, p.b-49, 80, 10)


def sheet3(m):
    q = Page(m, 3, 3480, 3710, "天厩驿  ·  传舍", "关内递送与海外来使   /   南面双门换乘、西墙下牧、隔街迎宾与后廊候旨",
             "CIV 盛唐驿馆    /    01 天厩驿    02 传舍    03 牧道    04 立剖    05 石涵    06 套间与物件    07 值房及使馆剖面")
    post_plan(q.panel("01", (25, 137, 1500, 1500), "天厩驿  /  递送与放牧分道", "1∶80",
                      "揭顶   ·   北厩西端出牧，东部备马。朱线为单向换乘，青带为牧道。"))
    host_plan(q.panel("02", (1545, 137, 1910, 1500), "传舍  /  迎宾、辨伪与候旨", "1∶80",
                      "揭顶   ·   馆门与监北门共轴，南入先登记，西翼使客、东翼随从。"))
    underpass_plan(q.panel("03", (25, 1657, 1560, 807), "西墙至草场北门  /  桥下层", "1∶100"))
    post_elevations(q.panel("04", (1605, 1657, 1850, 807), "两院立面与南北剖切", "1∶80"))
    culvert_profile(q.panel("05", (25, 2484, 1500, 670), "牧道纵断与清渠过街", "m / 1∶50"))
    suites_detail(q.panel("06", (1545, 2484, 1910, 670), "使馆套间与文牍设备", "1∶80 / 20"))
    post_sections(q.panel("07", (25, 3174, 3430, 430), "两院分室剖面  /  深色为实切，浅色为后方投影，朱线为切顶高度", "1∶80"))
    return q


# ---------- TG-D-004 ----------

def wen_precinct(p):
    m, c = p.page.m, p.page.m.c
    a = Plan(p, 80, p.x+1090, p.y+510, "D_WEN")
    a.box((-60, -17, 34, 75), "#f5f1de", NIL)
    a.box((-59.73, 58, 33.73, 74.73), "#e8edda", NIL)
    a.band([(-71, -33), (-71, 83)], c.roads["POST"]["width_m"], SAND, COPPER, 1., True)
    end, head = a.pt("H05"), a.pt("GAL_IN")
    a.band([end, mix(end, head, .685)], c.n("GAL_IN"), WATERF, BLUE, .94, True, role="water")
    a.band([(-77, -29), (54, -29)], 5.2, LILAC, VIOLET, 1.3)
    for v in (-31, -27):
        a.line([(-77, v), (54, v)], VIOLET, 1., role="projection")
    for xx, yy in m.spans.piers:
        u, v = xx-a.base[0], yy-a.base[1]
        if -76 < u < 52:
            a.box(bbox(u, v, 2.4, 2.4), STONEF, VIOLET, .8, "3 1")
    a.trace([(53, -29), (-75, -29)], VIOLET, 1.5, repeat=5)
    for path, width in [([(-17, 75), (-17, 20), (0, 20), (0, 12)], 4.8),
                        ([(-71, 43), (-17, 43)], 4.2),
                        ([(-71, 79), (-17, 79), (-17, 75)], 4.2),
                        ([(-17, 20), (15, 20), (15, 12)], 3.2),
                        ([(-15, 20), (-15, 12)], 3.2),
                        ([(-17, 36), (-4, 36)], 3.6), ([(-17, 62), (-4, 62)], 3.6)]:
        a.band(path, width, "#e9debf", ROCK, .67)
    a.place_items(4, types={"WEN", "COURT", "RECV", "MERIT", "BOOK", "PAVE"})
    for u in (46, 58):
        a.line([(-19.4, u), (-14.6, u)], TEAL, .93)
    for key, col in [("西门", RED), ("南门", TEAL), ("殿案", RED), ("功名", VIOLET), ("仙籍", VIOLET)]:
        path = m.walk[key]
        if key == "南门":
            path = list(reversed(path))
        a.trace(path, col, 1.8, "9 3")
    for k in ("I38", "I02"):
        x, v = a.pt(k)
        a.line([(x-4, v), (x+4, v)], RED, 2.45, role="face")
    for xy, desc, color, size in [
            ((-69, -29), "GAL_R   上 +25.00 / 下 +14.00", VIOLET, 11.5),
            ((-10, -29), "阁道投影  ·  两层互不相接", VIOLET, 14),
            ((46, -29), "东接 I05", VIOLET, 11.5),
            ((49, 25), "W2 引渠往紫微", BLUE, 12.8),
            ((39, 83), "H05  来水", BLUE, 12.5), ((-69, 10), "驿道  8000", COPPER, 12.4),
            ((-71, 43), "I38  +10.50", RED, 12.5),
            ((-60, 43), "文昌西门", RED, 12.3),
            ((-17, 75), "南门  +9.00", TEAL, 13),
            ((-71, 82), "I02  +9.20", TEAL, 12),
            ((-44, 79), "转西接驿道再南下  ·  三台上台", TEAL, 12),
            ((-17, 51.5), "联坡  1∶12", TEAL, 11.3),
            ((-3, 9), "文昌殿  +11.00", INK, 16.5), ((0, -.6), "考校大案", COPPER, 11.5),
            ((0, -5.8), "文运碑屏", VIOLET, 11.8),
            ((-39, 34.9), "收文厅  +10.00", INK, 15.8), ((-39, 39.4), "呈文登记", COPPER, 10.7),
            ((-39, 54), "分案架", COPPER, 11.2),
            ((9, 32.8), "功名司  +10.00", INK, 15.8), ((10, 36), "校榜", COPPER, 11.7),
            ((10, 58.5), "仙籍司  +9.00", INK, 15.8), ((10, 62), "考课核案", COPPER, 11.7),
            ((-17, 43), "内庭  +10.00", RED, 12.3), ((-40, -9), "北垣", MUTED, 11.8),
            ((15, 20), "东阶", COPPER, 11.3), ((-15, 14), "西阶", COPPER, 11.3),
            ((0, 14), "八级御阶", COPPER, 11.3)]:
        a.tag(xy, desc, size, color, travel=109, leader=True, minfont=9.2)
    # 外墙、分厅和驿道均链至定位轴。左为南北，底为东西。
    xs = [-71, -60, -39, -17, 0, 11, 34]
    ys = [-29, -17, 0, 36, 43, 62, 75, 83]
    for i, j in edges(xs):
        p.dim(a.x(i), a.x(j), p.b-78, str((j-i)*1000), ref=a.y(83)+8, size=10)
    for i, j in edges(ys):
        p.dim(a.y(i), a.y(j), p.x+110, str((j-i)*1000), True, p.x+133, size=9.7)
    p.dim(a.x(-60), a.x(34), p.b-49, "院墙轴线  94 000", ref=p.b-78, size=11)
    p.dim(a.y(-17), a.y(75), p.x+52, "92 000", True, p.x+110, 10)
    p.dim(a.x(-60), a.x(-29), a.y(16.5), "31 000", size=10.5)
    p.dim(a.y(-12.5), a.y(12.5), a.x(39), "25 000", True, a.x(36), 10)
    p.north(p.r-83, p.y+140, 1.22)
    p.bar(p.r-338, p.b-62, 80, 15)
    p.rows(p.x+375, p.y+482, 290, [
        ("①", "西门入收文厅。"),
        ("②", "从东口入内庭。"),
        ("③", "沿内庭北上考校。"),
        ("④", "东进两司，南出上台。")], 31, 12.1, 32, RED)
    p.text(p.x+41, p.b-20, "基点 D_WEN  (−399, −423, +11)     ·     墙厚 540，顶随平台分阶。室内均以门中净道衔接，廊上另图。", 11.2, MUTED, "start")


def wen_hall(p):
    m, c = p.page.m, p.page.m.c
    a = Plan(p, 50, p.x+770, p.y+458, "D_WEN")
    a.place_items(4, types={"WEN"})
    a.axes(m.wx, m.wy, True, 9.8, 102)
    a.section((.2, -14.4), (.2, 15.2), "A")
    a.section((-30.1, -.6), (30.1, -.6), "A1")
    for pos, tag, color, fs in [
            ((0, -5.8), "文运碑屏  10 200", VIOLET, 13),
            ((0, -3.1), "帝君坐榻", COPPER, 12.5), ((0, -.6), "考校大案", INK, 14),
            ((-2.1, -.6), "判笔", TEAL, 10.5), ((1.7, -.6), "呈卷", TEAL, 10.5),
            ((-15, -3), "西校雠案", COPPER, 12), ((15, -3), "东校雠案", COPPER, 12),
            ((-25, 0), "西廊", TEAL, 11.9), ((25, 0), "东廊", TEAL, 11.9),
            ((0, 3.7), "呈卷  +11.00", RED, 12.7), ((-8, -9), "北廊", TEAL, 12.5),
            ((8, 9), "南廊", TEAL, 12.5),
            ((0, 13.6), "明间  7200", RED, 11.4),
            ((-15, 13.6), "西  3200", RED, 11.5), ((15, 13.6), "东  3200", RED, 11.5),
            ((-15, -9), "悬灯", COPPER, 9.7), ((15, -9), "悬灯", COPPER, 9.7)]:
        a.tag(pos, tag, fs, color, travel=174, minfont=9.4, leader=True, priority=0 if tag=="考校大案" else 1)
    for name in ("西侧门", "东侧门"):
        a.trace([(m.walk[name][0][0], 15.4), m.walk[name][-1]], TEAL, 1.25, "6 3")
    a.trace([(0, 15.4), (0, 2.2)], RED, 1.58, "6 3")
    p.north(p.r-70, p.y+129)
    p.text(p.x+1590, p.y+128, "殿身定尺", 17, VIOLET, "start", True)
    p.rows(p.x+1590, p.y+177, 355, [
        ("柱网", "面阔十一间，进深三间。"),
        ("外柱", "圆径 500，础 860 方。"),
        ("内柱", "圆径 640，础 980 方。"),
        ("南中", "双扇全开 5400 × 4200。"),
        ("南侧", "西、东各 3200 × 4200。"),
        ("侧廊", "东西门净 3400 × 4200。"),
        ("回廊", f"最窄处 {round(m.porch*1000)}，扣柱础与墙。"),
        ("墙身", "厚 480，门扇厚 120。"),
        ("悬灯", "灯底 +14.40，与顶同组。"),
        ("台基", "57 000 × 24 000 × 1000。"),
        ("挑檐", "四边出外柱轴 2000。"),
        ("切线", "殿内 +15.60，保留屋影。")], 34, 12.2, 74)
    p.bar(p.x+1590, p.y+633, 50, 10)
    p.text(p.x+1590, p.y+698, "南阶放样   1∶20", 14, RED, "start", True)
    u, v = p.x+1632, p.y+826
    path = [(u, v)]
    for i in range(8):
        path.extend([(u+20*i, v-6.25*(i+1)), (u+20*(i+1), v-6.25*(i+1))])
    p.poly(path+[(u+160, v+9), (u, v+9)], STONEF, INK, 1)
    p.dim(u, u+160, v+34, "8 × 400", ref=v+11)
    p.dim(v-50, v, u-9, "1000", True, size=9.3)
    p.datum(u+165, v-50, 11)
    p.datum(u+165, v, 10)
    p.line([(p.x+37, p.y+898), (p.r-37, p.y+898)], GRID, .8, role="frame")
    p.text(p.x+47, p.y+927, "南立面  /  外柱之后为隔扇，三处落阶对门心    1∶50", 14, VIOLET, "start", True)
    p.text(p.x+1415, p.y+927, "A—A  /  明间向东看    1∶80", 14, VIOLET, "start", True)
    fy = p.y+1227
    left, top, right, base = timber(p, p.x+170, fy, 50, m.wx, ridge=12, over=2, level=11,
                                   openings={2: 3.2, 5: 5.4, 8: 3.2}, mode="double", opening_height=4.2,
                                   floor_size=(57, 1))
    # 南阶与檐柱正投影，按台高 1000 八分。
    for x, width in [(-15, 5), (0, 7.2), (15, 5)]:
        cx = (left+right)/2+x*20
        p.box(cx-width*10, fy, width*20, 20, STONEF, INK, .8)
        for j in range(1, 8):
            p.line([(cx-width*10, fy+j*2.5), (cx+width*10, fy+j*2.5)], ROCK, .55)
    b1, t1, b2, _ = room_section(p, p.x+1571, fy, "WEN", "y", .2, [-10.5, 10.5],
                                  towards=1, want=("文运碑屏", "帝君坐榻", "考校大案", "南门楣"))
    mid = (b1+b2)/2
    p.tag_at(mid, fy-88, "挑空  ·  中线无柱", 10.4, TEAL, travel=132, leader=True)
    p.text(p.x+1415, p.y+996, "北侧碑屏、坐榻、御案依次向南。南扇全开。", 11.8, INK, "start")
    p.text(p.x+1415, p.y+1030, "门楣下 +15.20  /  红虚线为室内剖切。", 11.8, RED, "start")
    p.line([(p.x+37, p.y+1320), (p.r-37, p.y+1320)], GRID, .8, role="frame")
    p.text(p.x+49, p.y+1352, "御案与立屏   /   正投影、侧投影    1∶25", 14, VIOLET, "start", True)
    object_view(p, p.x+85, p.y+1596, 25, (6800, 1600, 960), "考校大案", "table")
    object_view(p, p.x+593, p.y+1596, 25, (10200, 520, 4150), "文运碑屏  /  上口距梁 650", "seat", VIOLET)
    p.line([(p.x+1093, p.y+1340), (p.x+1093, p.b-26)], GRID, .78, role="frame")
    p.text(p.x+1140, p.y+1352, "A1—A1   殿身长向剖面  /  v = −600，向北看    1∶80", 14, VIOLET, "start", True)
    room_section(p, p.x+1216, p.y+1554, "WEN", "x", -.6, m.wx,
                 want=("考校大案", "文昌判笔承架", "考校呈卷", "西门楣", "东门楣"))
    p.text(p.x+1140, p.b-30, "剖过承笔架与呈卷，两侧门净高 4200。浅色为后列柱、碑屏与坐榻投影。", 11.5, INK, "start")


def gal_stations(s):
    def station(x):
        d = 0.
        for a, b in edges(s.deck[::-1]):
            if a[0] <= x <= b[0]:
                return d+dist(a, b)*(x-a[0])/(b[0]-a[0])
            d += dist(a, b)
        raise Fault("STATION", x)
    return station


def gallery_profile(p):
    m, c, span = p.page.m, p.page.m.c, p.page.m.spans
    r = 12.5
    left, mid = p.x+128, p.y+357
    a = Plan(p, 80, left+500*r, mid+452*r)
    a.band([(-470, -473), (-470, -437)], c.roads["POST"]["width_m"], SAND, COPPER, 1, True)
    w1, w2, w3 = c.wet("IN")
    a.band([mix(w2, w1, 15/112), w2, mix(w2, w3, 21/58)], c.n("GAL_IN"), WATERF, BLUE, 1.1, True, role="water")
    a.line([(-459, -440), (-365, -440)], INK, 6.75)
    a.line([(-428, -436.5), (-370, -436.5)], TEAL, .93, "6 3", "projection")
    a.place_items(4, types={"PIER", "DECK", "GPOST"})
    a.trace(span.deck, VIOLET, 1.78, "8 3", 3)
    for k in ("I05", "I06"):
        a.line([[x/1000, y/1000] for x, y, z in c.seams[k][1:3]], RED, 2.2, role="face")
    xy = [c.ref("I06"), *span.piers, c.ref("I05")]
    for (x, y), i in zip(span.piers, range(1, 14)):
        a.box(bbox(x, y, 3.2, 3.2), NIL, INK, 1.05, "3 2", "projection")
        a.line([(x, y-3.4), (x, -470.2)], ROCK, .54, "6 3", "axis")
        a.line([(x, y+1.6), (x, y+5)], ROCK, .65, role="leader")
        a.tag((x, y+6), f"P{i:02}", 11.2, INK, travel=35, leader=True)
    for x1, x2 in edges([pt[0] for pt in xy]):
        p.dim(a.x(x1), a.x(x2), p.y+127, str((x2-x1)*1000), ref=p.y+140, size=9.8)
    for x1, x2 in [(-500, -470), (-470, -330), (-330, -280)]:
        p.dim(a.x(x1), a.x(x2), p.y+94, str((x2-x1)*1000), ref=p.y+109, size=10.1)
    a.section((-470, -468), (-470, -438.8), "B")
    a.section((-330, -468), (-330, -438.8), "C")
    for xy, label, col in [
            ((-500, -458), "I06  ·  瑶池", VIOLET), ((-280, -464.8), "I05  ·  紫微", VIOLET),
            ((-470, -462), "驿道 8000", COPPER), ((-330, -461), "W2  引渠 9000", BLUE),
            ((-416, -458), "板宽 5200", VIOLET), ((-399.5, -458), "栏间净 4000", VIOLET),
            ((-382, -458), "东西同高  +25.00", VIOLET),
            ((-402, -442.5), "文昌宫北垣  ·  至板南缘净 9400", INK),
            ((-450, -446), "净跨路面", COPPER), ((-331, -444), "渠水自西南来", BLUE)]:
        a.tag(xy, label, 12, col, travel=135, leader=True)
    p.north(p.r-60, p.y+149, 1.06)
    p.bar(p.x+118, p.y+540, 80, 10)
    p.text(p.x+720, p.y+564, "上图为俯视投影，墩距取 X 差。下图沿折线展开，横竖同尺。西端为 TG-E 接缝，东端转紫微垣。", 12.2, INK, "start")
    p.line([(p.x+30, p.y+578), (p.r-30, p.y+578)], GRID, .77, role="frame")
    st = gal_stations(span)
    px = lambda x: left+st(x)*r
    z = lambda h: p.y+756+(25-h)*r
    p.text(p.x+43, p.y+609, "阁道纵剖   1∶80   /   从南向北看，桩号自 I06 起，梁下标高 +23.80", 14.6, VIOLET, "start", True)
    p.text(p.r-48, p.y+609, f"折展净长  {length(span.deck):.3f} m   ·   双向连续，坡度 0.00%", 12.9, INK, "end", True)
    x0, x1 = px(-500), px(-280)
    # 长廊纵剖以板、檐、方墩、独立基础及穿越净空为实线。墩间山岩未知，不牵造精确地表。
    p.box(x0, z(32.4), x1-x0, r*2.6, "#81998e", INK, 1.05)
    p.box(x0, z(30.08), x1-x0, r*.28, COPPER, INK, .88)
    p.line([(x0, z(32.15)), (x1, z(32.15))], INK, 1.4)
    p.box(x0, z(25), x1-x0, r*span.gal_t, STONEF, INK, 1.14)
    p.box(x0, z(26.25), x1-x0, r*.21, CLAY, COPPER, .74)
    for x, y, h in m.arcade:
        u = px(x)
        p.box(u-.14*r, z(h+4.8), .28*r, r*4.8, RED, INK, .68)
        p.box(u-.42*r, z(h+4.8), .84*r, r*.22, COPPER, INK, .7)
        p.line([(u, z(32.1)), (u, z(30.1))], ROCK, .6)
    for i, (x, y) in enumerate(span.piers, 1):
        u = px(x)
        low = next(o["world_cm"][2]/100 for o in m.plates[4] if o["name"] == f"阁道 P{i:02} 墩身")
        p.box(u-1.2*r, z(span.gal_bottom), 2.4*r, (span.gal_bottom-low)*r, STONEF, INK, 1.)
        p.box(u-1.6*r, z(low), 3.2*r, 1.4*r, ROCK, INK, 1.)
        for j in range(1, int((span.gal_bottom-low)/1.2)):
            p.line([(u-1.2*r, z(low+j*1.2)), (u+1.2*r, z(low+j*1.2))], ROCK, .54)
        p.line([(u-2.4*r, z(low-1.4)), (u+2.4*r, z(low-1.4))], INK, 1.2)
        for j in range(7):
            xx = u-2.4*r+j*.8*r
            p.line([(xx, z(low-1.4)), (xx-5, z(low-1.4)+6)], ROCK, .59)
        p.text(u, z(low-1.4)+20, f"P{i:02}", 10, INK, bold=True)
    p.box(px(-474), z(14), r*8, .5*r, SAND, COPPER, 1.2)
    p.box(px(-474), z(21), r*8, 7*r, NIL, COPPER, .85, "5 2", "clear")
    p.dim(z(span.gal_bottom), z(14), px(-462.5), "9800", True, size=10.2)
    p.tag_at(px(-470), z(17), "POST  +14.00", 10, COPPER, travel=80)
    p.tag_at(px(-470), z(10.5), "B   /   车马净空 7000", 11, COPPER, travel=42)
    # 纵剖按斜交后的实际两岸边与轴的交点投影到折展线上。
    banks = ruled([w1, w2, w3], c.n("GAL_IN")/2)
    limits = []
    for side in banks:
        hits = [pt for a1, a2 in edges(span.deck) for b1, b2 in edges(side)
                if (pt := intersection(a1, a2, b1, b2)) is not None]
        limits.append(px(hits[0][0][0]))
    w, e = sorted(limits)
    p.box(w, z(c.z("GAL_IN")), e-w, (c.z("GAL_IN")-c.n("GAL_IN", "bed_m"))*r, WATERF, BLUE, .92)
    p.line([(w, z(0)), (w, z(-3.7)), (e, z(-3.7)), (e, z(0))], INK, 2)
    p.line([(w-10, z(-.8)), (e+10, z(-.8))], BLUE, 1.16, "5 2", "water")
    p.dim(z(span.gal_bottom), z(-.8), px(-330), "24 600", True, size=11.4, color=BLUE)
    p.text(px(-330)+19, z(7.5), "W2", 12, BLUE, "start", True)
    p.tag_at(px(-330), z(-5.55), "C   /   校水 −0.80", 11, BLUE)
    for i, h in enumerate((32.4, 29.8, 25, 23.8)):
        if i % 2:
            p.datum(x1+9, z(h), h)
        else:
            p.datum(x0-8, z(h), h, -1)
    for i, base, end, label in [(1, -442, -374, "文昌殿以北  ·  墩身下无楼梯与落客台"),
                                (2, -408, -374, "13 座方墩，基础底按邻岸分阶")]:
        p.tag_at((px(base)+px(end))/2, z(6-i*2.8), label, 13, VIOLET if i == 1 else MUTED, travel=45)
    xseq = [-500]+[q[0] for q in span.piers]+[-280]
    for aa, bb in edges(xseq):
        p.dim(px(aa), px(bb), p.b-38, str(round((st(bb)-st(aa))*1000)), ref=p.b-25, size=10)
    p.text(p.x+120, p.b-16, "分跨标数为各段实长取整至毫米。累计定位用总控折点与墩心表。墩间地层待地形白盒核实。", 10, MUTED, "start")


def gallery_bases(p):
    m, c, span = p.page.m, p.page.m.c, p.page.m.spans
    st = gal_stations(span)
    foot = [("墩号", "世界 X", "世界 Y", "西起平距", "基础底 Z", "净至 W2", "净至驿道")]
    for i, pt in enumerate(span.piers, 1):
        z = next(o["world_cm"][2]/100 for o in m.plates[4] if o["name"] == f"阁道 P{i:02} 基脚")
        foot.append((f"P{i:02}", f(pt[0]), f(pt[1]), f(st(pt[0])), f"{z:+.3f}",
                     *(f"{v:.3f}" for v in span.feet[pt])))
    p.table(p.x+46, p.y+105, [76, 113, 131, 126, 108, 122, 130], foot, 31, 12.4, VIOLET)
    p.rows(p.x+46, p.y+578, 800, [
        ("整脚检距", "承台 3200 方，墩身 2400 方。按基础轮廓至折线路缘、水边求最短距，非点距。"),
        ("控制墩", f"P11 至引渠 {span.minbank:.3f} m   /   P02、P03 至驿道 {span.minroad:.3f} m   /   需留 2 m。"),
        ("廊柱", f"{len(m.arcade)} 对径 280，隔栏外置。第一、二、三段各 10、27、6 对，端部半跨收口。")],
        34, 12, 106)
    p.line([(p.x+35, p.y+691), (p.r-35, p.y+691)], GRID, .85, role="frame")
    p.text(p.x+44, p.y+723, "I05 斜榫俯视   /   净缝循紫微西垣来向    1∶50", 14, VIOLET, "start", True)
    a = Plan(p, 50, p.x+286, p.y+876, "I05")
    for o in m.plates[4]:
        if o["name"].startswith("I05 "):
            a.item(o)
    ctr, pos, neg, _, _ = c.seams["I05"]
    ends = [((v[0]-ctr[0])/1000, (v[1]-ctr[1])/1000) for v in (pos, neg)]
    a.line(ends, RED, 2.5, role="face")
    a.line([(0, -4.9), (0, 5.3)], ROCK, .85, "5 2", "axis")
    a.line([(-9.2, 1.104), (0, 0), (6.6, -2.4)], VIOLET, 1.3, "6 3", "route")
    for pp in ends:
        a.dot(pp, .115, RED, RED, 1)
    a.tag((3.6, -1.8), "向 A_GAL", 11, VIOLET, travel=42)
    a.tag((-8.2, 1.3), "D 跨", 11, VIOLET, travel=43)
    a.tag((1.9, 3.8), "X = −280", 11, ROCK, travel=45)
    p.rows(p.x+476, p.y+794, 393, [
        ("中心", "−280 000，−458 000"),
        ("南角", "−279 317，−456 120"),
        ("北角", "−280 683，−459 880"),
        ("净缝", "板顶 25 000，梁下 29 800。"),
        ("裁料", "斜榫、板、顶、栏均按四角裁。"),
        ("计量", "左图仅净角，表中 XY 为世界 mm。")], 34, 11.4, 70)
    p.table(p.x+46, p.y+1043, [120, 138, 138, 154, 118, 138], [
        ("接面", "中心 X", "中心 Y", "板面至梁", "栏间", "邻层"),
        ("I05 东", "−280 000", "−458 000", "4800", "4000", "TG-A"),
        ("I06 西", "−500 000", "−452 000", "4800", "4000", "TG-E")], 31, 12)
    p.text(p.x+46, p.b-34, "I06 正接，净角 Y = −454 000 / −450 000。斜接双方共用同一组角点。", 11.2, INK, "start")


def gallery_section(p, cx, top, key):
    """桥体正切，桥下在轴线上读取当地驿道或水面的纵断。"""
    c, span = p.page.m.c, p.page.m.spans
    wet = key == "GAL_IN"
    z = lambda h: top+20*(32.4-h)
    x = lambda u: cx+20*u
    ink = BLUE if wet else COPPER
    p.box(x(-2.6), z(25), 104, span.gal_t*20, STONEF, INK, 1.05)
    for sign in (-1, 1):
        u = x(sign*2.45)
        p.box(u-2.8, z(29.8), 5.6, 96, RED, INK, 1)
        p.box(u-6.5, z(29.8), 13, 6, COPPER, INK, .7)
        p.box(x(sign*2.15)-3, z(26.25), 6, 25, CLAY, INK, .86)
    p.box(x(-3.3), z(30.06), 132, 5.2, INK, INK, .82)
    p.poly([(x(-3.3), z(30.4)), (x(-2.4), z(30.35)), (cx, z(32.4)),
            (x(2.4), z(30.35)), (x(3.3), z(30.4)), (x(3.3), z(30.06)),
            (x(-3.3), z(30.06))], "#819a93", INK, 1.2)
    p.line([(x(-3.3), z(30.06)), (cx, z(32.15)), (x(3.3), z(30.06))], INK, 1.5)
    p.dim(x(-3.3), x(3.3), top-18, "6600", size=10)
    p.dim(z(29.8), z(25), x(-4), "4800", True, size=10)
    p.dim(x(-2), x(2), z(27.2), "4000", size=9.7)
    p.dim(x(-2.6), x(2.6), z(22.4), "5200", ref=z(23.8)+2, size=9.6)
    p.dim(z(25), z(23.8), x(-4), "1200", True, size=9)
    for h in (32.4, 29.8, 25, 23.8):
        p.datum(x(4.1), z(h), h)
    low = c.n(key, "flood_m") if wet else c.z(key)
    p.dim(z(low), z(23.8), x(-9), str(round(span.cross[key]*1000)), True, x(-6), 12, ink)
    p.line([(cx, z(21.2)), (cx, z(low))], ink, .7, "6 3 1 3", "axis")
    if wet:
        # 在 GAL_IN 的折点断开沿程，顺 H05 → H06 展开水槽。上方水平量仍取廊道正切。
        bed, water = c.n(key, "bed_m"), c.z(key)
        def run(field=None):
            seq = []
            for k, d in [("H05", -13), ("GAL_IN", 0), ("H06", 13)]:
                y = c.n(key, field) if field else water
                if d:
                    end = c.n(k, field) if field else c.z(k)
                    y += abs(d)*(end-y)/dist(c.ref(k), c.ref(key))
                seq.append((x(d), z(y)))
            return seq
        # 水自南来向北，按流向转读，板底不变。
        base, surface, flood = run("bed_m"), run(), run("flood_m")
        p.poly(surface+base[::-1], WATERF, NIL)
        p.line(base, ROCK, 3.4, role="section")
        p.line(surface, BLUE, 1., role="water")
        p.line(flood, BLUE, 1.4, "5 2", "water")
        p.arrow((x(-9), z(-2.42)), (x(9), z(-2.42)), BLUE, 7)
        p.tag_at(x(-6), z(-4.96), "H05 来水", 10.9, BLUE)
        p.tag_at(x(6), z(-4.96), "H06 入紫微", 10.9, BLUE)
        p.tag_at(x(7.5), z(1), "校水 −0.80", 11, BLUE)
        p.tag_at(cx, z(13), "梁下至校核水面", 13.2, BLUE, travel=110)
        p.tag_at(x(8.3), z(10.7), f"保守净高 {span.water_edge:.2f} m", 11.8, BLUE)
        p.tag_at(x(8.3), z(8.7), "计入上游最高水位 −0.70", 11.4, BLUE)
        p.text(cx, z(-6.6), f"W2  净宽 9000  /  常水 {water:+.2f}  /  渠底 {bed:+.2f}", 12, BLUE, bold=True)
    else:
        post = c.route("POST")
        i = c.alignments["POST"].index(key)
        points = [(x(-13), z(low-13*slope(post[i-1], post[i])/100)), (cx, z(low)),
                  (x(13), z(low+13*slope(post[i], post[i+1])/100))]
        p.poly(points+[(xx, yy+11) for xx, yy in points[::-1]], SAND, COPPER, 1.1)
        p.line([(xx, yy-7*20) for xx, yy in points], COPPER, 1, "7 2", "clear")
        p.dim(z(21), z(14), x(11.4), "7000", True, size=10)
        p.tag_at(x(4.8), z(15.7), "驿道  +14.00", 11, COPPER, travel=58)
        p.tag_at(x(-7), z(12.1), "北上驿监", 11, COPPER)
        p.tag_at(x(7), z(12), "南下文昌", 11, COPPER)
        p.tag_at(x(-5), z(19.7), "控高线", 11.5, COPPER)
        p.text(cx, z(9.9), f"北侧上坡，板缘最小净高 {span.road_edge:.3f} m", 12.2, COPPER, bold=True)
        # 垂直于驿道的墩脚横断。两边均量至全基础，不止墩心。
        yy = z(2.7)
        p.text(cx, yy-84, "P02 — 驿道 — P03   /   水平净距   1∶50", 12.8, INK, bold=True)
        for sign in (-1, 1):
            u = x(sign*11)
            p.box(u-32, yy, 64, 28, STONEF, INK, .92)
            p.box(u-24, yy-40, 48, 40, STONEF, INK, 1.1)
            p.line([(u-24, yy-29), (u+24, yy-35)], ROCK, .77)
            p.text(u, yy+14, "P02" if sign == -1 else "P03", 10.5, INK, bold=True)
        p.box(x(-4), yy, 160, 10, SAND, COPPER, .95)
        p.text(cx, yy-19, "车马通行带", 11.4, COPPER)
        for a, b in edges([-12.6, -9.4, -4, 4, 9.4, 12.6]):
            p.dim(x(a), x(b), yy+60, str(round((b-a)*1000)), ref=yy+32, size=10)
        p.dim(x(-11), x(11), yy+93, "墩心  22 000", ref=yy+66, size=10.8)
        p.text(cx, z(-5.2), "横向尺寸同尺。路面和基础分层，实际高差见纵剖。", 11.3, MUTED)


def crossing_pair(p):
    for i, key in enumerate(("GAL_R", "GAL_IN")):
        mid = p.x+p.w*(.25+i/2)
        label = ("B—B   /   梁下跨驿道   ·   由北向南", "C—C   /   梁下跨 W2   ·   顺渠折展")[i]
        p.text(mid, p.y+85, label, 14.8, VIOLET, bold=True)
        gallery_section(p, mid, p.y+164, key)
    p.line([(p.x+p.w/2, p.y+61), (p.x+p.w/2, p.b-32)], GRID, .7, role="frame")
    p.text(p.x+39, p.b-37, "净高量至梁底。P10、P11 整脚与 W2 的最短平距见 04。高廊两侧全程设栏，不设下行梯。", 12, VIOLET, "start", True)


def bureau_detail(p):
    m = p.page.m
    for x in (792, 1502):
        p.line([(p.x+x, p.y+70), (p.x+x, p.b-33)], GRID, .84, role="frame")
    p.text(p.x+45, p.y+82, "收文厅  /  西东通堂  1∶50", 14.7, VIOLET, "start", True)
    a = Plan(p, 50, p.x+370+39*20, p.y+450-43*20, "D_WEN")
    a.place_items(4, types={"RECV"})
    a.axes([-50.5, -39, -27.5], [30.5, 43, 55.5], True, 9.8, 42)
    a.trace([(-52.7, 43), (-39, 43), (-24.9, 43)], RED, 1.7, "8 3")
    a.section((-40.5, 28.1), (-40.5, 57.3), "D")
    for pos, label, col in [((-39, 39.4), "呈文登记长案", COPPER), ((-40, 39.4), "同案牒匣", VIOLET),
                            ((-39, 49), "案卷交发案", COPPER), ((-39, 30.5), "北门", TEAL),
                            ((-50.5, 43), "西受呈文", RED), ((-27.5, 43), "东分两司", RED)]:
        a.tag(pos, label, 11.5, col, leader=True, travel=93)
    for x, title in zip((-47, -42, -36, -31), ("州县", "城隍", "土地", "各司")):
        a.tag((x, 54), title+"架", 10.2, TEAL, leader=True, travel=57)
    p.rows(p.x+54, p.y+854, 690, [
        ("入厅", "西、东净门各 4200，南侧交发，通道不设排案。"),
        ("登记", "长案 8200 × 1200 × 940，案上牒匣 820 × 480 × 250。"),
        ("分案", "四架面北，宽 3600，实深 550。收文与核案分厅。"),
        ("放样", "门轴 Y = −380，台面 +10.00，梁底 +14.80，脊 +20.00。")],
        35, 12, 92)
    p.text(p.x+835, p.y+82, "东厢两司  /  同制错层  1∶80", 14.7, VIOLET, "start", True)
    b = Plan(p, 80, p.x+1100-11*12.5, p.y+268-36*12.5, "D_WEN")
    b.place_items(4, types={"MERIT", "BOOK"})
    b.axes([-6.5, 11, 28.5], [28.5, 36, 43.5, 54.5, 62, 69.5], True, 9.6, 31)
    for i, v in enumerate((36, 62)):
        b.trace([(-10.2, v), (5.6, v)], TEAL, 1.46, "7 3")
        b.section((10, v-9.4), (10, v+9.4), "E" if i == 0 else "F")
        b.tag((10, v), "考课核案" if i else "功名校榜案", 11.4, VIOLET, travel=75, leader=True)
        b.tag((-6.5, v), "西口  3600", 10, TEAL, travel=60, leader=True)
        b.tag((22, v), "封牍", 10.6, COPPER, travel=54, leader=True)
        names = ["总簿", "任期", "辖境", "水患", "考课", "批文"] if i else ["州学籍", "县学籍", "科举", "榜册", "覆核", "冒籍"]
        for j, name in enumerate(names):
            b.tag((-3+5.6*j, v-5.8), name, 9.1, COPPER, leader=True, travel=41, minfont=8.1)
        b.tag((14, v+3.9), "仙籍司   +9.00" if i else "功名司   +10.00", 11.6, INK, travel=72)
    p.rows(p.x+837, p.y+854, 615, [
        ("正放", "架列北、南相对，架内侧距中轴 5525。"),
        ("案前", "两案深 1350，南北各余 4850，柜门不外开。"),
        ("归档", "南北同名对应。每司各十二架，西门分案。"),
        ("坡差", "北台高 1000，由庭中 12 m 石坡接南台。")], 35, 12, 92)
    p.text(p.x+1547, p.y+82, "D—D  收文厅  1∶80", 13.8, VIOLET, "start", True)
    p.text(p.x+2027, p.y+82, "E—E / F—F  两司  1∶80", 13.8, VIOLET, "start", True)
    for x, half, key in [(1630, 12.5, "D_RECEIVE"), (2089, 7.5, "D_MERIT")]:
        y = p.y+280
        if key == "D_RECEIVE":
            room_section(p, p.x+x, y, "RECV", "y", -40.5, [30.5, 55.5], call=False,
                         want=("呈文登记长案", "案卷交发案"))
        else:
            room_section(p, p.x+x, y, "MERIT", "y", 10, [28.5, 43.5],
                         want=("北架", "南架", "校榜案"))
    p.text(p.x+1547, p.y+400, "两司同剖，E 标高如图，F 各减 1 m。朱虚线均在梁下 200。", 12.3, INK, "start")
    p.line([(p.x+1548, p.y+435), (p.r-42, p.y+435)], GRID, .8, role="frame")
    object_view(p, p.x+1651, p.y+817, 10, (4200, 550, 2600), "功名、仙籍柜列  /  立面与侧面  1∶10", "rack")
    p.rows(p.x+1550, p.y+899, 772, [
        ("实深", "含封板共 550。前取卷，分四格、六层。背板不借墙厚。"),
        ("核案", "5200 × 1350 × 940，功名榜册、仙籍总簿各置案上一件。"),
        ("封牍", "两司各设一台 3400 × 1100 × 900，东侧留取卷回身位。")], 36, 12, 90)


def sheet4(m):
    q = Page(m, 4, 3980, 4200, "文昌宫  ·  阁道", "西受来文，东分两司，北殿考校   /   从紫微至瑶池的高廊独立跨越引渠与驿道",
             "CIV 盛唐官署    /    01 宫院    02 文昌殿    03 阁道平纵    04 榫口与方墩    05 两处跨越    06 收文厅与两司")
    wen_precinct(q.panel("01", (25, 137, 1920, 1680), "文昌宫  /  一庭四署与两处接路", "1∶80",
                         "西入先收文。驿道在左，北侧紫线为上层阁道。尺寸量至门、墙轴或总控地标中心。"))
    wen_hall(q.panel("02", (1965, 137, 1990, 1680), "文昌殿  /  柱网、立剖面及陈设", "1∶50 / 80 / 25 / 20",
                    "平面 1∶50   ·   D_WEN 正位，台基绝对高度 +11.00 m。朱线进御案，青线分两侧，虚线为挑檐及轴网。"))
    gallery_profile(q.panel("03", (25, 1837, 3010, 1210), "阁道全线  /  俯视与连续纵剖", "1∶80"))
    gallery_bases(q.panel("04", (3055, 1837, 900, 1210), "墩基定位与斜接口", "m / 1∶50",
                          "由西向东编号。平距沿廊心折展，净距扣除半幅与基脚。"))
    crossing_pair(q.panel("05", (25, 3067, 1550, 1027), "阁道横断与梁下控高", "1∶50"))
    bureau_detail(q.panel("06", (1595, 3067, 2360, 1027), "收文厅与东厢两司  /  厅案、两面柜列及剖切", "1∶50 / 80 / 10"))
    return q


def pass_plan(p):
    m, c = p.page.m, p.page.m.c
    a = Plan(p, 100, p.x+151+10600, p.y+110+9000)
    a.box((-1060, -900, -935, -810), "#f6f3e7", TEAL, 1.15, "9 4", "parcel")
    a.box((-1060, -810, -913, -790), "#f5f4ec", TEAL, .85, "9 4", "parcel")
    a.grid(range(-1060, -935, 10), range(-900, -789, 10), (-1060, -900, -935, -790), GRID, .43)
    a.grid([-930, -920], [-810, -800, -790], (-935, -814, -916, -790), GRID, .43)
    for u in range(-1060, -917, 10):
        p.text(a.x(u), a.y(-900)-15, str(u), 10.5, MUTED)
    for v in range(-900, -789, 10):
        p.text(a.x(-1060)-9, a.y(v), str(v), 10.5, MUTED, "end")
    for k in ("D_SW", "D_NE"):
        a.box(c.box(k), "#e9eddc", INK, 1.45)
    entry, flat, split = c.route("GOLD")
    a.band([entry, flat, split], 8, SAND, COPPER, 1.36)
    a.band([split, c.ref("I20")], c.roads["POST"]["width_m"], SAND, COPPER, 1.2, True)
    a.band([split, (-970, -790)], c.roads["WEST"]["width_m"], "#ecead8", ROCK, 1.25, True)
    a.band([(-923, -810), (-916, -810)], 6, LILAC, VIOLET, .92, True)
    a.poly([(-1006, -832), (-994, -834), (-989, -825), (-992, -817), (-1006, -817)], SAND, NIL)
    for path in [[flat, (-1006, -815), (-1006, -806), (-1015, -806)],
                 [(-998, -825.75), (-998, -854), (-993, -854)]]:
        a.band(path, 4, "#f2e4c5", COPPER, .85)
        a.trace(path, TEAL, 1.3, "6 3")
    a.place_items(1, types={"SW", "NE", "GOLD"}, skip={"mass", "round"})
    for i, (offset, z) in enumerate(m.stairs):
        pt = mix(entry, flat, (offset+1.8)/dist(entry, flat))
        a.tag(plus(pt, perp(entry, flat, 6.4)), f"{i+1:02}", 11, RED, travel=27, leader=True)
        a.tag(plus(pt, perp(entry, flat, -7.7)), f"+{z+1.5:.2f}", 10.5, COPPER, travel=35, leader=True)
    for k in ("I18", "I39", "I20"):
        a.line([tuple(v/1000 for v in q[:2]) for q in c.seams[k][1:3]], RED, 2.4, role="face")
        a.dot(a.pt(k), .42, WHITE, RED, 1.33, "face")
    for point, label, col in [
        ((-1058, -885), "I18  +14.00", RED), (flat, "阶顶平台 +26.00", RED),
        ((-970, -810), "I39  +26.00", RED), ((-923, -810), "I20  +24.80", RED),
        ((-949, -810), "东往驿道", COPPER), ((-970, -794), "西磴至 I40", ROCK),
        ((-1024, -803), "西南金阙", INK), ((-984, -851), "东北金阙", INK),
        ((-1024, -808), "验符案", COPPER), ((-984, -856), "验符案", COPPER),
        ((-1014, -806), "东口 4000", TEAL), ((-994, -854), "西口 4000", TEAL),
        ((-954, -881), "壁宿一侧", VIOLET), ((-1046, -800), "奎宿一侧", VIOLET),
        ((-998, -845), "往北阙", TEAL), ((-1006, -809), "往南阙", TEAL)]:
        a.tag(point, label, 12.2, col, travel=99, leader=True)
    p.dim(a.x(-1036), a.x(-1012), a.y(-790)+28, "24 000", ref=a.y(-793), size=11)
    p.dim(a.x(-996), a.x(-972), a.y(-871), "24 000", ref=a.y(-867), size=11)
    p.dim(a.y(-866), a.y(-842), a.x(-972)+60, "24 000", True, a.x(-972)+3, 10)
    p.dim(a.y(-818), a.y(-794), a.x(-1036)-47, "24 000", True, size=10.2)
    p.north(p.r-77, p.y+154, 1.27)
    p.bar(p.x+1446, p.y+457, 100, 10)
    p.rows(p.x+1446, p.y+565, 255, [
        ("行走", "关前金阶八跑，各十级。"), ("立面", "两阙同制，上图 03。"),
        ("谷口", f"阶边至阙台 ≥ {m.tower_clear:.3f} m。"),
        ("头顶", "露天，两珠各置一阙。"),
        ("登关", "末段平台后转东南。"),
        ("车道", "自 I39 转东，阶前禁行车。"),
        ("分界", "I20 接 F，共线至 I57。")], 34, 10.5, 52)
    p.text(p.x+46, p.b-24, "每 10 m 一格  /  台面及两值堂 +26.00 m。柱轴在阙心东西各 3、8 m，南北各 6 m。门扇全开贴内侧。",
           11.5, INK, "start")


def stone_plan(p):
    m, c, s = p.page.m, p.page.m.c, p.page.m.spans
    p.text(p.x+46, p.y+89, "桥面揭顶  /  驿道 X 向贯通", 13.6, INK, "start", True)
    a = Plan(p, 80, p.x+365, p.y+235, "D_STONE")
    a.place_items(1, types={"BR"}, skip={"mass"})
    a.trace([(-23, 0), (23, 0)], COPPER, 1.7, "8 3", 3)
    a.tag((0, -2), "桥面  +26.00", 11.6, COPPER)
    p.dim(a.x(-19), a.x(19), a.y(8), "38 000", ref=a.y(5.4), size=11)
    p.dim(a.y(-4), a.y(4), a.x(26), "8000", True, size=10.5)
    a.section((-21, 3), (21, 3), "A")
    a.section((7, -7), (7, 6.4), "B")
    p.text(p.x+46, p.y+410, "板下净孔  /  同尺同向，量至墩身实边", 13.6, INK, "start", True)
    b = Plan(p, 80, p.x+365, p.y+651, "D_STONE")
    b.box(b.plot("D_STONE"), "#f2ecd4", INK, 1., "5 3", "projection")
    b.band([b.pt("H08"), b.pt("POST_BR"), mix(b.pt("POST_BR"), b.pt("FIELD"), 16/75)],
           c.n("POST_BR"), WATERF, BLUE, 1., True)
    b.band([(7, -14), b.pt("I37"), (7, 16)], 4, SEAF, TEAL, 1., True)
    b.trace([(7, -14), (7, 16)], TEAL, 1.42, "7 2")
    b.place_items(1, types={"BR"}, skip={"rail", "floor"})
    for x, v, name, col in [(-17, 0, "西台", INK), (-1.5, 0, "分墩", INK), (15.5, 0, "东台", INK),
                              (-6, 0, "W3", BLUE), (7, 0, "I37", TEAL), (-8, -11, "H08", BLUE),
                              (7, 14, "北牧区", TEAL)]:
        b.tag((x, v), name, 10.8, col, leader=True, travel=48)
    for aa, bb in edges([-19, -15, 0, 3, 12, 19]):
        p.dim(b.x(aa), b.x(bb), b.y(-8), f"{(bb-aa)*1000}", ref=b.y(-5.2), size=9.5,
              shift={-15: -42, 3: 37.5}.get(aa, 0))
    p.dim(b.y(-5), b.y(5), b.x(24), "10 000", True, size=10.7)
    p.table(p.x+47, p.y+907, [142, 184, 169, 149],
            [("实体", "距西孔水带 m", "距牧道 m", "墩宽 mm")]+[
             (name, f"{s.stone[name][0]:.3f}", f"{s.stone[name][1]:.3f}", str(round(shape_rect(rr)[0]*1000)))
             for name, rr in s.masonry.items()], 33, 12)
    p.rows(p.x+47, p.y+1090, 643, [
        ("西孔", "净跨 15 m。主溪向西南偏转，按 5 m 宽包络查两岸。"),
        ("东孔", "净跨 9 m。牧道轴 X = −829，侧留 2 m、1 m。"),
        ("上层", "两栏各厚 1000，有效路宽 8000，栏内面无凸件。"),
        ("下层", "仅石墩落地。板下连续通行，梁底 +24.80。")], 32, 11.8, 72)
    p.bar(p.x+49, p.b-38, 80, 10)


def crown_plan(p):
    m, s = p.page.m, p.page.m.spans
    p.text(p.x+38, p.y+88, "驿传间石涵   /   去盖看折口   1∶50", 13.5, INK, "start", True)
    a = Plan(p, 50, p.x+435, p.y+315, "POST_CUL")
    a.band([(-18, 3.6), (0, 0), (10.5, 0)], 8, SAND, COPPER, 1.)
    pts = [m.c.shift("POST_CUL", q, -1)[:2] for q in s.cul_axis]
    a.band(pts, 2, WATERF, BLUE, 1.2, True)
    a.place_items(1, types={"CUL"}, skip={"floor"})
    for o in m.plates[1]:
        if "-CUL-" in o["id"] and m.shapes[o["id"]] == "floor":
            a.p.page.objects.add(o["id"])
            p.geom.append(f'<g data-object="{o["id"]}"><title>{o["id"]} {esc(o["name"])} 盖石投影</title>')
            a.poly(footprint(o, a.base), NIL, RED, 1, "6 3", "projection")
            p.geom.append("</g>")
    a.tag((0, 0), "POST_CUL", 11.2, BLUE, leader=True, travel=91)
    a.tag((-9, 1.8), "驿道 8000", 11.5, COPPER, travel=55)
    a.tag((-6, 8), "西南至 STORE", 11.5, BLUE, leader=True, travel=65)
    a.tag((0, -6), "北渠来水", 11.8, BLUE, leader=True, travel=67)
    p.dim(a.y(-6), a.y(0), a.x(6.5), "6000", True, size=10.7)
    p.north(p.x+83, p.y+157, 1.1)
    p.bar(p.x+489, p.y+509, 50, 5)
    p.rows(p.x+39, p.y+567, 628, [
        ("折涵", "板厚 1000，北段 6000，斜段 10 000。须在驿道下折向蓄水池。"),
        ("裁口", f"净孔 2600，渠宽 2000，按毫米裁角后最近余 {s.bore_placed*1000:.1f} mm。"),
        ("出路", f"两口均出车缘，最小超出 {s.mouth_margin:.3f} m。顺水纵剖见 003 之 05。")],
        32, 11.2, 69)
    p.line([(p.x+31, p.y+684), (p.r-31, p.y+684)], GRID, .83, role="frame")
    p.text(p.x+38, p.y+727, "双阙上重   /   分座对心   1∶100", 13.5, INK, "start", True)
    for n, key in enumerate(("D_SW", "D_NE")):
        b = Plan(p, 100, p.x+187+n*331, p.y+905, key)
        b.box((-10, -10, 10, 10), "#e3b553", COPPER, 1.12)
        for sign in (-1, 1):
            for j in range(9):
                v = -9+2.25*j
                b.line([(v, sign*10), (v*.5, sign*3)], COPPER, .6)
        b.place_items(1, types={key[2:]}, skip={"floor", "wall", "door", "table", "base", "post", "lintel", "roof"})
        b.dot((0, 0), 5, "#d7e6e8", ROCK, 1.1)
        b.dot((0, 0), 2, "#fff9de", COPPER, 1.2)
        b.dot((-.55, -.55), .54, WHITE, NIL)
        b.line([(-11, 0), (11, 0)], INK, .62, "6 3 1 3", "axis")
        b.line([(0, -11), (0, 11)], INK, .62, "6 3 1 3", "axis")
        p.dim(b.x(-10), b.x(10), b.y(13.8), "20 000", ref=b.y(10.5), size=10)
        p.text(b.ox, b.y(17.5), "西南阙  ·  奎" if n == 0 else "东北阙  ·  壁", 11.1, INK, bold=True)
    p.rows(p.x+39, p.y+1140, 623, [
        ("正投影", "金檐 20 000，盘径 10 000，珠径 4000，各依阙心放样。"),
        ("标高", "座顶 +60.00，盘顶 +62.00，珠顶 +66.00。"),
        ("承重", "值堂上部实台不设楼梯。收分外线与台下值堂见 03。")], 33, 11.3, 81)


# ---------- 出图、正文与可复算的验收 ----------

def serialized(m):
    doc = json.dumps(m.rows, ensure_ascii=False, indent=2, allow_nan=False)+"\n"
    rows = decode(doc)
    verify_rows(m.c, rows)
    need(rows == m.rows, "READBACK")
    return doc


def check_export(m, root):
    """读取已序列化图元。由纸上定位点、端线两点反算世界毫米，Z、上下口与坡折用同图元数据。"""
    data = decode(root.find(NS+"metadata").text)
    origin = data["plan_origin_mm"]
    n = data["plan_scale"]
    need(n == 500 and data["parcels_m"] == m.c.tiles and
         data["landmark_cm"] == {k: v["world_cm"] for k, v in m.c.land.items()}, "EXPORT_SCENE")
    found = set()
    for el in root.iter(NS+"g"):
        k = el.get("data-interface")
        if not k:
            continue
        need(k not in found and k in PORTS, "EXPORT_ID", k)
        found.add(k)
        rect = el.find(NS+"rect")
        center = [float(rect.get(a))+float(rect.get(w))/2 for a, w in (("x", "width"), ("y", "height"))]
        pts = [center]+[list(map(float, pair.split(","))) for pair in el.find(NS+"polyline").get("points").split()]
        from_paper = [tuple(round((u-o)*n) for u, o in zip(pt, origin)) for pt in pts]
        expected = m.c.seams[k]
        need(from_paper == [q[:2] for q in expected[:3]] and
             data["setting_out"][k]["center_and_corners_mm"] == [list(q) for q in expected],
             "EXPORT_MM", (k, from_paper))
    need(found == set(PORTS), "EXPORT_MISSING")


def render_pages(m):
    """地面独件、门扇、地下埋管、上部构架都须在本张的实际图元中出现。"""
    out = {}
    for i, fn in enumerate((sheet1, sheet2, sheet3, sheet4), 1):
        q = fn(m)
        raw = q.xml()
        root = ET.fromstring(raw)
        if i == 1:
            check_export(m, root)
        inventory = {o["id"] for o in m.plates[i]}
        shown = {el.attrib["data-object"] for el in root.iter(NS+"g")
                 if "data-object" in el.attrib and len(el) > 1}
        need(inventory <= shown and shown <= {o["id"] for o in m.rows}, "CAD_LINK",
             (q.ident, sorted(inventory-shown)))
        need(not list(root.iter(NS+"image")) and not list(root.iter(NS+"foreignObject")), "NATIVE")
        need(len(set(root.iter(NS+"text"))) == raw.count("<text "), "CAD_TEXT")
        need(all("transform" not in el.attrib for el in root.iter()), "DOM_SPACE", q.ident)
        out[q.ident] = raw
    return out


def digest(raw):
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def edge_stats(pages):
    rows = []
    for name, raw in pages.items():
        r = edge_check(raw, name)
        rows.append((name, digest(raw), r["width"], r["height"], r["texts"], r["segments"], r["edge"],
                     r["clips"], r["overlaps"], r["lines"], r["empty"], r["geometry"]))
    return rows


class Book:
    def __init__(self):
        self.lines = []

    def p(self, *para):
        self.lines.extend(para)

    def table(self, heads, values):
        def row(cols):
            cells = [str(v) for v in cols]
            need(len(cells) == len(heads) and all("|" not in c and "\n" not in c for c in cells),
                 "TABLE_ROW", cols)
            return "| "+" | ".join(cells)+" |"
        self.lines.append("\n".join([row(heads), row(["---"]*len(heads)), *(row(v) for v in values)]))

    def image(self, i):
        ident = f"TG-D-{i:03}"
        file = "TG-D/"+ident+".svg"
        self.p(f"![{ident} {BOOK[i-1]}]({file})", f"[打开 {ident} 原幅图]({file})")

    def value(self):
        return "\n\n".join(self.lines)+"\n"


def line_metric(seq):
    return max(abs(slope(a, b)) for a, b in edges(seq))


def key_point(x):
    return x if isinstance(x, str) else "("+vec(x)+")"


def at_mark(p, base):
    x, y, t = p
    return f"({base[0]+x:.3f}, {base[1]+y:.3f}) / {degrees(t)%360:.3f}°"


def book_open(book, m, pages):
    c, s = m.c, m.spans
    p, table = book.p, book.table
    p("# TG-D 西北双阙、驿监与文昌宫建筑施工说明及物件清册",
      "[天宫布局与星官](天宫布局与星官.md) · [UE5 施工规范与放样表](天宫世界UE5施工规范与放样表.md) · "
      "[总控图 TG-00](天宫UE5总控与坐标分区图.svg) · [只读放样表](../技术参考/天宫UE5放样坐标.json) · "
      "[单件 JSON](../技术参考/天宫施工物件清册_TG-D.json) · [生成与校验脚本](../技术参考/天宫施工图_TG-D.py)",
      f"本册交付 `{LV}` 的建筑、场地、供排水和跨区接面。按 `{c.d['contract_version']}` 读取 "
      f"{len(c.land)} 处地标、{len(c.seams)} 道接口、{len(c.tiles)} 块用地，合计 {c.area:,} m²。"
      f"四张图共收 {len(m.rows):,} 件。平面尺寸和构件外廓供 UE5 放样使用，车辆与马匹按本册记载的体型、转弯和调度条件通行。",
      "从西北天门进来，金阶在双阙之间收平。顺驿道东行，先过石桥，再到路北的天厩驿和传舍。"
      "路南是御马监，监南门下坡去瑶池。再向东折南，穿阁道下方到文昌宫西门。"
      "廊上从紫微到瑶池，廊下从驿监到三台，两路在不同高度通行。",
      "## 读图与放样",
      "每张图分幅标尺独立。点击原幅可查轴号、轴距、剖切、门扇全开位、坡折和最不利姿态。"
      "SVG 外框为物理毫米，100% 输出按图签比例量取。组合大图宜逐幅查看或按分图框裁页。"
      "折线纵断以累计平距和世界标高读取。图上未标尺寸的装饰轮廓只表形制。")
    dims = []
    for i, (k, raw) in enumerate(pages.items(), 1):
        root = ET.fromstring(raw)
        dims.append((k, BOOK[i-1], root.get("width")[:-2]+" × "+root.get("height")[:-2],
                     ["定位 1∶500，石桥与石涵 1∶50，双阙 1∶100", "全院与双车 1∶80，白义 1∶50，水工 1∶40 至 1∶160",
                      "驿馆 1∶80，牧道 1∶100，物件 1∶20", "宫院和廊道 1∶80，殿身和跨越 1∶50，架 1∶10"][i-1],
                     len(m.plates[i])))
    table(["图号", "范围", "整张 mm", "主要比例", "主图归件"], dims)
    p(f"世界轴以东为 +X，南为 +Y，上为 +Z，水平地面取世界米。层原点 `{vec(c.level['origin_m'])}` m。"
      "地标与物件均取底面中心，朝东为 0°，俯视顺时针为正。1 m = 100 uu = 100 cm = 1000 mm。"
      "物件直接用 `world_cm`，也可从父地标加 `local_m`。接缝的 `local_mm` 则从各自层原点起算。"
      "同一件只选一种坐标放置。",
      "本区选 CIV 盛唐官署、驿馆和厩舍，常用梁下 4800，母本区间 4600–5000。"
      "双阙与关桥属 ROC，阙堂梁下 5200，母本区间 4600–5200。车门、车棚、桥孔及牧道另验交通净空。"
      "屋脊、栏杆与廊下投影分别放样。",
      "院图按地标底心建立平行于世界轴的坐标。下文称 u、v 时分别是对该底心的东西与南北偏移，Z 始终用世界高程。")
    table(["区块", "X 区间 m", "Y 区间 m", "实占 m²"], [(i, f"{l} 至 {r}", f"{t} 至 {b}", f"{(r-l)*(b-t):,}")
                                                         for i, (l, t, r, b) in enumerate(c.tiles, 1)])
    p("四块取并，凹口保留。分界不筑墙。沿边的道路、桥板和水带按接面交接，接缝四角见第六节。",
      "## 一　西北天门、石桥与草场",
      "西南阙临奎宿，东北阙临壁宿。山口走金阶，阙下各有验符案。两座阙各自收分、出金檐、承银盘，"
      "盘上各安一颗明月珠，阙间露天。001 的分图 03、07、09 详示双阙与阶顶平地，02、08 详示石桥，09 另绘折涵。")
    book.image(1)
    p("### 关口与接路",
      f"由 I18 的 +14.00 m 上至 +26.00 m。八跑各十级，每踏高 150、深 360。"
      f"中间七处歇台各长 6000，首尾平段各 {m.landing:.3f} m。全梯净宽 8000，"
      f"阶边至两阙外廓至少 {m.tower_clear:.3f} m。阙堂净门 4000 × 4400，两门分向东西。"
      "值堂上为实心阙身，承台至银盘顶 +62，月珠顶 +66。按两座独立构件放样。",
      "阶顶折向东南至 I39。南走西磴经 I40 分道，西转 I19 往娄宿，继续南行至 I08。"
      "东去 I20，在 I20 至 I57 的 30 m 里，8 m 驿道与 6 m 共用交通带依总控分开读数。"
      "进出 TG-F 的车马按 I20、I57 净 6 × 6.5 m 对接。石桥通行面保持 8 m，桥下与桥上不互设坡道。",
      "### 驿道石桥",
      "桥面 +26.00 m，承板厚 1200，板底 +24.80 m。通长 38 m，南北 10 m，两边各设 1 m 栏板。"
      "西台、分水墩、东台依次占 4、3、7 m。西孔出水向西南斜折，东孔直通草场北牧区。")
    table(["部位", "净跨 m", "下方控制面", "中心净高 m", "全截面下限 m", "检验边界"], [
        ("西孔 W3", 15, "汛面 +19.60", f"{s.cross['POST_BR']:.3f}", f"{s.wet_edge:.3f}", "H08 来水按板北缘最高汛位"),
        ("东孔 I37", 9, "牧道 +19.00", f"{s.cross['I37']:.3f}", f"{s.creek_edge:.3f}", "净 4 × 5.5，侧余 2 / 1"),
        ("驿传清涵", 2.6, "汛面 +23.60", f"{s.cross['POST_CUL']:.3f}", f"{s.cul_edge:.3f}", "涵北端距折点 6 m")])
    p(f"石墩至西孔清水带最近 {min(v[0] for v in s.stone.values()):.3f} m。"
      "西孔按桥位最大 5 m 水带从上游检到出水弯，东孔按全宽牧道检到北牧区。"
      "驿使沿桥面换乘，牧群在桥底东孔穿越。两股动线在平面投影相交一次，高差由桥体承担。",
      "### 草场与试马场",
      "驿马过桥下东孔，从北牧门入北牧区。监马经西北牧门进东牧区。两者可用中央草甸，南缘保留林带。"
      "西南洼地的饮马塘在林带以西，塘水由 H09 交瑶池片区，沿劲草山东麓南下，穿桃园西侧独涵。"
      "东南试马场仅通西南马门，点验路线止于场内，观马台和记时案不占口。"
      "林南蟠桃园、瑶池西北入水和下游环池路涵洞由 TG-E 承接。",
      "草场与北门的驿马见第三节。白义和逾轮出栏、监南车坡及净污两路见第二节。"
      "[西北天门与瑶池图](西北天门与瑶池图.svg) · [天厩驿与御马监布局图](天厩驿与御马监布局图.svg)")


def book_herd(book, m):
    p, table = book.p, book.table
    c, h = m.c, m.h
    p("## 二　御马监与套车场",
      "以监北门 D_NG 为 u、v 原点，车道居中，西厩东署。监北门接传舍对街，南门过放车线下接瑶池。"
      "马匹交接、归牧和病马绕行各有去处，来车和客马横穿仍需按次序放行。"
      "[分厩与值守原文](御马监分厩与值守.md) · [内部布局](御马监内部布局图.svg) · "
      "[跨阶段依据](../跨阶段设计记录/天庭/御马监.md) · [八骏异名考据](../考据资料/御马监天马与分厩.md)")
    book.image(2)
    p("### 近院二十八栏",
      "院西由北向南为静厩、御厩、乘马厩、备用厩、客马厩。御厩西四位属主车，东四位属副车。"
      "浮云、赤电、绝尘轮驻乘马厩，预留位只留给有归期的当批。休整四栏与归队两栏从南巷出入。"
      "各栏用开口框，栏体外包盒不可整块生成实心碰撞。")
    rows = []
    for tag, j, name, rect, direction, width in h.pens:
        k = len(rows)+1
        u, v = midrect(rect)
        rows.append((f"TG-D-PEN-{k:04}", f"{tag} {j+1:02}", name+("（"+ALIASES[j]+"）" if tag == "御厩" else ""),
                     f"{u:g}, {v:g}", vec([round(n*1000) for n in shape_rect(rect)], " × "),
                     ("北" if direction == "N" else "南")+f" {round(width*1000)}"))
    table(["清册 ID", "厩序", "马名或用途", "栏心 u, v m", "宽 × 进深 mm", "净口 mm"], rows)
    p("### 容量与交班",
      "千匹是全籍口径，含束木山房宿轮牧与在外服役。驿马和客马另记。离厩当天要返回的马保留原位，"
      "静厩满两匹时停调入，马医到原栏处理。客四满后再来只卸客，原御者带车马离开，不在南门候位。")
    table(["场景", "静", "御", "乘", "备", "本籍", "客", "约束"], [
        ("示例夜间", 1, 6, 6, 4, 17, 2, "不推及远场"),
        ("三批各归二匹", 1, 8, 8, 6, 23, 4, "客马再来二匹"),
        ("一匹乘马转静厩", 2, 8, 7, 6, 23, 4, "乘马原位锁定待返"),
        ("改收一匹场外病马", 2, 8, 8, 6, 24, 4, "与上一行互斥，达独立容量上限")])
    table(["岗位", "昼", "夜", "交接与休息"], [
        ("造父、监丞、监副、典簿", 4, 1, "造父只计一次。正堂统调，值官从马籍房至北门核籍。"),
        ("马医与助手", 2, 1, "日守诊治口与药房。夜在静厩北值庐，轮休用官舍西端。"),
        ("厩夫", 4, 3, "三排东端交岗，白日一人兼洗马和替岗，夜兼巡两牧门。"),
        ("牧马与试马力士", 2, 0, "两道西门各一，归后点清关门。"),
        ("草料力士", 2, 1, "草库、料库、煮料房分置，夜从料房送草。"),
        ("车马力士", 2, 2, "东场引车、西厩接马。夜守南门两侧。"),
        ("合计", 16, 8, "按岗轮换，力士与厩夫回力士院。夜值房只供交接和短歇。")])
    p("东侧从北往南依次为监署正堂、马籍房、官舍、草库与料库、煮料房、养马力士院、鞍辔库和套车场。"
      "交班时监丞管厩，监副管车，典簿在马籍房与交接台核马籍和草料。官舍西端靠近通往医馆的横巷。",
      "### 白义出栏与同院反查",
      "白义占西端加宽栏。工作体型为收翼宽 2600、高 3700、牵点前 1900、后 1700 mm，"
      "两侧牵护各计 600，合扫宽 3800。由 (−75.2, 34) 北行至 v = 26，R3 左转至 v = 23，"
      "沿西北牧门出，过两个 R8 弯到东牧区。门闭先止，另验栏前 180° 折返。饮槽贴端墙，饲槽在后壁。"
      "归栏按反向重算，前、后悬不互相代替。")
    table(["复核项", "路线或对象", "最小余 m", "适用条件"], [
        ("白义北出", f"{h.white.distance:.3f} m", f"{h.hits['放牧'][0]:.3f}", "5600 净口，门柱内皮"),
        ("栏前折返", "R3 半圆", f"{h.hits['栏前回身'][0]:.3f}", f"距端槽 {h.tap_margin:.3f}"),
        ("反向归栏", "东牧区至白义栏", f"{h.hits['归栏'][0]:.3f}", "全程收翼"),
        ("牧门侧余", "6200 × 4800", f"{h.gate_margin:.3f}", f"竖向扣坡后余 {h.head:.3f}"),
        ("东牧区展翼", "18 × 18 m 净地", f"{h.spread_gap:.3f}", "展翼宽 8800，按外接圆任意转向"),
        ("逾轮（超光）", "御厩东组经西南门", f"{h.test_hit[0]:.3f}", f"场内实件另余 {m.field_gaps['逾轮']:.3f}"),
        ("诊治", "乘马一栏至医馆东南口", f"{m.actual['病马'][0]:.3f}", "避开提筒、洗马场、套车场"),
        ("接客马", "西口至客一至客四分别试行", f"{min(m.actual[k][0] for k in h.guest_runs):.3f}", "按实停车位验，先清车道")])
    p("普通单匹牵行按前 1650、后 1550、半宽 850 mm。西巷主轴 u = −92，避开 u = −88 的医馆提筒。"
      "病马过南缘 v = 96.5，从 u = −60 向北入诊。洗马仅短系，洗毕归原位。"
      "逾轮只占东组原栏，经西南马门至试马场，最后一弯用 R6。未另设超光独院，未把点验环道计作车路。",
      f"白义从 +24 坪至 +22.50 牧门，落至 +18，最大坡度 {line_metric(h.white_grade):.3f}%。"
      f"西南马门 +20.26，点验道最大 {line_metric(h.test_grade):.3f}%。"
      "北巷实净 5680，背巷实净 4000，两端各划 5000 纵向牵行带。东端交缰不侵车道。"
      "若白义模型变宽，优先退栏线并重验转身，保住门洞。",
      f"按清册障碍反查回程，病马归栏余 {m.actual['病马回栏'][0]:.3f} m，逾轮归栏余 {m.actual['逾轮回栏'][0]:.3f} m，"
      f"四条客马返场路线最小余 {min(m.actual[k+'返场'][0] for k in h.guest_runs):.3f} m。"
      f"三类普通牵行在折返点用全向包络圆复核，最小余 {min(m.turnback.values()):.3f} m。")


def book_yard(book, m):
    c, y, w = m.c, m.y, m.rain
    p, table = book.p, book.table
    p("### 两辆礼车并停与转向",
      "套车场地标 D_COACH 的外框 u = 19.5 至 90.5，v = 85 至 143。"
      "西口轴 v = 114，净 8000，行车由南门过西口入场，出场仍走此口。西口外侧弯缘局部拓至 u = −4，"
      "入南直道后收回 ±3。进车转弯不借试马场、洗马场或客马厩。图 05 标甲、乙、丙三处控制姿态。",
      "总控礼车以运动轴为基点，向前 5500、向后 3500，宽 3200，高 4800。"
      "静置清册取车身底心，沿前向比运动轴前移 1000。每次移动一车，另一辆的实车外廓始终留作障碍。"
      "直线接切圆，转弯半径 12000，平移换线用两个反向圆弧，前进完成转向。")
    marks = []
    for k, pose in y.park.items():
        body = bound(hull(pose, y.body))
        marks.append((k+" "+("靠棚待发" if k == "N" else "南半进车"),
                      vec(pose[:2]), "西 180°" if k == "N" else "东 0°",
                      vec(midrect(body)), vec(y.pads[k]), vec(body)))
    table(["车位", "运动轴 u, v", "车头", "底心 u, v", "12000 × 6000 划位边界", "实车边界"], marks)
    p(f"表中边界依西、北、东、南排，单位 m。两车同时静置的车身净距 {y.park_gap:.3f} m。"
      "N 车头朝西，S 车头朝东。S 出时先到东侧，以 (69, 114) 为圆心调头，从 N 的南侧绕行。"
      "N 出直接回西口。两车进出都在监内完成转向。",
      "工况按运动轴从 I07 入场或由车位驶回 I07。出场逐一压中南门和 I53，"
      "将车身前后悬均计入扫掠。图上按 I53 截取轴轨，车鼻会越线。下表给出全程扣除采样误差后的保守距离。")
    table(["工况", "路线平距 m", "姿态数", "固定障碍", "固定余 m", "另车位", "另车余 m", "最大采样扣减 mm"],
          [(k, f"{run.distance:.3f}", len(run.points()), y.clear[k][1], f"{y.clear[k][0]:.3f}",
            y.other[k][1], f"{y.other[k][0]:.3f}", f"{max(part[2] for part in run.parts)*1000:.3f}")
           for k, run in y.routes.items()])
    pairs = []
    for k in y.routes:
        for obs, record in (("固定", y.clear[k]), ("车辆", y.other[k])):
            gap, name, pose, adjust = record
            pairs.append((k, obs+" "+name, at_mark(pose, c.ref("D_NG")), f"{gap+adjust:.4f}",
                          f"{adjust*1000:.3f}", f"{gap:.4f}"))
    table(["运动", "控制物", "运动轴世界 XY m / 偏航", "样点距 m", "扣减 mm", "可用余量 m"], pairs)
    p(f"四程共 {sum(len(r.points()) for r in y.routes.values()):,} 个姿态。各姿态用有向矩形与障碍边做分离轴相交检验，"
      "分离后取双向角点至对边最短距。单步平距 Δs 不超过 40 mm。直行扣 Δs/2，"
      "弧上扣 `Δs × (1 + ρ / R) / 2`，ρ 是轴点至外廓最远角，R 为转弯半径。"
      "固定物同时核车场边界、门垛、场口扇、棚面投影边、内外弯缘、岗位及清册实件。",
      f"最不利固定余量 {min(r[0] for r in y.clear.values()):.4f} m，"
      f"距另一车最小 {min(r[0] for r in y.other.values()):.4f} m，均超出总控所需 {c.car['margin_m']:.2f} m。"
      f"场坪 +21 至南门 +20，最急 {y.worst_grade:.3f}%。"
      "以最大前悬核坡差 275 mm，按总控预扣俯仰 450 mm。净高 6500 减车高 4800 再减 450，尚余 1250。"
      "坡折以姿态上界复核，未模拟轮悬或马匹动画。",
      "### 门口如何交班",
      "来车前，靠棚 N 可留一车，南位 S 须空。上端收到来车，要等整车离坡入场再交牌和卸驾。"
      "两位均满时牌留上端，先清场。N 入、S 已占的组合仅是备用的几何反查，不作为准许放车的班次。",
      "归牧和来车同时到，御马从西北门回，备用马从西南门入，来车从南门东转。北门轮牧马未发先等，"
      "车道空档才西行。接马人从场内引马过西口，到客马栏后恢复通车。散席前反向牵回，马入场才解开内道。",
      "坡上只认一枚通行牌。下端候在瑶池宫东门外回车场，上端候在套车场内。"
      "无车的一端若持牌，由人步行送到另一端，途中禁放车。引车人送牌时接马人守门，暂不交马。"
      "I53 是放车控制线，无停车位。I53 至 I07 保持 +20.00，15 m 直线内不排第二辆。"
      "本次验至 I07，下坡全线与瑶池宫回车场另属 TG-E。",
      "### 清供与封闭污排",
      "北渠 H11 绕驿西、北两墙，走驿传之间，在 POST_CUL 下折过街至 STORE。"
      "低池工作水面 +22，经 BARN_W 分向 TROUGH、VET、WASH_TAP。工作水面 +20.90 的低井"
      "用 32 m 浸没联管接乘马厩东侧提筒，管轴 +20.45。井面与高箱分开计。"
      "客厩管随地坪下落。静厩、马医各有独用器具。")
    table(["用水", "取水点", "举升 m", "工作水面", "出水下缘", "可用静水头 m", "防倒灌"], [
        ("三排与静厩", "TROUGH", f"{w.rise:.3f}", "+26.40", "+25.15", f"{w.end_head['御西']:.3f}", "嘴高出槽 230 mm"),
        ("客厩", "TROUGH", f"{w.rise:.3f}", "+26.40", "+22.15", f"{w.end_head['客厩']:.3f}", "专管落槽"),
        ("药房", "VET", f"{w.vet_rise:.3f}", "+23.60", "+23.15", f"{w.end_head['医馆专用']:.3f}", "独立提筒、独盂"),
        ("洗马场", "WASH_TAP", "重力", "+20.20", "+19.60", "0.600", "嘴与沟口分设")])
    p("高箱回管从东端回到横干，Ø160。端管沿槽背起，嘴下缘高出地坪 1150，槽唇高 920，"
      "两者间保留空气。端件高度含出水嘴，折剖的槽身高度只量至槽唇。"
      "厩坪高于低井，未提水时停供。只验静水位差、敞口和空间，流量、提水功率和沿程损失需负荷条件。",
      f"洗马清供嘴下唇 +{w.lip:.2f}，独排汛位 +{c.n('DRAIN','flood_m'):.2f}，"
      f"断空 {w.air:.3f} m，要求至少 {w.seal['air_gap_min_m']:.3f} m。"
      "净嘴与格栅水平相隔 10 m，中间为敞坪。洗马水从 DRAIN 入 SAND，过独立沉沙池后到墙外 TREAT。"
      f"封闭净水塘堤顶 +{w.rim:.2f}，汛面 +14.80，余 {w.free:.3f} m。没有出水口，满塘停洗、封边清运。",
      "距离按水面外缘计算。表中通长值为排沟、池、塘至对方全部相关线段和水面中的最小者，"
      "与指定两座水体的净距各自受检。W6 仅取桃园隔离参照。")
    table(["对照", "通长最近处", "水边距 m", "下限 m", "指定水体", "净水塘至其水边 m", "下限 m"],
          [(g, " / ".join(w.banks[g][1:]), f"{w.banks[g][0]:.3f}",
            w.limits["minimum_bank_gap_m"]["/".join(sorted((g, "W4")))], tag,
            f"{w.ponds[k]:.3f}" if k else "—", next((limit for source, j, limit in w.limits["pond_pairs_m"]
                                                   if j == k and source == "TREAT"), "—"))
           for g, k, tag in [("W3", "DRINK", "饮马塘"), ("W3", "STORE", "蓄水池"), ("W5", "GREEN_SRC", "翠水泉"),
                             ("W6", "PEACH_SRC", "桃园泉"), ("W2", None, "引渠")]])
    p(f"净水塘和饮马塘中心平距 {dist(c.ref('TREAT'), c.ref('DRINK')):.4f} m，"
      f"分别扣半径 9 m 与 17 m，余 {w.ponds['DRINK']:.4f} m，按厘米读作 {w.ponds['DRINK']:.2f} m。"
      "W5 从监东南 GREEN_SRC 独出，经 H10 交接。W4 和 W3、翠水、桃园泉之间均无连管、串塘或溢流口。")


def book_post(book, m):
    c, d, s = m.c, m.relay, m.spans
    p, table = book.p, book.table
    p("## 三　天厩驿与传舍",
      "两院都在驿道北。西院专司递送，东院迎使候旨。驿使在南面西入东出，放牧队从西墙下桥。"
      "来使抵馆先登记，辨验信物后分住两翼。后廊接旨不用穿过寝间。")
    book.image(3)
    p("### 一路换乘，一路出牧",
      "D_POST 作院图原点。长厩南向十栏，西侧牵牧，东侧备马，厩前固定退马柱和备马柱。"
      "急文值房门朝北，铜漏刻在西，中央符节验印案，东架放分路封筒。西入门 u = −17，东出门 u = +17，净宽各 4800。"
      "沿西道北上至 v = 9，经两次 R6 转向，从东口回到驿道。两侧系马在换乘带北边，步行验符在南边。",
      f"单匹牵行放样前 1600、后 1500、半宽 820 mm。换乘轴总长 {d.run.distance:.3f} m，"
      f"全程 X 不回折。固定物实测最小余 {m.actual['急递'][0]:.3f} m，"
      f"与放牧主流的全向包络净距 {d.sep:.3f} m。退马、备马两条支线另量，"
      f"离这两股主流至少 {d.posts_gap:.3f} m。引马人站在交缰位接递，系柱和马身都不挡急文正线。",
      "出牧从西侧厩前沿 u = −26 南下，遇西墙退进处斜出，接 CREEK，沿溪东岸西去。"
      "每匹依次步牵，转折处按任意朝向的包络圆。门前和桥下均不组织成群并排奔跑。")
    table(["位置", "验证值", "方法或限值"], [
        ("西墙提栅", f"门中 +{d.exit_floor:.3f}，最不利 +{d.exit_top:.3f}", "计斜穿马体角点、墙厚及上坡"),
        ("提栅净高", f"{d.gate_clear:.3f} m", "提栅底 +31.60，控制 5.50"),
        ("牧道水平", f"半径 {d.rad:.3f}，单侧余 {d.margin:.3f} m", "净宽 4000，全向牵行"),
        ("门边侧余", f"{d.grazing:.3f} m", "扣开口两墙和实厚"),
        ("牧道最大坡度", f"{d.maxgrade:.3f}%", "总控上限 18%，步牵"),
        ("路缘平行段", f"{d.parallel:.3f} m", "牧道 4 m，驿道 8 m，各扣半宽"),
        ("清渠最近处", f"{d.clean_gap:.3f} m", "牧道外缘至驿北渠水边"),
        ("桥下穿行", f"净 {s.cross['I37']:.3f} m", "要求 5.50，桥东孔直通北牧门")])
    p("### 驿传间石涵",
      "H11 接蛟龙山上游分引，经 ELBOW、NORTH_D、POST_DITCH、POST_CUL 入监西北池。"
      "水路在 POST_CUL 转向，盖石与两侧壁同折。北段沿 Y 正向 6 m，西南段顺 STORE 方向 10 m。"
      "板底 +25.00，板厚 1000，净孔宽 2600，两侧涵壁厚 700，最低落至 +21.00。"
      f"对裁口后的实际壁线检距，2 m 清渠外缘至涵壁最小 {s.bore_placed*1000:.2f} mm。"
      f"涵口全断面的两端均出车缘，最小超出 {s.mouth_margin:.3f} m。"
      "图 05 的涵内顺水长度按转折展开，过街斜长与车道横宽分别标明。",
      "### 使团进馆",
      "传舍 D_HOST 和御马监 D_NG 的共同门轴为 X = −560。传舍南门在 Y = −822.50，"
      "至监北门中心线 26.50 m，途中横过驿道。进馆沿中道，西案登记、东台辨伪。"
      "西翼甲乙丙各自开门，各有外间、内寝、卧榻与行笥架。东翼三间随从房各四榻。"
      "两翼各间独立切顶，客房门扇关闭时阻视。")
    table(["迎宾堂出发", "复核净宽 m", "控制物"], [
        (name, f"{gap:.3f}", obj) for name, (_, gap, obj) in m.passages.items()
        if name.startswith(("迎宾", "来使", "随从"))])


def book_wen(book, m):
    p, table = book.p, book.table
    c, s = m.c, m.spans
    p("## 四　文昌宫与架空阁道",
      "文昌宫北面建殿，西门内为收文厅，东厢分功名司、仙籍司。廊道在北墙以外的上空，"
      "投影落在同一张图内。地面层只能走宫门和驿道，廊上只能向东、西两端离开。")
    book.image(4)
    p("### 呈文与分案",
      "D_WEN 为院图原点。I38 在西门外，来文经过西门先到收文厅。厅北置登记长案和牒匣，"
      "南侧有交发案与四座分案架。留出东西贯通的 4200 净道，从东门分往内庭。西门关闭时，"
      f"可自南门入庭，经收文厅东口到案前，闭扇条件下实测净宽 {m.closed_west:.3f} m。",
      "北行登三组八级御阶，每级 125 × 400。主殿面阔十一间，外柱轴距合计 54 m，进深三间合计 21 m，"
      "殿心 +11.00。柱脚外 860 方、内 980 方，檐柱径 500，内柱径 640。"
      f"回廊最小净宽 {m.porch:.3f} m。正中考校大案朝南，身后依次为坐榻和文运碑屏。"
      "案东西分置判笔和呈卷，侧案供合勘，明间不立中柱。",
      "东厢北为功名司，分州县学籍、科举和榜册。南为仙籍司，分仙籍总簿、任期辖境及考课，"
      "核案在两列架之间。每司北、南各六架，背板算入 550 实深，前开取卷，两侧取卷净距 4850。"
      "北台 +10，南台 +9，庭内联坡宽 4800，长 12 m。两司同制，标高相差 1 m。")
    table(["通路", "轴线 u,v m", "扣障碍后净宽 m"], [
        (tag, " → ".join("("+vec(pt)+")" for pt in path), f"{m.walk_gaps[tag]:.3f}")
        for tag, path in m.walk.items()])
    p("上表中南门路线按入宫方向列，图上箭头按出宫方向。由南门先走到 v = 79，转西在驿道接上 I02。"
      "到 TG-B 后由 WEN_FORK 向东，经 B_INBR 过引水道登上台。这里沿既定路网交接，未另开跨界口。",
      "### 廊上廊下",
      f"I05 接紫微西垣廊门，跨引渠后沿文昌宫北侧向西，越驿道接 I06，折展 {length(s.deck):.3f} m。"
      "两端行走面同为 +25.00，整段无高差。梁板下皮 +23.80。板宽 5200，栏内净 4000，"
      "两侧栏厚各 300、高 1250，廊柱径 280，廊顶梁下 +29.80，檐展 6600。"
      f"{len(m.arcade)} 对柱在栏外，不侵通行带。板南缘与宫北墙轴相距 9400。"
      "不设下驿道、文昌宫的台阶、门口或落客平台。I06 以西转瑶池、跨车道及接北廊由 TG-E 承接。",
      "廊道没有额外总控地标，物件借 D_WEN 基点。GAL_FLOOR、GAL_WALL、GAL_ROOF、GAL_BASE 各自成组，"
      "与文昌殿屋顶触发体分开。I05 斜缝沿 A_GAL 至 I05 的来向，用总控四角裁板、栏和屋顶，"
      "不以本侧廊心的法线替代。I06 为正缝。清册的异形件先给沿材轴的外包尺寸，"
      "再在 note 中给出整数世界毫米 XY 裁边点，施工按顺序闭合。斜缝角点可跨共享分界，接收侧不得重叠摆板。")
    table(["穿越处", "受控面", "跨中净高 m", "边缘保守值 m", "近墩", "基础退距 m"], [
        ("W2 引渠", "汛位 −0.80", f"{s.cross['GAL_IN']:.3f}", f"{s.water_edge:.3f}", "P10 / P11", f"{s.minbank:.3f}"),
        ("POST 驿道", "路中 +14.00", f"{s.cross['GAL_R']:.3f}", f"{s.road_edge:.3f}", "P02 / P03", f"{s.minroad:.3f}")])
    p("引渠全断面另取上游汛位 −0.70 作上界。驿道以 GAL_R 北侧上坡至板边的高差扣减，"
      "两处均保持净空。方墩与基础使用世界轴正放，墩身 2400 方，基础 3200 方、厚 1400。"
      "按完整基脚到 W2 与 POST 的折线最近距扣半宽，要求至少退 2 m。")
    station = gal_stations(s)
    table(["墩", "X m", "Y m", "距 I06 沿程 m", "基底 Z", "至渠 m", "至路 m"], [
        (f"P{i:02}", f(x), f(y), f"{station(x):.3f}",
         f"{next(o['world_cm'][2] for o in m.plates[4] if o['name']==f'阁道 P{i:02} 基脚')/100:+.3f}",
         f"{s.feet[(x,y)][0]:.3f}", f"{s.feet[(x,y)][1]:.3f}")
        for i, (x, y) in enumerate(s.piers, 1)])
    p("墩脚底标高按可玩山地分阶预设。放坡、岸形或底座变更后应重算净距。"
      "剖面用于游戏场景建模，不包含地基承载力、材料强度或现实桥梁结构计算。")


def book_control(book, m):
    c = m.c
    p, table = book.p, book.table
    p("## 五　地标、轴线与水位",
      "以下均从总控文件解引用。外廓是地标定位箱，附属服务构件可依同一父基点在本区另处放样。"
      "例如马医馆夜值庐、监西牧门、石涵和文昌北侧廊墩。不可把地标箱直接生成实心碰撞。")
    table(["定位", "名称", "底心 X, Y, Z m", "外廓 L × W × H m", "母本", "占用或关联人", "父级显隐组", "件数"], [
        (k, c.land[k]["name"], vec(c.ref(k)), vec(c.land[k]["size_m"], " × "),
         c.land[k]["arch_style"], "、".join(c.land[k]["people"]) or "无专属",
         c.land[k]["fade_group"], sum(q["building"] == k for q in m.rows)) for k in LAND])
    p("### 道路与上层廊线",
      "表内坡度按线段两端高差除以平距，正为升、负为降。金阶按整段总升校核，踏面及歇台分别按 001 放样。"
      "行列只表方向，I20 至 I57 由 TG-F 建共线段，D 侧止于两端接面。")
    roads = []
    for name, path in c.alignments.items():
        d = 0.
        for u, v in edges(path):
            a, b = c.ref(u), c.ref(v)
            run = dist(a, b)
            d += run
            roads.append((name, key_point(u), key_point(v), vec(b), f"{run:.3f}", f"{d:.3f}", f"{slope(a,b):+.3f}",
                          f"{c.roads[name]['width_m']} × {c.roads[name]['clear_m']}"))
    table(["控制线", "起", "终", "终点 XYZ m", "段长 m", "累计 m", "坡 %", "净宽 × 高 m"], roads)
    p("### 逐段水工复核",
      "按来水至去水列。节点的 Z 是常水面。逐段核常水、汛位都下降且常水在床底与汛位之间。"
      "首节点若为池塘，宽度栏取直径。W3 的 MED、WASH 在分槽渠接出。W4 止于 TREAT。")
    water = []
    for idx, (key, path) in enumerate(c.runs.items()):
        family = "W2" if key == "IN" else "W5" if key == "GREEN" else "W4" if key == "DIRTY" else "W3"
        for j, k in enumerate(path):
            val = m.rain.drop[path[j-1], k] if j else ()
            water.append((family+" "+key, k, c.node[k]["name"], vec(c.ref(k)[:2]),
                          f(c.n(k)), f(c.n(k, "bed_m")), f(c.z(k)), f(c.n(k, "flood_m")),
                          vec(val, " / ") if j else "起"))
    table(["流段", "点", "用途", "X, Y m", "宽 m", "床底", "常水", "汛位", "常水 / 汛位降 m"], water)
    p("### 净管折点",
      "下列为相对 D_NG 的水平管轴端点，Z 用世界米。高箱、立管和受水器具沿各自端件放样。"
      "低位井管与高箱分管在平面相近处竖向分离。高位饮槽与 W4 无共用支管。")
    table(["管件", "名称", "起 u, v, Z", "终 u, v, Z", "平长 mm", "外径 mm"], [
        (f"TG-D-PIPE-{i:04}", tag+str(j+1), vec(a), vec(b), round(dist(a,b)*1000), 160)
        for i, (tag, j, a, b) in enumerate(m.rain.pipes, 1)])
    p("## 六　二十道交接面",
      "沿总控 direction_refs 从起点看向终点，左下、右下、右上、左上依次为 A、B、C、D。"
      "每面五点由两侧层原点加各自毫米坐标复原，再按中心、半宽、方向、净高单独重建。"
      "水面中心按常水，过水限界由渠底至汛位上 800。所有数值逐轴整数相等，容差为零。",
      "由 001 纸面定位块与两侧端线反算水平毫米坐标，逐一对照图内接面四角、上下限和两侧层原点。"
      "I05、I06 另取 004 实件的栏内裁口，I53、I07 取车轴过线姿态。共线段按接口限界单列。")
    table(["编号", "名称", "接层次序", "宽 × 高 m", "邻段最大坡 %", "限坡 %", "中心及四角偏差 mm"], [
        (k, c.ports[k]["name"], " → ".join(v["sublevel"].removeprefix("L_TG_") for v in c.ports[k]["ends"]),
         f"{c.ports[k]['width_m']} × {c.ports[k]['clear_m']}", f"{c.grades[k]:.3f}",
         f(c.ports[k]["grade_max_pct"]), 0) for k in PORTS])
    table(["面", "世界中心 mm", "A 左下 mm", "B 右下 mm", "C 右上 mm", "D 左上 mm"],
          [(k, *(vec(pt) for pt in c.seams[k])) for k in PORTS])


def book_review(book, m):
    p, table = book.p, book.table
    p("## 七　施工验收与继承",
      f"接手基线 `{BASELINE}`。本区验算使用 `{m.c.d['contract_version']}`，归一换行后的源摘要 "
      f"`{m.c.digest}`。本轮为单人自审。仅裁决本区第二阶段放样与出图，不代替相邻区验收或实玩。"
      "本轮无需制作人决断。",
      "### 图文联查",
      "本册为 TG-D 分区主文档。四张现行施工图在对应章节直接嵌入。旧图供方位、职责和动线核对，"
      "精确坐标、敞口、高差、车马和水面取只读放样表。下列联查在分区权限内完成。")
    table(["图文", "复查内容", "状态"], [
        ("TG-D-001 至 004", "四块并集、通路、标高、接面、构件编号与相对链接", "本轮生成，逐图回读"),
        ("[钟山天庭总图](钟山天庭总图.svg) · [TG-00](天宫UE5总控与坐标分区图.svg)",
         "天门、三台、御马监及瑶池方位，分层和水系来去", "核对，原图保留"),
        ("[西北总图](西北天门与瑶池图.svg) · [驿监总图](天厩驿与御马监布局图.svg) · [内院](御马监内部布局图.svg)",
         "双阙夹道、驿馆在北、监在南、东西分工、马医与静厩", "旧图概略关系见下表"),
        ("[紫微](紫微垣内宫图.svg) · [三台](三台地势剖面图.svg)",
         "I05 接西垣，I02 续文昌岔，W2 由 H05 至 H06", "核对，无本区改图项"),
        ("[瑶池宫](瑶池宫整体布局图.svg) · [北廊](瑶池宫北廊图.svg)",
         "I06 以西高廊，I07 以下车坡，H10 翠水从北来", "核对，E 续接"),
        ("[桃园](蟠桃园整体布局图.svg) · [桃园水系](蟠桃园水系与桃林图.svg)",
         "北面草场、隔林、饮马塘南涧在园西。桃园独泉", "核对，E 续接"),
        ("[劲草山](劲草山区域地形图.svg) · [束木山](束木山区域地形图.svg)",
         "I40 西岔往娄宿，房宿轮牧与近院分计", "核对，无本区改图项"),
        ("[蛟龙山](蛟龙山区域地形图.svg) · [七宿](蛟龙山七宿图.svg) · [西段](蛟龙山西段布局详图.svg)",
         "I20 至 I57 共线，H08、H11 分流交接", "核对，F 续接"),
        ("[主文](天宫布局与星官.md) · [钟山天庭人物](../人物设定/03_钟山天庭.md) · [一期审核](../制作人审美档案/审核记录/天宫UE5总控_V1.md)",
         "人员职责、旧图引用、总控分期边界", "旧文只读，合编与全局联验待总控")])
    p("### 取舍与复查条件",
      "沿用[制作人画像](../制作人审美档案/制作人审美画像_v2.md)及[裁决案例](../制作人审美档案/裁决案例库.md)的审核边界。"
      "本册不增神话异名、具名人物、接面或主线规则。逾轮与超光同马，仍在东组，只在试马场点验。")
    table(["级别", "定位与问题", "本区处理", "代价及重查时机"], [
        ("A", "旧布局图桥下只示牧道与溪水的上下关系", "按总控分西水东牧两孔，8 m 车面不变", "移墩、涨水、改坡即复验"),
        ("B", "D_MED 已定位三排南侧，静厩仍须紧邻夜值", "保留南侧药房和东南诊口，以同一 D_MED 管北侧隔离值庐，静厩在庐南", "增加一间短值庐。若不分日夜值守，重审距离与交班"),
        ("B", "白义实模尚未锁定", "按收翼 2600、牵护各 600 和展翼 8800 放样", "牺牲西端等分栏，实模关节或附具变化重扫"),
        ("B", "套车场原留有双车转弯条件", "靠棚 N 向西、南位 S 向东，车棚留在北缘，西口拓弯", "单牌不变。半径、棚柱、车体改变须重新验四程"),
        ("B", "低井水面低于厩坪，背巷还须通行", "封井移东端，另设两处提筒与独立落嘴", "增加联管和提水工序。实际需求确定后复核流量与损失"),
        ("B", "清渠在驿道下斜折，直壁挡水", "盖石和涵壁同折，按裁口落位", "增加斜缝。改路宽、折角或涵长重算两端"),
        ("B", "阁道无独立地标，跨区斜榫无法用直缝", "共用 D_WEN 基点，分组及接缝独立，十三座方墩落岸", "墩高是地形工作值，岸形、岩座或邻层接缝变更时重验")])
    p("### 相机与白盒",
      "遵循[俯视角 CRPG 室内与建筑相机技术方案](../技术参考/俯视角CRPG室内与建筑相机技术方案.md)。"
      "梁下 200 设屋顶剖切线。瓦顶、悬灯和附檐件按 RoofShadow 保留投影，切墙需封顶。"
      "VisionBlocker 另随门扇开合更新阻视。Solid 桥板与行走面保持承重碰撞。"
      "阁道与殿堂、桥上与桥下分别判楼层，不将整区作为一个屋顶切换组。"
      "下列均是待实玩观察点，未写入 UE5，也未执行碰撞烘焙、马匹动画或动态水工模拟。")
    table(["前情", "操作", "应见结果"], [
        ("急文换乘，驿马同时下牧", "从南门跟随至桥孔，切换 35°、45°、60° 视角",
         "桥上车辆与桥下牵行各层可辨，板面不被误切，西孔不出马"),
        ("N 位已停，S 车上坡", "按牌进西口、停车卸驾、分批牵客马，再由 S 车掉头出发",
         "全车离道后才可横穿。车头与棚柱、另一车均不擦碰，坡内不交会"),
        ("白义在西端、牧门先闭后开", "栏前掉头，开门后收翼出牧，至东牧区展翼并回栏",
         "牵护不穿门柱、翼尖不碰槽壁，归栏不占邻格"),
        ("使团已分住两翼", "从西翼内寝转到迎宾堂，再至候旨廊", "只换相应屋顶，关扇后隔壁仍阻视"),
        ("一人在阁道，一人在下方驿道", "轮换队首与视点，再从西门进收文厅", "廊板不穿洞，不吸附到上下层，不生成下行捷径")])
    p(f"清册中 {len(m.doors)} 组铰接双扇门各转 90°，扇尖步距不大于 10 mm，每步扣半步。"
      f"与独立陈设最少余 {m.hinge_gap:.3f} m。马医馆西扇原扫到净水盂，已将盂移至 (−82.5, 88.9)，"
      "净管从 VET 先南后东。通行按门扇全开复核。开门时的队员站位、马匹动画与交互时序仍待白盒观察。",
      "ActorFloor 和 ViewFloor 分开，隐藏层禁止鼠标命中，物理及弹道碰撞保留。"
      "出门延迟 0.15 s 恢复，淡变 0.15 至 0.25 s。跨层时上行过 65%、下行低于 35% 才切层。"
      "投射物撞到隐藏楼板时，局部轮廓提示 0.5 s。")
    p("### 负向注入",
      f"以下 {len(m.negative)} 项均在内存副本上测试。只认预期故障码，若静默通过或抛出无关错误即判脚本失败。"
      "提栅过低、直涵挡水与井台侵巷取自本轮回查。")
    table(["序", "反例", "拒绝码", "结果"], [(i, name, code, "拒绝") for i, (name, code) in enumerate(m.negative, 1)])


def book_items(book, m):
    p, table = book.p, book.table
    p("## 八　逐件放样表",
      f"下列 {len(m.rows):,} 件和 [JSON 清册](../技术参考/天宫施工物件清册_TG-D.json) 采用同一数据。"
      "全表共用 `zone = TG-D`、`sublevel = L_TG_XiBei`。每组小标题给出 sheet、building 和 arch_style。"
      "其余字段逐行列全，按 ID 可在 SVG 的 data-object 中查图。表中空格只用于分隔坐标。",
      "每一轴用十进制转整数毫米，核 `10 × world_cm = 10 × building.world_cm + 1000 × local_m`。"
      "size_mm 为局部 L × W × H，yaw_deg 以底心为轴。门扇按全开位，滑栅按完全收回位。"
      "栏框、窗洞、环池、坡面、檐顶和斜裁件按说明生成实形，禁止把外包尺寸整体填实。"
      "埋管长度给平面投影，高度含坡差。相机字段控制表现或阻视，不得据此省略实体碰撞。")
    n = 0
    for i in range(1, 5):
        sheet = f"TG-D-{i:03}"
        p(f"### {sheet}　{BOOK[i-1]}　{len(m.plates[i])} 件")
        for parent in LAND:
            group = [o for o in m.plates[i] if o["building"] == parent]
            if not group:
                continue
            b = m.c.land[parent]
            p(f"#### {sheet} · {parent}　{b['name']} · {b['arch_style']}　{len(group)} 件")
            table(["id", "name", "world_cm", "local_m", "size_mm", "yaw_deg", "fade_group",
                   "camera_rule", "material_group", "note"],
                  [(o["id"], o["name"], vec(o["world_cm"]), vec(o["local_m"]), vec(o["size_mm"], " × "),
                    f(o["yaw_deg"], 6), o["fade_group"], o["camera_rule"], o["material_group"], o["note"])
                   for o in group])
            n += len(group)
    need(n == len(m.rows), "BOOK_TOTAL")
    p(f"本表共 {n:,} 件。末行以上按主图归件，跨图重复投影只计一次。")


def old_measurement(pages):
    """只复用完全相同 SVG 的上次签发记录。--edge 始终从头截屏并实测。"""
    if not MANUAL.is_file():
        return None
    s = MANUAL.read_text("utf-8-sig")
    match = re.search(r"^<!-- TG-D-EDGE (\[.*\]) -->$", s, re.M)
    if not match:
        return None
    rows = decode(match[1])
    if len(rows) != len(pages):
        return None
    for (name, raw), row in zip(pages.items(), rows):
        if (len(row) != 12 or row[:2] != [name, digest(raw)] or any(row[7:]) or
                row[4] != raw.count("<text ") or not row[6]):
            return None
    return rows


def manual(m, pages, inventory, record):
    book = Book()
    for writer in (lambda b, model: book_open(b, model, pages), book_herd, book_yard,
                   book_post, book_wen, book_control, book_review):
        writer(book, m)
    book.p("### 实测与复跑",
           "从仓库根目录执行以下三条命令。第一条按放样表生成图册及清册，第二条由原总控独立核查清册。"
           "第三条只读比对成品，强制启动本机 Microsoft Edge 复验四图及本文。",
           "```powershell\npython 技术参考/天宫施工图_TG-D.py\n"
           "python 技术参考/天宫总控校验.py --check --objects 技术参考/天宫施工物件清册_TG-D.json\n"
           "python 技术参考/天宫施工图_TG-D.py --check --edge\n```",
           "Edge 先在临时目录按物理尺寸与 96 dpi 截整张 PNG 并核像素，再载入同一份原生 SVG。"
           "字体就绪后，以 getBBox 和实际文本长检查字框，按真实笔宽检测线段与圆周。"
           "文字边界外扩 0.28 mm，逐图登记裁切、字框相交、压线、空字与越框图元。"
           "检查含尺寸线、引线、轴网和框线。所有临时页面、PNG 和浏览器配置随临时目录释放。")
    if record:
        book.table(["图号", "Edge", "实渲染 px", "字框", "线段及圆", "clips", "overlaps", "lines", "empty", "geometry"],
                   [(name, ver, f"{w} × {h}", n, edges, *results)
                    for name, _, w, h, n, edges, ver, *results in record])
        book.p(f"本轮自审结论为修后通过。四图共验 {sum(r[4] for r in record):,} 处文字、"
               f"{sum(r[5] for r in record):,} 段线及圆。"
               "图纸变更即失效。双车转向、牧门收翼与两层跨越按本册工况成立。"
               "仅覆盖本区施工放样，跨区主文合编与 UE5 实玩仍另验。",
               "<!-- TG-D-EDGE "+json.dumps(record, separators=(",", ":"))+" -->")
    else:
        book.p("本批图纸尚无匹配的 Edge 记录。出图几何已验，渲染结论暂缓。请在装有 Microsoft Edge 的机器执行生成命令并加 --edge。")
    book.table(["交付项", "SHA-256（UTF-8，LF）"],
               [(k+".svg", digest(v)) for k, v in pages.items()]+[(INVENTORY.name, digest(inventory))])
    book_items(book, m)
    return book.value()


LINK = re.compile(r"(!?)\[([^\]\n]+)\]\(([^)\n]+)\)")


def check_manual(text, m, pages):
    all_links = LINK.findall(text)
    pics = []
    for img, alt, url in all_links:
        dest = (MANUAL.parent/url).resolve()
        need(ROOT in dest.parents, "OUTSIDE", url)
        if img:
            need(dest.parent == SHEETS and dest.stem in pages and dest.stem in alt and
                 BOOK[int(dest.stem[-1])-1] in alt, "CAPTION", (alt, url))
            pics.append(dest.stem)
        elif dest.parent != SHEETS and dest != INVENTORY:
            need(dest.is_file(), "LINK", url)
    need(pics == list(pages), "IMAGES", pics)
    section = text.split("## 八　逐件放样表\n", 1)[1]
    table_rows = [line[2:-2].split(" | ") for line in section.splitlines() if line.startswith("| TG-D-")]
    by_id = {row[0]: row[1:] for row in table_rows}
    need(len(by_id) == len(table_rows) == len(m.rows), "ITEM_TABLE")
    for o in m.rows:
        actual = by_id[o["id"]]
        need(actual == [o["name"], vec(o["world_cm"]), vec(o["local_m"]), vec(o["size_mm"], " × "),
                        f(o["yaw_deg"], 6), o["fade_group"], o["camera_rule"], o["material_group"], o["note"]],
             "ITEM_DATA", o["id"])
    return len(all_links)


def html_manual(text):
    """仅实现本册实际用到的标题、段落、代码、表格、图片和相对链接。"""
    def inline(s):
        def tag(match):
            img, title, ref = match.groups()
            if img:
                return f'<img src="{ref}" alt="{title}">'
            return f'<a href="{ref}">{title}</a>'
        clean = LINK.sub(tag, html.escape(s, quote=True))
        return re.sub("`([^`]+)`", r"<code>\1</code>", clean)
    out = ['<base href="'+MANUAL.parent.as_uri()+'/">', '''<style>
    body{font:16px/1.7 "Microsoft YaHei",sans-serif;color:#163939;background:#fffef9}
    main{margin:30px auto;padding:0 28px;max-width:1920px}
    h1,h2,h3{color:#095956}h2{border-top:3px solid #987034;padding-top:22px}
    p{max-width:1000px}a{color:#175f84}img{display:block;max-width:100%;height:auto}
    table{width:100%;border-collapse:collapse;margin:1em 0;font-size:14px;line-height:1.48}
    td,th{text-align:left;vertical-align:top;padding:6px;border:1px solid #cad5d1;overflow-wrap:anywhere}
    th{color:white;background:#164948}tr:nth-child(even){background:#edf3ed}
    code,pre{color:#714813;white-space:pre-wrap;overflow-wrap:anywhere}
    </style><main>''']
    for block in text.strip().split("\n\n"):
        if block.startswith("<!--"):
            continue
        if block.startswith("```"):
            out.append("<pre>"+html.escape("\n".join(block.splitlines()[1:-1]))+"</pre>")
        elif block.startswith("#"):
            i = len(block.split(" ", 1)[0])
            out.append(f"<h{i}>"+inline(block[i+1:])+f"</h{i}>")
        elif block.startswith("|"):
            out.append("<table>")
            for j, row in enumerate(block.splitlines()):
                if j == 1:
                    continue
                cols = row[2:-2].split(" | ")
                tg = "th" if j == 0 else "td"
                prop = ' data-object="'+cols[0]+'"' if len(cols)==10 and cols[0].startswith("TG-D-") else ""
                if prop and not re.fullmatch("TG-D-[A-Z0-9_]+-[0-9]{4,}", cols[0]):
                    prop = ""
                out.append("<tr"+prop+">"+"".join(f"<{tg}>"+inline(col)+f"</{tg}>" for col in cols)+"</tr>")
            out.append("</table>")
        elif block.startswith("!["):
            out.append(inline(block))
        else:
            out.append("<p>"+inline(block)+"</p>")
    return "".join(out)+"</main>"


DOCUMENT_DOM = r"""
addEventListener("load",async()=>{
 await document.fonts.ready;
 const images=Array.from(document.images);
 await Promise.all(images.map(im=>im.decode().catch(()=>false)));
 const measure=im=>[im.alt.split(" ")[0],im.complete,im.naturalWidth,im.naturalHeight,
                    im.getBoundingClientRect().width,im.getBoundingClientRect().height];
 const rows=Array.from(document.querySelectorAll("tr[data-object]"));
 const values={images:images.map(measure), links:document.links.length, rows:rows.length,
  unique:new Set(rows.map(r=>r.dataset.object)).size,
  tables:document.querySelectorAll("table").length,
  invalid:rows.filter(r=>r.cells.length!==10||r.getBoundingClientRect().height<2).length,
  horizontal:Math.max(0,document.body.scrollWidth-window.innerWidth),
  overflow:Array.from(document.querySelectorAll("td,th")).filter(e=>e.scrollWidth>e.clientWidth+1).length,
  edge:navigator.userAgent.match(/Edg\/([\d.]+)/)?.[1]};
 const out=document.createElement("pre");out.id="qa";out.textContent=JSON.stringify(values);
 document.body.replaceChildren(out);
});
"""


def edge_book(text, m, pages, links):
    with tempfile.TemporaryDirectory(prefix="K8-TGD-Book-") as tmp:
        r = read_dom(Path(tmp), html_manual(text), DOCUMENT_DOM)
        need([row[0] for row in r["images"]] == list(pages) and all(
            loaded and min(w, h) > 10000 and min(dw, dh) > 1000 and abs(w/h-dw/dh) < .001
            for name, loaded, w, h, dw, dh in r["images"]), "EMBED", r)
        need(r["rows"] == r["unique"] == len(m.rows) and r["links"]+len(r["images"]) == links and
             r.get("edge") and r["horizontal"] == r["overflow"] == r["invalid"] == 0, "BOOK_DOM", r)
    need(not Path(tmp).exists(), "TEMP", tmp)
    print(f"PASS Edge 说明册  images={len(r['images'])}  tables={r['tables']}  rows={r['rows']}  "
          f"links={links}  broken=0  horizontal={r['horizontal']}  overflow={r['overflow']}", flush=True)
    return r


def report_model(m):
    y, h, w, s = m.y, m.h, m.rain, m.spans
    print(f"PASS {m.c.d['contract_version']} {LV}  parcels={len(m.c.tiles)}  area_m2={m.c.area}  "
          f"landmarks={len(m.c.land)}  seams={len(m.c.seams)}×5×2  mismatch_mm=0")
    print(f"PASS inventory  rows={len(m.rows)}  ID={len({o['id'] for o in m.rows})}  "
          f"schema=OK  mm=OK  doors={len(m.doors)}  pens={m.count['PEN']}")
    for k, run in y.routes.items():
        print(f"  {k}  {len(run.points())} poses  {run.distance:.3f} m  "
              f"fixed={y.clear[k][0]:.6f} m  other={y.other[k][0]:.6f} m")
    print(f"PASS COACH  I53/I07  poses={sum(len(r.points()) for r in y.routes.values())}  "
          f"park={y.park_gap:.3f} m  top={y.top:.3f} m  maxGrade={y.worst_grade:.3f}%")
    print(f"PASS 白义  pen={h.hits['放牧'][0]:.3f} m  gate={h.gate_margin:.3f} m  roof={h.head:.3f} m  "
          f"spread={h.spread_gap:.3f} m  逾轮={h.test_hit[0]:.3f} m  病马={m.actual['病马'][0]:.3f} m")
    print(f"PASS POST  sep={m.relay.sep:.3f} m  raisedGate={m.relay.gate_clear:.3f} m  "
          f"I37={s.cross['I37']:.3f} m  POST_BR={s.cross['POST_BR']:.3f} m  culvert={s.cul_edge:.3f} m")
    print(f"PASS GALLERY  W2={s.cross['GAL_IN']:.3f} m  POST={s.cross['GAL_R']:.3f} m  "
          f"footToW2={s.minbank:.3f} m  footToRoad={s.minroad:.3f} m  stairs=0")
    print(f"PASS W4  air={w.air:.3f} m  freeboard={w.free:.3f} m  "
          f"DRINK={w.ponds['DRINK']:.6f} m  W3={w.banks['W3'][0]:.3f} m  "
          f"W5={w.banks['W5'][0]:.3f} m  W6={w.banks['W6'][0]:.3f} m")
    print(f"PASS negatives  rejected={len(m.negative)}/{len(m.negative)}", flush=True)


def main(argv=None):
    # Windows 下重定向输出时默认可能是 GBK。仅设置本进程命令行流，不改控制台代码页或用户环境。
    if sys.platform == "win32":
        for stream in (sys.stdout, sys.stderr):
            if hasattr(stream, "reconfigure"):
                stream.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description="TG-D 图册和清册。默认重建，--check 只读，--edge 强制原幅验收。")
    ap.add_argument("--check", action="store_true", help="只读复算并逐字核对六个生成文件")
    ap.add_argument("--edge", action="store_true", help="本机 Edge 截整幅，逐笔验 SVG 并加载 Markdown 中的四幅图")
    args = ap.parse_args(argv)
    m = build()
    report_model(m)
    inv = serialized(m)
    pages = render_pages(m)
    assets = {SHEETS/(name+".svg"): raw for name, raw in pages.items()}
    assets[INVENTORY] = inv
    if args.check:
        for path, expected in assets.items():
            need(path.is_file() and path.read_text("utf-8-sig") == expected, "DIFF", path)
    old = old_measurement(pages)
    now = None
    if args.edge or (old is None and not args.check and sys.platform == "win32"):
        now = edge_stats(pages)
    if old and now:
        for a, b in zip(old, now):
            need(a[:6] == list(b[:6]) and a[7:] == list(b[7:]), "EDGE_CHANGED", (a, b))
    record = (old or now) if args.check else (now or old)
    book = manual(m, pages, inv, record)
    links = check_manual(book, m, pages)
    assets[MANUAL] = book
    # 最后复查单源未在出图期间变化，所有落盘均白名单化。
    need(digest(SOURCE.read_text("utf-8-sig")) == m.c.digest, "SOURCE_CHANGED")
    need(set(assets) == {INVENTORY, MANUAL, *(SHEETS/f"TG-D-{k:03}.svg" for k in range(1, 5))},
         "TARGET")
    if not args.check:
        SHEETS.mkdir(exist_ok=True)
        for dest, raw in assets.items():
            need(dest.parent.resolve() == dest.parent and not dest.is_symlink(), "DEST", dest)
            data = raw.encode("utf-8")
            if not dest.exists() or dest.read_bytes() != data:
                dest.write_bytes(data)
    for dest, raw in assets.items():
        need(dest.is_file() and dest.read_text("utf-8-sig") == raw, "DIFF", dest)
    for _, _, target in LINK.findall(book):
        need((MANUAL.parent/target).is_file(), "BROKEN_LINK", target)
    verify_rows(m.c, decode(INVENTORY.read_text("utf-8-sig")))
    print(f"PASS {'CHECK' if args.check else 'BUILD'}  svg=4  data-object={len(m.rows)}  "
          f"links={links}  broken=0  files={len(assets)}", flush=True)
    if now:
        edge_book(book, m, pages, links)
    elif old:
        print("Edge 记录与四幅 SVG 逐字摘要匹配。加 --edge 可重新实测。")
    else:
        print("本机未执行 Edge。请在装有 Edge 的机器以 --edge 验收。")


if __name__ == "__main__":
    main()
