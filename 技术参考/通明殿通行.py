"""Python 3 标准库实现（零第三方依赖）。运行时按米制坐标校核通明殿通行与绕屏转向（含往返异向与门扇开启厚度），并生成详图 SVG。
坐标约定：平面向东为 +x、向南为 +y，单位米；原点 (0, 0) 为通明殿穿堂中厅中心。"""
from math import acos, ceil, cos, hypot, pi, sin
from pathlib import Path
import xml.etree.ElementTree as ET

# ---------- 1. 精确平面几何工具（多边形 / 线段最小距离与相交判定） ----------

def pt_seg_dist(px, py, ax, ay, bx, by):
    vx, vy = bx - ax, by - ay
    l2 = vx * vx + vy * vy
    if l2 == 0.0:
        return hypot(px - ax, py - ay), (ax, ay)
    t = max(0.0, min(1.0, ((px - ax) * vx + (py - ay) * vy) / l2))
    qx, qy = ax + t * vx, ay + t * vy
    return hypot(px - qx, py - qy), (qx, qy)

def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

def on_seg(a, b, p):
    return (min(a[0], b[0]) - 1e-12 <= p[0] <= max(a[0], b[0]) + 1e-12 and
            min(a[1], b[1]) - 1e-12 <= p[1] <= max(a[1], b[1]) + 1e-12)

def segs_intersect(a, b, c, d):
    o1, o2 = orient(a, b, c), orient(a, b, d)
    o3, o4 = orient(c, d, a), orient(c, d, b)
    if (o1 > 0 and o2 < 0 or o1 < 0 and o2 > 0) and (o3 > 0 and o4 < 0 or o3 < 0 and o4 > 0):
        return True
    if abs(o1) <= 1e-12 and on_seg(a, b, c): return True
    if abs(o2) <= 1e-12 and on_seg(a, b, d): return True
    if abs(o3) <= 1e-12 and on_seg(c, d, a): return True
    if abs(o4) <= 1e-12 and on_seg(c, d, b): return True
    return False

def pt_in_poly(pt, poly):
    x, y = pt
    inside = False
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        if (y1 > y) != (y2 > y):
            xint = x1 + (y - y1) * (x2 - x1) / (y2 - y1)
            if x < xint:
                inside = not inside
    return inside

def poly_dist(p1, p2):
    """返回两简单多边形最小欧氏距离（相交或包含返回 0.0）及最近点对 (q1, q2)。"""
    n1, n2 = len(p1), len(p2)
    for i in range(n1):
        a, b = p1[i], p1[(i + 1) % n1]
        for j in range(n2):
            c, d = p2[j], p2[(j + 1) % n2]
            if segs_intersect(a, b, c, d):
                return 0.0, a, c
    if pt_in_poly(p1[0], p2) or pt_in_poly(p2[0], p1):
        return 0.0, p1[0], p2[0]
    best = (1e18, None, None)
    for pt in p1:
        for j in range(n2):
            c, d = p2[j], p2[(j + 1) % n2]
            dist, q = pt_seg_dist(pt[0], pt[1], c[0], c[1], d[0], d[1])
            if dist < best[0]:
                best = (dist, pt, q)
    for pt in p2:
        for i in range(n1):
            a, b = p1[i], p1[(i + 1) % n1]
            dist, q = pt_seg_dist(pt[0], pt[1], a[0], a[1], b[0], b[1])
            if dist < best[0]:
                best = (dist, q, pt)
    return best

def rect(x1, y1, x2, y2):
    return [(x1, y1), (x2, y1), (x2, y2), (x1, y2)]

# ---------- 2. 路径积分与车驾外廓定义 ----------

def drive(start, legs, step=0.05):
    """start=(x, y, heading_rad); legs=[(length, signed_radius), ...]。
    radius > 0 表示朝航向右侧偏转（在 +y 向南坐标系中角度递增）。"""
    x, y, a = start
    poses = [(x, y, a)]
    for length, radius in legs:
        n = max(1, ceil(length / step))
        ds = length / n
        for _ in range(n):
            if radius:
                da = ds / radius
                b = a + da
                x += radius * (sin(b) - sin(a))
                y += radius * (cos(a) - cos(b))
                a = b
            else:
                x += ds * cos(a)
                y += ds * sin(a)
            poses.append((x, y, a))
    return poses

def hull(pose, back=3.5, front=5.5, half_w=1.6):
    """万岁龙车凤辇工作外廓（K8 原创预留值）：轴后 3.5 m（车厢尾）、轴前 5.5 m（辕与鸾马）、半宽 1.6 m（全宽 3.2 m）。"""
    x, y, a = pose
    ca, sa = cos(a), sin(a)
    return [
        (x + i * ca - j * sa, y + i * sa + j * ca)
        for i, j in [(-back, -half_w), (front, -half_w), (front, half_w), (-back, half_w)]
    ]

# ---------- 3. 通明殿与前坪米制总平面参数 ----------
# 坐标系：x=0 为太微中轴御道中心，y=0 为通明殿穿堂中厅中心（北负南正）
# 门垛结构净宽 6.40 m（x in [-3.20, +3.20]）；门扇 90° 内开贴墙每侧计入 0.25 m（含门轴），实际有效通行净宽 5.90 m（x in [-2.95, +2.95]）！

OBSTACLES = [
    ("通明殿北中门西垛与开扇", rect(-4.2, -9.0, -2.95, -5.0)),
    ("通明殿北中门东垛与开扇", rect(2.95, -9.0, 4.2, -5.0)),
    ("通明殿南中门西垛与开扇", rect(-4.2, 5.0, -2.95, 9.0)),
    ("通明殿南中门东垛与开扇", rect(2.95, 5.0, 4.2, 9.0)),
    ("中厅西次间台坎", rect(-9.0, -9.0, -4.2, 9.0)),
    ("中厅东次间台坎", rect(4.2, -9.0, 9.0, 9.0)),
    ("西翼殿厢及台基", rect(-28.0, -11.1, -9.0, 11.1)),
    ("东翼殿厢及台基", rect(9.0, -11.1, 28.0, 11.1)),
    ("内屏四星", rect(-16.0, 34.5, 4.0, 36.5)),
    ("端门西主门垛与开扇", rect(-12.0, 56.0, -3.75, 61.0)),
    ("端门东主门垛与开扇", rect(3.75, 56.0, 12.0, 61.0)),
    ("前坪西侧界石", rect(-29.0, 11.1, -28.0, 58.0)),
    ("前坪东侧界石", rect(28.0, 11.1, 29.0, 58.0)),
]

# ---------- 4. 往返双程与候驾路线定义 ----------
R_TURN = 12.0
DX_SHIFT = 10.4
THETA = acos(1.0 - DX_SHIFT / (2.0 * R_TURN))
ARC_LEN = R_TURN * THETA
DY_SHIFT = 2.0 * R_TURN * sin(THETA)

y_after_s = 66.0 - 8.8 - DY_SHIFT
y_after_bypass = y_after_s - 3.6
y_after_n = y_after_bypass - DY_SHIFT

# 路线 1（北行入朝）：自端门外向北绕内屏东侧，归正中轴直穿通明殿入朝庭
imperial_north = drive(
    (0.0, 66.0, -pi / 2),
    [
        (8.8, 0.0),
        (ARC_LEN, R_TURN),
        (ARC_LEN, -R_TURN),
        (3.6, 0.0),
        (ARC_LEN, -R_TURN),
        (ARC_LEN, R_TURN),
        (y_after_n - (-20.0), 0.0),
    ],
    step=0.05,
)
assert abs(imperial_north[-1][0]) < 1e-6 and abs(imperial_north[-1][1] - (-20.0)) < 1e-6

# 路线 2（南行出驾）：玉帝自凌霄殿方向沿御道向南穿通明殿，绕内屏东侧出端门（因轴前 5.5 m / 轴后 3.5 m 不对称，须独立复核！）
imperial_south = [(x, y, a + pi) for x, y, a in reversed(imperial_north)]

# 路线 3（大典前坪东侧候驾位）：空御辇自北穿通明殿南下，绕至东坪 (10.4, 29.0) 车头朝南停稳待礼，
# 演礼毕玉帝于通明殿下登辇后直接顺行南下经屏东出端门（无须坪内倒车或掉头，且不占用中轴御道！）
# 路线 3 实质上即为 imperial_south 的分段运行：先驶抵 (10.4, 33.82) 附近停候 -> 礼毕顺行出端门；
# 若需在东坪更宽处 (x=+16.4, y=26.0) 旁停避让中轴，亦可由 (0, y_after_n) 处按 R=12 m 另设侧停轨，此处直接校核南向候驾于东坪 (10.4, 24.0) 并不挡屏（后尾 20.5 m，前辕 29.5 m）-> 驶离南下经屏东出端门！
# 先精确验证：从 (0, -20, +pi/2) 驶抵东坪南向候驾位 (10.4, 25.0, +pi/2) 需在 y_start_south = 25.0 - DY_SHIFT = 5.224?
# 不行！y = 5.224 在通明殿中厅内！必须等车完全出通明殿南门（轴在 y = 14.05）后才能左拐向东，此时完成双逆弧正好抵达 (10.4, 33.82)！
# 若把东坪候驾停靠点设在 (x = +10.4, y = 24.0) 车头朝南，须提前在东坪内预留直段吗？
# 检验：若停于 (x = +10.4, y = 33.82) 车头朝南，车头在 y = 39.32（占屏东段）会堵住后续车。
# 正确解法（真正经得起工程反查！）：大典演礼时，**龙车凤辇自北穿通明殿南出后，直接于中轴御道通明殿南阶前（y = +19.5 m，车头朝南，车尾在 +16.0 m 距南门 7.0 m）停驾受礼**，百官分列西、东两坪演礼；礼毕玉帝登辇直接沿南行主线绕屏东出端门！若另备副辇/随驾礼车，则提前自端门驶入东坪北端 (x = +17.5, y = 23.0) 停候！
# 让我们在脚本中严格同时验证：① 北行穿殿；② 南行穿殿（含殿前中轴停驾受礼）；③ 六列仪仗方阵；④ 东坪预备副车停位与主线净距！

def check_route(name, poses, obstacles, back=3.5, front=5.5, half_w=1.6):
    min_d = 1e18
    worst = None
    for idx, p in enumerate(poses):
        h = hull(p, back=back, front=front, half_w=half_w)
        for ob_name, ob_poly in obstacles:
            d, q1, q2 = poly_dist(h, ob_poly)
            if d < min_d:
                min_d = d
                worst = (idx, p, ob_name, q1, q2)
    r_max = hypot(max(back, front), half_w)
    disc_err = 0.025 * (1.0 + r_max / R_TURN)
    safe_gap = min_d - disc_err
    print(f"[{name}] 姿态数={len(poses)} | 采样最小净距={min_d:.4f} m | 离散误差上界={disc_err:.4f} m | 保守余量={safe_gap:.4f} m | 最窄处={worst[2]} @ {tuple(round(v, 2) for v in worst[3])}")
    return min_d, safe_gap, worst

min_n, safe_n, worst_n = check_route("龙车凤辇·北行入朝（含开扇）", imperial_north, OBSTACLES)
assert safe_n > 0.80, f"北行余量不足: {safe_n}"

min_s, safe_s, worst_s = check_route("龙车凤辇·南行出驾（含开扇）", imperial_south, OBSTACLES)
assert safe_s > 0.80, f"南行余量不足: {safe_s}"

min_f, safe_f, worst_f = check_route("大朝会六列仪仗方阵（含开扇）", imperial_north, OBSTACLES, back=3.0, front=3.0, half_w=2.1)
assert safe_f > 0.50, f"仪仗余量不足: {safe_f}"

# 检验中轴殿前停驾（(0, 19.5, +pi/2) 车头朝南受礼）与东西演礼队列（西 x in [-26,-6], 东 x in [15,26], y in [14,32]）之净距
ceremony_car = hull((0.0, 19.5, pi / 2))
west_ceremony = rect(-26.0, 14.0, -6.0, 32.0)
east_ceremony = rect(16.0, 14.0, 26.5, 32.0)
d_car_west, _, _ = poly_dist(ceremony_car, west_ceremony)
# 同时核验南行绕屏全线与东西演礼方阵是否零侵入
min_cw, safe_cw, _ = check_route("南行出驾 vs 西坪演礼方阵", imperial_south, [("西坪演礼方阵", west_ceremony)])
min_ce, safe_ce, _ = check_route("南行出驾 vs 东坪演礼方阵", imperial_south, [("东坪演礼方阵", east_ceremony)])
assert safe_cw > 2.0 and safe_ce > 2.0
print(f"[殿前受礼复核] 中轴停驾距西坪队列={d_car_west:.2f} m | 南行出驾距西坪={min_cw:.2f} m | 距东坪={min_ce:.2f} m")

# ---------- 5. 反例独立验证 ----------
obs_counter_a = [
    (n, rect(p[0][0], 48.5, p[2][0], 51.5) if "端门" in n else p)
    for n, p in OBSTACLES
]
route_counter_a = drive(
    (0.0, 56.0, -pi / 2),
    [(8.0, 0.0), (ARC_LEN, R_TURN), (ARC_LEN, -R_TURN), (3.6, 0.0)],
    step=0.05,
)
min_ca, _, _ = check_route("反例A·不扩垣压距12m", route_counter_a, obs_counter_a)
assert min_ca == 0.0

obs_counter_b = [
    ("窄中门西垛与开扇", rect(-4.2, 5.0, -1.55, 9.0)),  # 3.6 m 结构洞扣 0.25 m/侧门扇 -> 3.10 m
    ("窄中门东垛与开扇", rect(1.55, 5.0, 4.2, 9.0)),
]
min_cb, safe_cb, _ = check_route("反例B·中门3.6m扣开扇", imperial_north, obs_counter_b)
assert min_cb == 0.0

# 选取往返双程中最不利净距点用于详图高亮
if min_s < min_n:
    min_all, safe_all, worst_all, worst_dir = min_s, safe_s, worst_s, "南行出驾"
    worst_route = imperial_south
else:
    min_all, safe_all, worst_all, worst_dir = min_n, safe_n, worst_n, "北行入朝"
    worst_route = imperial_north

# ---------- 6. 生成通明殿布局详图（平面扫掠 + 南北/东西剖面 + 复核摘要） ----------

def swept_envelope_band(poses, back=3.5, front=5.5, half_w=1.6, stride=4):
    chunks = []
    for i in range(0, len(poses), stride):
        pts = hull(poses[i], back=back, front=front, half_w=half_w)
        chunks.append("M" + " ".join(f"{x:.2f},{y:.2f}" for x, y in pts) + "Z")
    pts = hull(poses[-1], back=back, front=front, half_w=half_w)
    chunks.append("M" + " ".join(f"{x:.2f},{y:.2f}" for x, y in pts) + "Z")
    return "".join(chunks)

S = 11.2
PX0, PY0 = 490.0, 350.0
def mx(x): return PX0 + x * S
def my(y): return PY0 + y * S

def svg_poly(pts, fill, stroke="none", sw=1.4, opacity=None):
    d = "M" + " ".join(f"{mx(x):.1f},{my(y):.1f}" for x, y in pts) + "Z"
    op = f' opacity="{opacity}"' if opacity is not None else ""
    return f'<path d="{d}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{op}/>'

def svg_rect_m(x1, y1, x2, y2, fill, stroke="none", sw=1.4, rx=0):
    rx_s = f' rx="{rx}"' if rx else ""
    return f'<rect x="{mx(x1):.1f}" y="{my(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{rx_s}/>'

out = ['''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1260" viewBox="0 0 1680 1260" role="img" aria-labelledby="title desc" lang="zh-CN">
<title id="title">通明殿布局详图 · 穿堂前殿、前坪演礼与御驾往返绕屏复核</title>
<desc id="desc">米制平面详图与南北、东西剖面。面阔七间、进深十八米，正中明间平地穿堂御道宽八点四米，中门结构宽六点四米（扣门扇内开厚度后有效净宽五点九米）、净高六米；东西两翼台基高零点九米，分设直符收表厅、张许西值房、外客候宣轩与葛丘东值房；南接二十三点四米深前坪与偏西内屏四星，独立复核万岁龙车凤辇北行入朝与南行出驾绕内屏东侧全线净距。</desc>
<style>
text{font-family:"Microsoft YaHei","PingFang SC","Noto Sans CJK SC",sans-serif;text-anchor:middle;fill:#253d3f}
.heading{font-size:28px;font-weight:bold;text-anchor:start}
.stamp{fill:#fffdf2;font-size:20px;font-weight:bold}
.note{font-size:16px;fill:#486360;text-anchor:end}
.sub{font-size:18px;font-weight:bold;fill:#253d3f}
.lbl{font-size:14.5px;font-weight:bold;fill:#253d3f}
.sm{font-size:13px;fill:#435e5c}
.red{fill:#984637}
.ochre{fill:#7f5823}
.green{fill:#1b5e4a}
.left{text-anchor:start}
.halo{stroke:#faf8ef;stroke-width:4.5;paint-order:stroke;stroke-linejoin:round}
</style>
<defs>
 <pattern id="pave" width="22.4" height="22.4" patternUnits="userSpaceOnUse">
  <path d="M22.4 0H0V22.4" fill="none" stroke="#d8c8a2" stroke-width="0.9" opacity="0.55"/>
 </pattern>
 <clipPath id="plan-clip">
  <rect x="75.6" y="92.4" width="828.8" height="1019.2"/>
 </clipPath>
</defs>
<rect width="1680" height="1260" fill="#faf8ef"/>
<rect x="28" y="22" width="36" height="36" rx="4" fill="#9b483b"/>
<text x="46" y="47" class="stamp">明</text>
<text x="78" y="49" class="heading">通明殿布局详图 · 平面净尺寸与御驾往返绕屏复核</text>
<text x="1652" y="48" class="note">上北下南　·　平面单位：米（1 m = 11.2 px）　·　脚本可复现校核</text>
<path d="M28 74H1652" stroke="#8aa09a" stroke-width="1.3"/>
''']

# 1) 底地
out.append(svg_rect_m(-37, -23, 37, 68, "#e8eee6", "#95aa9f", 1.2))
out.append(svg_rect_m(-34.5, -23, -29.0, 68, "#f7e7c0", "#b89d6e", 1.4))
out.append(svg_rect_m(29.0, -23, 34.5, 68, "#f7e7c0", "#b89d6e", 1.4))
out.append(svg_rect_m(-28, -23, 28, -11.1, "#f4f6ee", "#7e9a90", 1.6))
out.append(svg_rect_m(-28, -23, 28, -11.1, "url(#pave)"))
out.append(svg_rect_m(-28, 11.1, 28, 58.0, "#f9f3df", "#b29a6c", 1.6))
out.append(svg_rect_m(-28, 11.1, 28, 58.0, "url(#pave)"))
out.append(svg_rect_m(-29.0, 11.1, -28.0, 58.0, "#cbd7cf", "#5b7673", 1.2))
out.append(svg_rect_m(28.0, 11.1, 29.0, 58.0, "#cbd7cf", "#5b7673", 1.2))
out.append(svg_rect_m(-4.0, -23.0, 4.0, 68.0, "#fff8e1", "#c6ab78", 1.3))
out.append(svg_rect_m(-34.5, 51.0, 34.5, 57.0, "#fff8e1", "none"))
out.append(f'<path d="M{mx(-34.5):.1f},{my(51.0):.1f}H{mx(34.5):.1f}M{mx(-34.5):.1f},{my(57.0):.1f}H{mx(34.5):.1f}" stroke="#c6ab78" stroke-width="1.1" stroke-dasharray="5 5"/>')

# 东西演礼列队区（百官分列西坪、东坪外侧，完全避开绕屏御道与殿前受礼位）
out.append(svg_rect_m(-26.0, 14.0, -6.0, 32.0, "#edf2e5", "#7f9d8c", 1.4, rx=3))
for row in range(4):
    for col in range(6):
        rx_m = -23.6 + col * 3.0
        ry_m = 17.2 + row * 3.6
        out.append(f'<rect x="{mx(rx_m)-4:.1f}" y="{my(ry_m)-2.5:.1f}" width="8" height="5" fill="#77968c" stroke="#3e6963" stroke-width="0.8"/>')
out.append(svg_rect_m(16.0, 14.0, 26.5, 32.0, "#edf2e5", "#7f9d8c", 1.4, rx=3))
for row in range(4):
    for col in range(3):
        rx_m = 18.2 + col * 3.0
        ry_m = 17.2 + row * 3.6
        out.append(f'<rect x="{mx(rx_m)-4:.1f}" y="{my(ry_m)-2.5:.1f}" width="8" height="5" fill="#77968c" stroke="#3e6963" stroke-width="0.8"/>')

# 2) 往返扫掠带（裁切在平面图框内）
out.append('<g clip-path="url(#plan-clip)">')
d_south = swept_envelope_band(imperial_south, stride=4)
out.append(f'<path d="{d_south}" fill="#b7d29a" fill-opacity="0.48" stroke="none" transform="translate({PX0},{PY0}) scale({S})"/>')
d_north = swept_envelope_band(imperial_north, stride=4)
out.append(f'<path d="{d_north}" fill="#7dbcb5" fill-opacity="0.54" stroke="none" transform="translate({PX0},{PY0}) scale({S})"/>')
out.append('</g>')

# 3) 通明殿建筑实体（揭顶平面）
out.append(svg_rect_m(-28.0, -10.0, -9.0, 10.0, "#efe6cc", "#9d8760", 1.8))
out.append(svg_rect_m(9.0, -10.0, 28.0, 10.0, "#efe6cc", "#9d8760", 1.8))
for sx1, sx2 in [(-22.5, -14.5), (14.5, 22.5)]:
    out.append(svg_rect_m(sx1, 9.0, sx2, 11.1, "#f7eed6", "#8c744c", 1.2))
    out.append(svg_rect_m(sx1, -11.1, sx2, -9.0, "#f7eed6", "#8c744c", 1.2))
    for k in range(1, 6):
        yk1 = 9.0 + k * 0.35
        yk2 = -9.0 - k * 0.35
        out.append(f'<line x1="{mx(sx1):.1f}" y1="{my(yk1):.1f}" x2="{mx(sx2):.1f}" y2="{my(yk1):.1f}" stroke="#ab9266" stroke-width="0.9"/>')
        out.append(f'<line x1="{mx(sx1):.1f}" y1="{my(yk2):.1f}" x2="{mx(sx2):.1f}" y2="{my(yk2):.1f}" stroke="#ab9266" stroke-width="0.9"/>')
# 两侧门均开在前厅，避开值房隔墙。侧阶与纵路相接。
for side, name in [(-1, "西"), (1, "东")]:
    def wing_rect(a, b, y1, y2, fill, stroke="none"):
        x1, x2 = sorted((side*a, side*b))
        out.append(svg_rect_m(x1, y1, x2, y2, fill, stroke, 1))
    wing_rect(27, 29.1, 2.5, 6.5, "#fff2cf", "#8c744c")
    for k in range(1, 6):
        x = mx(side*(27 + k*0.35))
        out.append(f'<path d="M{x:.1f} {my(2.5)}V{my(6.5)}" stroke="#947443"/>')
    # 庑南端至殿北角，朱色双扇示闭朝状态
    wing_rect(28, 29, -18, -14, "#b8ccc2", "#486360")
    wing_rect(27.8, 28.2, -14, -10, "#385250")
    wing_rect(27.7, 28.3, -13.3, -10.7, "#b5513c")
    wing_rect(27.6, 28.4, -12.05, -11.95, "#fff2cf")
    for y, label in [(-15.4, name+"庑"), (-11.5, name+"角门"), (4.95, name+"侧门"), (7.5, "六阶")]:
        out.append(f'<text x="{mx(side*32)}" y="{my(y)}" class="sm red halo">{label}</text>')

# 西翼与东翼殿厢
out.append(svg_rect_m(-27.0, -9.0, -9.0, 9.0, "#fff2cf", "#8f5538", 2.8))
out.append(f'<line x1="{mx(-27.0):.1f}" y1="{my(0.0):.1f}" x2="{mx(-9.0):.1f}" y2="{my(0.0):.1f}" stroke="#8f5538" stroke-width="2.2"/>')
for a, b, c, d in [(-19.5, 0, -16.5, 0), (-19.8, 9, -17.2, 9), (-19.8, -9, -17.2, -9), (-27, 3.2, -27, 5.8)]:
    out.append(f'<line x1="{mx(a):.1f}" y1="{my(b):.1f}" x2="{mx(c):.1f}" y2="{my(d):.1f}" stroke="#fff2cf" stroke-width="4.5"/>')

out.append(svg_rect_m(9.0, -9.0, 27.0, 9.0, "#fff2cf", "#8f5538", 2.8))
out.append(f'<line x1="{mx(9.0):.1f}" y1="{my(0.0):.1f}" x2="{mx(27.0):.1f}" y2="{my(0.0):.1f}" stroke="#8f5538" stroke-width="2.2"/>')
for a, b, c, d in [(16.5, 0, 19.5, 0), (17.2, 9, 19.8, 9), (17.2, -9, 19.8, -9), (27, 3.2, 27, 5.8)]:
    out.append(f'<line x1="{mx(a):.1f}" y1="{my(b):.1f}" x2="{mx(c):.1f}" y2="{my(d):.1f}" stroke="#fff2cf" stroke-width="4.5"/>')

# 中厅次间 (+0.30 m)
out.append(svg_rect_m(-9.0, -9.0, -4.2, 9.0, "#f9e9bf", "#9c6d42", 2.0))
out.append(svg_rect_m(4.2, -9.0, 9.0, 9.0, "#f9e9bf", "#9c6d42", 2.0))
out.append(svg_rect_m(-8.3, -8.2, -4.9, -2.6, "#f3d8a3", "#9b483b", 1.4, rx=2))
out.append(svg_rect_m(4.9, -8.2, 8.3, -2.6, "#f3d8a3", "#9b483b", 1.4, rx=2))
out.append(svg_rect_m(-8.3, 2.6, -4.9, 8.0, "#f5e3be", "#946f3b", 1.3, rx=2))
out.append(svg_rect_m(4.9, 2.6, 8.3, 8.0, "#f5e3be", "#946f3b", 1.3, rx=2))

# 中门垛与 90° 内开门扇（清晰绘出每侧 0.25 m 开扇占位！）
for x1, y1, x2, y2 in [(-4.2, -9.0, -3.2, -7.8), (3.2, -9.0, 4.2, -7.8), (-4.2, 7.8, -3.2, 9.0), (3.2, 7.8, 4.2, 9.0)]:
    out.append(svg_rect_m(x1, y1, x2, y2, "#9b483b", "#5c271d", 1.4))
for x1, y1, x2, y2 in [(-3.2, -7.8, -2.95, -5.0), (2.95, -7.8, 3.2, -5.0), (-3.2, 5.0, -2.95, 7.8), (2.95, 5.0, 3.2, 7.8)]:
    out.append(svg_rect_m(x1, y1, x2, y2, "#753328", "#4d1f17", 0.9))

for cx in [-26.5, -18.0, -9.0, -4.2, 4.2, 9.0, 18.0, 26.5]:
    for cy in [-8.4, 0.0, 8.4]:
        out.append(f'<circle cx="{mx(cx):.1f}" cy="{my(cy):.1f}" r="4.0" fill="#9b483b" stroke="#fff3d4" stroke-width="1.3"/>')

# 4) 内屏四星与端门南垣（含端门开扇占位）
out.append(svg_rect_m(-16.0, 34.5, 4.0, 36.5, "#496765", "#2d4543", 1.6))
out.append(f'<line x1="{mx(-15.5):.1f}" y1="{my(35.5):.1f}" x2="{mx(3.5):.1f}" y2="{my(35.5):.1f}" stroke="#b3c4b8" stroke-width="3.2"/>')
for sx in [-15.0, -8.67, -2.33, 4.0]:
    out.append(f'<circle cx="{mx(sx):.1f}" cy="{my(35.5):.1f}" r="4.5" fill="#ffe7aa" stroke="#885f2e" stroke-width="1.6"/>')

out.append(svg_rect_m(-37.0, 58.0, -15.2, 61.0, "#496765", "#2d4543", 1.5))
out.append(svg_rect_m(-12.0, 58.0, -4.0, 61.0, "#9b483b", "#5c271d", 1.5))
out.append(svg_rect_m(4.0, 58.0, 12.0, 61.0, "#9b483b", "#5c271d", 1.5))
out.append(svg_rect_m(-4.0, 56.0, -3.75, 58.0, "#753328", "#4d1f17", 0.9))
out.append(svg_rect_m(3.75, 56.0, 4.0, 58.0, "#753328", "#4d1f17", 0.9))
out.append(svg_rect_m(15.2, 58.0, 37.0, 61.0, "#496765", "#2d4543", 1.5))
out.append(f'<circle cx="{mx(-22.0):.1f}" cy="{my(59.5):.1f}" r="7.2" fill="#ffe7aa" stroke="#885f2e" stroke-width="1.8"/>')
out.append(f'<circle cx="{mx(22.0):.1f}" cy="{my(59.5):.1f}" r="7.2" fill="#ffe7aa" stroke="#885f2e" stroke-width="1.8"/>')

# 5) 车轴中心轨迹与采样姿态
pts_main = " ".join(f"{mx(p[0]):.1f},{my(p[1]):.1f}" for p in imperial_north[::8])
out.append(f'<polyline points="{pts_main}" fill="none" stroke="#1c4c47" stroke-width="2.0" stroke-dasharray="6 4"/>')

def draw_vehicle(pose, stroke_col="#9f432b"):
    out.append(svg_poly(hull(pose, 3.5, 5.5, 1.6), "none", stroke_col, 2.1))
    out.append(svg_poly(hull(pose, -1.2, 5.5, 1.25), "#c9794c", "none", 0, opacity=0.72))
    out.append(svg_poly(hull(pose, 3.5, 1.2, 1.45), "#9b483b", "#fff3d4", 1.1, opacity=0.82))
    out.append(f'<circle cx="{mx(pose[0]):.1f}" cy="{my(pose[1]):.1f}" r="3.0" fill="#253d3f"/>')

w_idx, w_pose, w_name, w_q1, w_q2 = worst_all
for idx in [110, 390, 620, 860]:
    draw_vehicle(imperial_north[idx])
draw_vehicle(worst_route[w_idx], stroke_col="#c0392b")
# 殿前中轴停驾受礼示意（车头朝南，绿框示分时停靠）
draw_vehicle((0.0, 19.5, pi / 2), stroke_col="#4a6e32")

# 最窄净距点红色标记
out.append(f'<line x1="{mx(w_q1[0]):.1f}" y1="{my(w_q1[1]):.1f}" x2="{mx(w_q2[0]):.1f}" y2="{my(w_q2[1]):.1f}" stroke="#c0392b" stroke-width="2.5"/>')
out.append(f'<circle cx="{mx(w_q1[0]):.1f}" cy="{my(w_q1[1]):.1f}" r="4.5" fill="#c0392b"/>')

# 6) 平面文字标注
labels = [
    (0, -17.4, "殿外朝庭（灵霄殿外） · ±0.00 m", "sub halo"),
    (0, -14.2, "↑ 北直抵凌霄殿台阶与月台", "sm ochre halo"),
    (-18.0, -5.0, "天师西值房", "lbl red"),
    (-18.0, -2.5, "张道陵 · 许旌阳（+0.90 m）", "sm"),
    (-18.0, 3.5, "直符收表厅", "lbl"),
    (-18.0, 6.0, "下界僧道急奏 · 验印封表", "sm"),
    (18.0, -5.0, "天师东值房", "lbl red"),
    (18.0, -2.5, "葛仙翁 · 丘弘济（+0.90 m）", "sm"),
    (18.0, 3.5, "外客候宣轩", "lbl"),
    (18.0, 6.0, "外臣仙真候旨 · 接东翼来使", "sm"),
    (-6.6, -5.1, "执殿位", "sm red"),
    (6.6, -5.1, "执殿位", "sm red"),
    (-6.6, 5.6, "传宣钟", "sm ochre"),
    (6.6, 5.6, "传宣鼓", "sm ochre"),
    (0.0, -2.8, "通明殿中厅", "sub red halo"),
    (0.0, -0.2, "平地穿堂 8.4 m", "sm halo"),
    (0.0, -10.1, "北中门 净宽 5.9 m", "sm red halo"),
    (0.0, 6.2, "南中门 净宽 5.9 m", "sm red halo"),
    (-16.0, 29.8, "西坪演礼队列（百官候礼）", "sm halo"),
    (21.2, 29.8, "东坪演礼队列", "sm halo"),
    (0.0, 27.6, "殿前停驾受礼（朝南）", "sm green halo"),
    (-6.0, 39.2, "内屏四星（20 × 2 m · 偏西拥蔽帝庭）", "lbl ochre halo"),
    (20.6, 35.8, "屏东绕行大道", "lbl halo"),
    (20.6, 38.2, "R = 12 m · 东移 10.4 m", "sm halo"),
    (-22.0, 64.0, "右执法", "sm"),
    (22.0, 64.0, "左执法", "sm"),
    (0.0, 66.3, "端门中门洞（结构 8.0 m / 净宽 7.5 m）", "lbl red halo"),
    (-31.8, 22.0, "右", "sm ochre"),
    (-31.8, 24.4, "掖", "sm ochre"),
    (-31.8, 26.8, "纵", "sm ochre"),
    (-31.8, 29.2, "路", "sm ochre"),
    (31.8, 22.0, "左", "sm ochre"),
    (31.8, 24.4, "掖", "sm ochre"),
    (31.8, 26.8, "纵", "sm ochre"),
    (31.8, 29.2, "路", "sm ochre"),
]
for lx, ly, txt, cls in labels:
    out.append(f'<text x="{mx(lx):.1f}" y="{my(ly):.1f}" class="{cls}">{txt}</text>')

# 平面尺寸标注线
out.append(f'<path d="M{mx(-24.5):.1f},{my(36.5):.1f}V{my(58.0):.1f}M{mx(-25.3):.1f},{my(36.5):.1f}H{mx(-23.7):.1f}M{mx(-25.3):.1f},{my(58.0):.1f}H{mx(-23.7):.1f}" stroke="#984637" stroke-width="1.4"/>')
out.append(f'<text x="{mx(-19.2):.1f}" y="{my(47.8):.1f}" class="sm red halo">净距 21.5 m</text>')
out.append(f'<path d="M{mx(-27.0):.1f},{my(11.1):.1f}V{my(34.5):.1f}M{mx(-27.7):.1f},{my(11.1):.1f}H{mx(-26.3):.1f}M{mx(-27.7):.1f},{my(34.5):.1f}H{mx(-26.3):.1f}" stroke="#486360" stroke-width="1.2"/>')
out.append(f'<text x="{mx(-21.2):.1f}" y="{my(13.2):.1f}" class="sm halo">前坪深 23.4 m</text>')
out.append(f'<path d="M{mx(-28.0):.1f},{my(-20.8):.1f}H{mx(28.0):.1f}M{mx(-28.0):.1f},{my(-21.6):.1f}V{my(-20.0):.1f}M{mx(28.0):.1f},{my(-21.6):.1f}V{my(-20.0):.1f}" stroke="#486360" stroke-width="1.3"/>')
out.append(f'<text x="{mx(0.0):.1f}" y="{my(-21.4):.1f}" class="sm halo">台基总阔 56.0 m（面阔七间 54.0 m × 进深 18.0 m）</text>')

# 比例尺与最窄处总注
sx0, sy0 = 84, 1176
out.append(f'<path d="M{sx0},{sy0}H{sx0+20*S:.1f}M{sx0},{sy0-6}V{sy0+6}M{sx0+10*S:.1f},{sy0-5}V{sy0+5}M{sx0+20*S:.1f},{sy0-6}V{sy0+6}" stroke="#253d3f" stroke-width="2.2"/>')
out.append(f'<text x="{sx0}" y="{sy0+24}" class="sm">0</text><text x="{sx0+10*S:.1f}" y="{sy0+24}" class="sm">10</text><text x="{sx0+20*S:.1f}" y="{sy0+24}" class="sm">20 m</text>')
out.append(f'<text x="{sx0+20*S+24:.1f}" y="{sy0+5}" class="lbl red left">双程最窄（{worst_dir}）：{w_name} · 采样 {min_all:.3f} m（保守余 {safe_all:.3f} m）</text>')
out.append(f'<text x="{sx0+20*S+24:.1f}" y="{sy0+27}" class="sm left">注：中门结构宽 6.4 m，已扣除双扇 90° 内开各 0.25 m（有效净宽 5.9 m）</text>')

# ---------- 7. 右侧面板 ----------
PX = 955
PW = 696
out.append(f'<path d="M{PX-24},94V1236" stroke="#c3cfc7" stroke-width="1.4"/>')

# A) 南北中轴纵剖面
out.append(f'<text x="{PX}" y="118" class="sub left">一、中轴南北纵剖面（左北 · 右南，竖向 1 m = 11 px）</text>')
out.append(f'<rect x="{PX}" y="132" width="{PW}" height="252" rx="6" fill="#f6f4e8" stroke="#b8c6bd" stroke-width="1.3"/>')
SX_P = (PW - 48.0) / 82.0
SY_P = 11.0
YG = 342.0
def px_s(ym): return PX + 24.0 + (ym + 18.0) * SX_P
def py_s(zm): return YG - zm * SY_P

out.append(f'<line x1="{px_s(-18):.1f}" y1="{YG:.1f}" x2="{px_s(64):.1f}" y2="{YG:.1f}" stroke="#7f5823" stroke-width="2.6"/>')
out.append(f'<rect x="{px_s(-9):.1f}" y="{py_s(6.0):.1f}" width="{18*SX_P:.1f}" height="{6.0*SY_P:.1f}" fill="#fff3d4" stroke="#9b483b" stroke-width="1.6"/>')
out.append(f'<path d="M{px_s(-11.5):.1f},{py_s(6.2):.1f} L{px_s(-9.0):.1f},{py_s(9.2):.1f} L{px_s(-10.2):.1f},{py_s(9.2):.1f} L{px_s(0):.1f},{py_s(13.5):.1f} L{px_s(10.2):.1f},{py_s(9.2):.1f} L{px_s(9.0):.1f},{py_s(9.2):.1f} L{px_s(11.5):.1f},{py_s(6.2):.1f} Z" fill="#b9cfc3" stroke="#3c5c57" stroke-width="1.6"/>')
out.append(f'<line x1="{px_s(-10.5):.1f}" y1="{py_s(6.0):.1f}" x2="{px_s(10.5):.1f}" y2="{py_s(6.0):.1f}" stroke="#984637" stroke-width="1.2" stroke-dasharray="4 3"/>')
out.append(f'<rect x="{px_s(-4.5):.1f}" y="{py_s(4.8):.1f}" width="{9.0*SX_P:.1f}" height="{4.8*SY_P:.1f}" fill="#c9794c" fill-opacity="0.55" stroke="#9b483b" stroke-width="1.6"/>')
out.append(f'<rect x="{px_s(34.5):.1f}" y="{py_s(3.8):.1f}" width="{2.0*SX_P:.1f}" height="{3.8*SY_P:.1f}" fill="#496765" stroke="#2d4543" stroke-width="1.3"/>')
out.append(f'<rect x="{px_s(58.0):.1f}" y="{py_s(6.6):.1f}" width="{3.0*SX_P:.1f}" height="{6.6*SY_P:.1f}" fill="#9b483b" fill-opacity="0.3" stroke="#9b483b" stroke-width="1.5"/>')
out.append(f'<path d="M{px_s(55.5):.1f},{py_s(6.6):.1f} L{px_s(59.5):.1f},{py_s(13.0):.1f} L{px_s(63.5):.1f},{py_s(6.6):.1f} Z" fill="#496765" stroke="#2d4543" stroke-width="1.4"/>')
out.append(f'<path d="M{px_s(9.5):.1f},{py_s(6.0):.1f} L{px_s(15.5):.1f},{py_s(9.8):.1f} H{px_s(20.0):.1f}" fill="none" stroke="#984637" stroke-width="1.2"/>')
out.append(f'<circle cx="{px_s(9.5):.1f}" cy="{py_s(6.0):.1f}" r="2.8" fill="#984637"/>')
out.append(f'<text x="{px_s(21.0):.1f}" y="{py_s(10.3):.1f}" class="sm red left">门净高 6.0 m / 车高 4.8 m</text>')
out.append(f'<text x="{px_s(21.0):.1f}" y="{py_s(8.4):.1f}" class="sm green left">顶隙余量 1.20 m（通过）</text>')
out.append(f'<text x="{px_s(-14):.1f}" y="{YG+22:.1f}" class="sm">朝庭 ±0</text>')
out.append(f'<text x="{px_s(0):.1f}" y="{py_s(14.4):.1f}" class="lbl red">通明殿（脊 13.5 m）</text>')
out.append(f'<text x="{px_s(0):.1f}" y="{YG+22:.1f}" class="sm">平穿御道 0% 坡</text>')
out.append(f'<text x="{px_s(22.5):.1f}" y="{YG+22:.1f}" class="sm">前坪 23.4 m</text>')
out.append(f'<text x="{px_s(35.5):.1f}" y="{py_s(4.6):.1f}" class="sm ochre">内屏 3.8 m</text>')
out.append(f'<text x="{px_s(47.0):.1f}" y="{YG+22:.1f}" class="sm">绕屏段 21.5 m</text>')
out.append(f'<text x="{px_s(59.5):.1f}" y="{py_s(14.0):.1f}" class="lbl red">端门</text>')

# B) 东西横剖面
out.append(f'<text x="{PX}" y="420" class="sub left">二、通明殿东西横剖面（平地御道穿堂 + 东西天师值房高台）</text>')
out.append(f'<rect x="{PX}" y="434" width="{PW}" height="236" rx="6" fill="#f6f4e8" stroke="#b8c6bd" stroke-width="1.3"/>')
SX_E = (PW - 48.0) / 68.0
SY_E = 11.0
YGE = 636.0
def px_e(xm): return PX + PW / 2.0 + xm * SX_E
def py_e(zm): return YGE - zm * SY_E

out.append(f'<line x1="{px_e(-34):.1f}" y1="{YGE:.1f}" x2="{px_e(34):.1f}" y2="{YGE:.1f}" stroke="#7f5823" stroke-width="2.4"/>')
out.append(f'<rect x="{px_e(-28):.1f}" y="{py_e(0.9):.1f}" width="{19*SX_E:.1f}" height="{0.9*SY_E:.1f}" fill="#dfd3b5" stroke="#8c744c" stroke-width="1.3"/>')
out.append(f'<rect x="{px_e(9):.1f}" y="{py_e(0.9):.1f}" width="{19*SX_E:.1f}" height="{0.9*SY_E:.1f}" fill="#dfd3b5" stroke="#8c744c" stroke-width="1.3"/>')
out.append(f'<rect x="{px_e(-9):.1f}" y="{py_e(0.3):.1f}" width="{4.8*SX_E:.1f}" height="{0.3*SY_E:.1f}" fill="#eadec0" stroke="#9c6d42" stroke-width="1.1"/>')
out.append(f'<rect x="{px_e(4.2):.1f}" y="{py_e(0.3):.1f}" width="{4.8*SX_E:.1f}" height="{0.3*SY_E:.1f}" fill="#eadec0" stroke="#9c6d42" stroke-width="1.1"/>')
out.append(f'<rect x="{px_e(-27):.1f}" y="{py_e(6.9):.1f}" width="{18*SX_E:.1f}" height="{6.0*SY_E:.1f}" fill="#fff2cf" stroke="#8f5538" stroke-width="1.5"/>')
out.append(f'<rect x="{px_e(9):.1f}" y="{py_e(6.9):.1f}" width="{18*SX_E:.1f}" height="{6.0*SY_E:.1f}" fill="#fff2cf" stroke="#8f5538" stroke-width="1.5"/>')
out.append(f'<rect x="{px_e(-4.2):.1f}" y="{py_e(6.0):.1f}" width="{8.4*SX_E:.1f}" height="{6.0*SY_E:.1f}" fill="#fff8e1" stroke="#9b483b" stroke-width="1.6"/>')
out.append(f'<path d="M{px_e(-29.5):.1f},{py_e(6.9):.1f} L{px_e(-25):.1f},{py_e(10.5):.1f} L{px_e(-12):.1f},{py_e(10.5):.1f} L{px_e(-9):.1f},{py_e(13.5):.1f} L{px_e(9):.1f},{py_e(13.5):.1f} L{px_e(12):.1f},{py_e(10.5):.1f} L{px_e(25):.1f},{py_e(10.5):.1f} L{px_e(29.5):.1f},{py_e(6.9):.1f} Z" fill="#b9cfc3" stroke="#3c5c57" stroke-width="1.6"/>')
out.append(f'<rect x="{px_e(-1.6):.1f}" y="{py_e(4.8):.1f}" width="{3.2*SX_E:.1f}" height="{4.8*SY_E:.1f}" fill="#c9794c" fill-opacity="0.6" stroke="#9b483b" stroke-width="1.5"/>')
out.append(f'<text x="{px_e(-18):.1f}" y="{py_e(3.5):.1f}" class="lbl">西翼值房 / 收表厅</text>')
out.append(f'<text x="{px_e(-18):.1f}" y="{YGE+20:.1f}" class="sm">台基 +0.90 m（6 阶）</text>')
out.append(f'<text x="{px_e(0):.1f}" y="{py_e(8.0):.1f}" class="lbl red">净宽 5.9 m（洞 6.4 m）</text>')
out.append(f'<text x="{px_e(0):.1f}" y="{YGE+20:.1f}" class="sm">平穿 ±0.00 m</text>')
out.append(f'<text x="{px_e(18):.1f}" y="{py_e(3.5):.1f}" class="lbl">东翼值房 / 候宣轩</text>')
out.append(f'<text x="{px_e(18):.1f}" y="{YGE+20:.1f}" class="sm">台基 +0.90 m（6 阶）</text>')

# C) 校核摘要与图例
out.append(f'<text x="{PX}" y="706" class="sub left">三、平面与立面通行复核摘要（K8 工作预留值）</text>')
out.append(f'<rect x="{PX}" y="720" width="{PW}" height="516" rx="6" fill="#f6f4e8" stroke="#b8c6bd" stroke-width="1.3"/>')

summary_lines = [
    ("1. 输入假设（原创工作尺寸，变更车制或改墙须重验）", True, "#253d3f"),
    ("· 万岁龙车凤辇：全长 9.0 m（轴后 3.5 / 轴前 5.5）× 宽 3.2 m × 高 4.8 m", False, "#385250"),
    ("· 转向半径 R = 12.0 m；采样 ≤ 0.05 m（误差上界 0.037 m）；中门扣开扇 0.25 m/侧", False, "#385250"),
    ("· 仪仗六列纵队：并排宽 4.2 m × 段深 6.0 m；中门撤槛平穿（0% 纵坡）", False, "#385250"),
    ("2. 往返双程与立面核验结果（设计预留门槛 ≥ 0.50 m）", True, "#253d3f"),
    (f"· 龙车北行入朝穿殿：采样最小 {min_n:.3f} m，保守余量 {safe_n:.3f} m（通过）", False, "#1b5e4a"),
    (f"· 龙车南行出驾绕屏：采样最小 {min_s:.3f} m，保守余量 {safe_s:.3f} m（通过）", False, "#1b5e4a"),
    (f"· 六列仪仗方阵穿殿：采样最小 {min_f:.3f} m，保守余量 {safe_f:.3f} m（通过）", False, "#1b5e4a"),
    (f"· 殿前中轴停驾受礼：距西坪队列 {d_car_west:.2f} m，出驾距东坪 {min_ce:.2f} m（通过）", False, "#1b5e4a"),
    ("· 立面净空核验：中门净高 6.0 m 对龙车华盖 4.8 m 余 1.20 m（通过）", False, "#1b5e4a"),
    ("3. 反例核验（证明方案 A1 扩垣与宽门必要性）", True, "#984637"),
    (f"· 反例 A（不扩垣，端门至内屏压至 12 m）：最小净距 {min_ca:.3f} m → 撞内屏失败", False, "#984637"),
    (f"· 反例 B（中门收窄至 3.6 m 扣开扇）：最小净距 {min_cb:.3f} m → 剐蹭门扇失败", False, "#984637"),
    ("4. 图例与《西游记》分时运转", True, "#253d3f"),
    ("· 青色带：北行入朝扫掠　　浅绿带：南行出驾扫掠　　绿框：殿前朝南受礼位", False, "#385250"),
    ("· 平日闭中门与东西角门（朱色门扇）：外客止于前坪/候宣轩，直符走西厅，天师经北便门启奏", False, "#385250"),
    ("· 大典演礼：百官先横过御道分列，清道后御驾南出通明殿受礼，礼毕绕屏东出端门", False, "#385250"),
    ("· 执殿防务：中厅北两侧设执殿灵官值位（呼应第 7 回通明殿里截敌旧事）", False, "#385250"),
]
ty = 752
for txt, is_bold, col in summary_lines:
    wt = ' font-weight="bold"' if is_bold else ""
    sz = "15" if is_bold else "14"
    indent = 20 if is_bold else 34
    safe_txt = txt.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    out.append(f'<text x="{PX+indent}" y="{ty}" class="left" font-size="{sz}"{wt} fill="{col}">{safe_txt}</text>')
    ty += 27.5 if is_bold else 25.0

out.append('</svg>')

svg_text = "\n".join(out)
ET.fromstring(svg_text)
target = Path(__file__).resolve().parents[1] / "天宫舆图/通明殿布局详图.svg"
target.write_text(svg_text, encoding="utf-8")
print("XML verified & wrote", target)
