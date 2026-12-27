"""Python 3 + Shapely 2。运行时复核并重绘详图。坐标单位米，南为正。"""
from math import sin, cos, pi, acos, ceil, sqrt
from pathlib import Path
from shapely import Polygon, LineString, Point, box, union_all

def drive(start, legs):
    x,y,a = start
    poses = [start]
    for length, radius in legs:
        # 有符号半径控制转向。每一步沿圆弧精确积分。
        n = ceil(length/.05)
        for i in range(n):
            if radius:
                b = a + length/n/radius
                x += radius*(sin(b)-sin(a))
                y += radius*(cos(a)-cos(b))
                a = b
            else:
                x += length/n*cos(a)
                y += length/n*sin(a)
            poses.append((x,y,a))
    return poses

def hull(p, back=5, front=5, w=1.1):
    x,y,a = p
    return Polygon([(x+i*cos(a)-j*sin(a),y+i*sin(a)+j*cos(a))
                    for i,j in [(-back,-w),(front,-w),(front,w),(-back,w)]])

def sweep(route, rear=5):
    return union_all([hull(p,rear) for p in route])

def line(route):
    return LineString([p[:2] for p in route])

up = drive((0,70,0),[(30,0),(6*pi,-12),(16,0),(6*pi,12),(96,0)])
loop = drive(up[-1],[(10*pi/3,10),(50*pi/3,-10),(10*pi/3,10)])
down = [(x,y,a+pi) for x,y,a in reversed(up)]
assert Point(loop[-1][:2]).distance(Point(150,30)) < 1e-7
angle = acos(.85)
bay = drive((58,30,0),[(12*angle,-12),(12*angle,12),(18,0),
                       (12*angle,12),(12*angle,-12)])
yard = box(144,15,182,45)
passing = box(54,23,106,34)
road = union_all([line(up).buffer(3,quad_segs=96),box(-6,67,2,73),yard,passing])
walls = [box(65,10,95,21), box(125,12,143,22),box(116,19,118,27),
         box(116,33,118,42),box(127,24,139,27)]
assert all(road.intersection(w).area < 1e-6 for w in walls)
# 驾畜前缘、轮轴和料尾各自复验
for title,dims in [('前缘',(0,5,1.1)), ('车轮',(1,1,1.1)), ('料尾',(5,0,1.1))]:
    part = union_all([hull(p,*dims) for p in up])
    print(title, round(part.distance(road.boundary),4))
    assert road.covers(part)
assert line(up).length > 179.69
assert hull((133,30,0)).distance(walls[-1]) > 1.89
runs = []
for name,route,rear in [('进场',up,5),('空车掉头',loop,2),('返程',down,2),('避车',bay,5)]:
    swept = sweep(route,rear)
    gap = swept.distance(road.boundary)
    print(name,len(route),round(gap,4), '最近外廓点', end=' ')
    from shapely.ops import nearest_points
    print(tuple(round(v,2) for v in nearest_points(swept,road.boundary)[0].coords[0]))
    # 最近采样点弧长不超过 .025，最远角点距轴小于 5.13
    assert road.covers(swept) and gap-.025*(1+5.13/10) > .5
    runs.append(swept)
park = hull((80,26.4,0))
print('避车净距',park.distance(runs[2]))
assert park.distance(runs[2]) > 1.35
narrow = line(up).buffer(2)
print('4m弯道越界',sqrt(13.1**2+25)-14)
assert not narrow.covers(sweep(up[650:900]))

def shape(g,fill,stroke='none',width=.1):
    parts = [g] if g.geom_type=='Polygon' else g.geoms
    d = ''
    for poly in parts:
        for ring in [poly.exterior,*poly.interiors]:
            d += 'M'+' '.join(f'{x:.3f},{y:.3f}' for x,y in ring.coords)+'Z'
    out.append(f'<path d="{d}" fill-rule="evenodd" fill="{fill}" stroke="{stroke}" stroke-width="{width}"/>')

def label(x,y,msg,size=2.35,color='#213e39'):
    out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}">{msg}</text>')

out = ['''<svg xmlns="http://www.w3.org/2000/svg" viewBox="-10 -10 210 135" width="1680" height="1080">
<title>壁宿至室宿 · 料车转向校核</title>
<rect x="-10" y="-10" width="210" height="135" fill="#faf8ef"/>
<g text-anchor="middle" font-family="Noto Sans CJK SC,sans-serif">
<path fill="#e1e9db" d="M-7 4H197V53L145 48 100 52 55 45 51 79H-7Z"/>
<path fill="#b5caba" d="M-7 4H197V9L115 7 107 17 102 8 56 8 34 29 29 51 -7 57Z"/>
<path fill="#a5b4a7" d="M102 56L111 34 115 48 112 55Z"/>
<path fill="none" stroke="#8e7352" stroke-width="2.4" d="M182 30L188 28L192 31L197 27"/>
<path fill="none" stroke="#fff3d1" stroke-width=".28" d="M183 28.4l.7 2.4M184 28.1l.7 2.4M185 27.8l.7 2.4"/>
<path fill="none" stroke="#d4b577" stroke-width="3" d="M80 21V23M133 22V24"/>
''']
shape(road,'#f7dfab','#886731',.22)
for w in walls: shape(w,'#fdf4da','#775432',.22)
shape(union_all(runs[:3]).simplify(.012),'#75b4ad')
shape(runs[3].simplify(.012),'#b4cd8e','#638047')
for route in (up,loop,bay):
    pts = ' '.join(f'{x:.2f},{y:.2f}' for x,y in line(route).simplify(.015).coords)
    out.append(f'<polyline fill="none" stroke="#204b46" stroke-width=".19" stroke-dasharray="1 .6" points="{pts}"/>')
for route,i,rear in [(up,780,5),(up,1470,5),(bay,len(bay)//2,5),(up,-341,5),(loop,len(loop)//2,2)]:
    p = route[i]
    shape(hull(p,rear),'none','#9f432b',.24)
    shape(hull(p,-2,5,.95),'#a44932')
    shape(hull(p,1,1),'#334842')
    if rear==5: shape(hull(p,5,-1,.6),'#ba843d')
for x,y,msg in [(12,64,'阙内 · 桥西分路 →'),(22,49,'内侧石壁'),(52,56,'临崖'),(29,61,'甲弯 R12'),(44,21,'乙弯 R12'),(80,16,'壁宿书库'),(80,19.5,'南门'),(80,39,'避车坪 52 × 11'),(107,53,'干沟'),(111,16,'沟头'),(134,18,'室宿工场'),(133,26.3,'卸料台'),(117,46,'西口净宽 6'),(163,50,'回车坪 38 × 30'),(166,31,'R10'),(190,23,'换驮 →'),(190,36,'宽 2.4'),(81,31,'←'),(15,71,'→')]:
    label(x,y,msg,2.15 if msg=='卸料台' else 2.35)
label(40,-2,'蛟龙山西段   /   书库至工场',4.6)
label(158,-2,'平面净尺寸 · 米　　　　北 ↑',3)
out.append('<path stroke="#21443b" stroke-width=".7" d="M5 83H25M5 82V84M15 82V84M25 82V84"/>')
out.append('<path d="M30.32 72.02L35 79H43" stroke="#9f432b" stroke-width=".25" fill="none"/><circle cx="30.32" cy="72.02" r=".42" fill="#9f432b"/>')
label(47,83,"甲弯外沿 · 余 0.978 m",2.7,"#9f432b")
label(15,88,'0　　　 10　　　 20 m')
for y,msg in [(63,'青色　进场与空返扫掠　　　浅绿　避车扫掠　　　黄底　可用净地'),(69,'虚线　车轴中心轨迹　　　　红框　车驾外廓　　　深色　轮轴位置'),(77,'甲、乙弯道及直道净宽 6 m，双弯之间直段 16 m。过沟头后从西口进场。'),(83,'卸料位在台南。卸完后先右折，再绕坪向左回转，沿原路西返。'),(89,'避车时上行车靠北停稳，下行车沿主线通过。图中姿态分时绘出。')]:
    label(123,y,msg,2.85)
out.append("""<path d="M-4 96H194" stroke="#abb6ae" stroke-width=".2"/>
<path d="M0 118L83.7 107.956H179.7" fill="none" stroke="#956133" stroke-width=".55"/>
<path d="M0 118H179.7M83.7 108V118" fill="none" stroke="#799184" stroke-width=".2" stroke-dasharray="1 1"/>""")
label(42,102,"西段纵断面 · 沿车轴路线展开，竖向放大 3 倍",2.9)
label(31,111,"上坡 4%")
label(133,105,"书库前至回车坪 · 同高台地")
label(6,122,"起点 ±0")
label(84,122,"乙弯出弯 +3.35 m")
label(166,122,"回车起点 179.70 m")
out.append('</g></svg>')
(Path(__file__).resolve().parents[1]/'天宫舆图/蛟龙山西段布局详图.svg').write_text('\n'.join(out))
