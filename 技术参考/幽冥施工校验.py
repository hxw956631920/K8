"""标准库验算与总导出。先验证实体、路线、层间联接，再生成全部图纸和厘米放样数据。"""
import json
from math import atan2
from 幽冥放样 import *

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
    return (
        min(a[0], b[0]) - 1e-12 <= p[0] <= max(a[0], b[0]) + 1e-12
        and min(a[1], b[1]) - 1e-12 <= p[1] <= max(a[1], b[1]) + 1e-12
    )


def segs_intersect(a, b, c, d):
    o1, o2 = orient(a, b, c), orient(a, b, d)
    o3, o4 = orient(c, d, a), orient(c, d, b)
    if (o1 > 0 and o2 < 0 or o1 < 0 and o2 > 0) and (o3 > 0 and o4 < 0 or o3 < 0 and o4 > 0):
        return True
    if abs(o1) <= 1e-12 and on_seg(a, b, c):
        return True
    if abs(o2) <= 1e-12 and on_seg(a, b, d):
        return True
    if abs(o3) <= 1e-12 and on_seg(c, d, a):
        return True
    if abs(o4) <= 1e-12 and on_seg(c, d, b):
        return True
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


def drive(start, legs, step=0.05):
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


def hull(pose, back, front, half_w):
    x, y, a = pose
    ca, sa = cos(a), sin(a)
    return [
        (x + i * ca - j * sa, y + i * sa + j * ca)
        for i, j in [(-back, -half_w), (front, -half_w), (front, half_w), (-back, half_w)]
    ]


def check_route(name, poses, obstacles, back, front, half_w, r_min, step=0.05):
    min_d = 1e18
    worst = None
    bounds = [(min(x for x,y in a), min(y for x,y in a), max(x for x,y in a), max(y for x,y in a)) for _,a in obstacles]
    for idx, p in enumerate(poses):
        h = hull(p, back=back, front=front, half_w=half_w)
        l,t,r,b = min(x for x,y in h), min(y for x,y in h), max(x for x,y in h), max(y for x,y in h)
        for (ob_name, ob_poly),(x1,y1,x2,y2) in zip(obstacles,bounds):
            if max(x1-r,l-x2,y1-b,t-y2)>=min_d:
                continue
            d, q1, q2 = poly_dist(h, ob_poly)
            if d < min_d:
                min_d = d
                worst = (idx, p, ob_name, q1, q2)
    r_max = hypot(max(back, front), half_w)
    disc_err = (step * 0.5) * (1.0 + (r_max / r_min if r_min else 0.0))
    safe_gap = min_d - disc_err
    print(
        f"[{name}] 姿态={len(poses)} | 采样最小净距={min_d:.4f} m | "
        f"离散误差={disc_err:.4f} m | 保守余量={safe_gap:.4f} m | "
        f"最窄处={worst[2]} @ ({worst[3][0]:.2f}, {worst[3][1]:.2f})"
    )
    return {
        "name": name,
        "poses": len(poses),
        "min_d": min_d,
        "disc_err": disc_err,
        "safe_gap": safe_gap,
        "worst_obs": worst[2],
        "worst_pt": worst[3],
        "worst_pose": worst[1],
    }


def seg_hits_any_poly(a, b, polys):
    for poly in polys:
        n = len(poly)
        for i in range(n):
            if segs_intersect(a, b, poly[i], poly[(i + 1) % n]):
                return True
    return False


# ============================================================================

# 保留原版刚性矩形扫掠法。车的后悬比前悬短 0.4 m，舟以几何中心转向。
SHAPES = {'cart':(2.2,2.6,1.2,8,.05), 'squad':(1.2,1.2,1.2,2.8,.05), 'boat':(7,7,2.2,22,.1)}
CITY_OBS=[
    ('北门西垛',(-76,-74,-2.95,-70)),('北门东垛',(2.95,-74,76,-70)),
    ('西门北垛',(-76,-70,-72,-26.55)),('西门南垛',(-76,-21.45,-72,36.05)),
    ('东门北垛',(72,-70,76,-26.55)),('东门南垛',(72,-21.45,76,56)),
    ('一殿台基',(-64,-62,-28,-32)),('公廨台基',(28,-62,64,-32)),
    ('总殿北阶',(-4,-17.84,4,-14)),('总殿台基',(-20,-14,20,12)),
    ('判官司',(28,-16,64,14)),('二殿',(-64,-16,-28,-2)),
    ('羁押笼',(-17.7,-188,-12.3,-184)),('交割驿亭',(-16,-142.5,-6,-135.5))]
SHED_OBS=[
    ('车棚西柱',(51,-34.55,54.7,-34)),('车棚东柱',(59.3,-34.55,63,-34)),('车棚北壁',(51,-45,63,-44.45)),
    ('车棚西壁',(51,-45,51.55,-34)),('车棚东壁',(62.45,-45,63,-34)),('北坪西侧',(28,-62,50.5,-32)),
    ('北坪东沿',(63,-62,64,-32)),('判官司',(28,-16,64,14))]
PASS_OBS=[
    ('西闸北墩',(233,-34,239,-26.6)),('西闸南墩',(233,-21.4,239,-14)),
    ('东闸北墩',(271,-34,277,-26.6)),('东闸南墩',(271,-21.4,277,-14)),
    ('北壁交签房',(244,-36.5,266,-28)),('南岩壁',(239,-20.2,271,-14)),
    ('北坡肩',(282,-30,346,-27.8)),('南坡肩',(278,-20.2,346,-18)),('候船棚',(348,-44,362,-34))]
STAIR_OBS=[
    ('南护壁',(-31.2,2.3,4,4.2)),('中隔岩墩',(-23.2,-3.3,4,-2.3)),
    ('北岩壁',(-31.2,-9.9,4,-7.9)),('折返崖墙',(-33.2,-9.9,-31.2,4.2))]
SEA_OBS = [
    ('岸坪',(346,-48,370,0)),('北石堤',PIERS[0]),('南石堤',PIERS[1]),
    ('水门北墩',WATER_GATE[0]),('水门南墩',WATER_GATE[1]),('港池东岸',(644,-40,648,-8)),
    ('港内北岸平台',QUAY),('港北崖',(612,-50,644,-40)),('港南崖',(612,-8,644,2))
]+[(name,b) for name,b in zip(['北滩','南滩','北礁','南礁','北涡','南涡'],REEFS)]

def routes():
    return {
        'A1':('cart',(0,-182,pi/2),[(150,0),(4*pi,-8),(76,0)],CITY_OBS),
        'A2':('cart',(-148,-24,0),[(88,0)],CITY_OBS),
        'A3':('cart',(30,-24,0),[(19,0),(4*pi,-8),(7.5,0)],SHED_OBS),
        'C1':('squad',(0,0,pi),[(24,0),(2.8*pi,2.8),(24,0)],STAIR_OBS),
        'D1':('cart',(84,-24,0),[(274,0)],PASS_OBS),
        **{f'D{i+2}':('boat',(*BOATS[i],0),boat_legs(i),
            SEA_OBS+[('邻舟',area(BOATS[1-i],14,4.4))]) for i in (0,1)}}

def measure():
    tests={}
    traces={}
    for label,(kind,start,legs,obs) in routes().items():
        body=SHAPES[kind]
        poses=drive(start,legs,body[-1])
        assert all(not r or abs(r)>=body[3] for d,r in legs)
        o=[(n,rect(*b)) for n,b in obs]
        note=check_route(label,poses,o,*body)
        assert note['safe_gap']>.8
        note.update(start_xy_rad=start,legs_m=legs,end_xy_rad=rnd(poses[-1]),
                    shape=kind,obstacles=obs,angular_peak_deg=round(max(abs(degrees(q[-1])) for q in poses),5))
        if kind=='boat':
            assert rnd(poses[-1])==[634,-24,0]
            note['gate']=check_route(label+' 水门',poses,[a for a in o if '水门' in a[0]],*body)
            assert note['gate']['safe_gap']>2.2
            assert min(abs(poses[0][1]-PIERS[k][j])-body[2] for k,j in [(0,3),(1,1)])>0
        tests[label]=note
        traces[label]=poses

    # 16+12 折角的局部坐标为向西后向北。P2 取镜像旋转。硬岩占据内角。
    corner=[rect(-13.2,-14,2,-2.8),rect(-22,2.8,2,8),rect(-22,-14,-18.8,2.8)]
    near=[(3,-2.6+j*.52) for j in range(11)]
    far=[(-18.5+i*.5,-12) for i in range(11)]
    def visible(targets):
        return sum(not seg_hits_any_poly(p,q,corner) for p in near for q in targets)
    assert visible(far)==0
    # 故意缩窄、封堵或换成直视。负例均重新代入判据。
    cases={}
    for k,v,b in [('A1','窄东门',(72,-34,76,-25.15)),('A3','车棚窄口',(58,-35,63,-34)),('C1','窄折返',(-30,-9.9,-27.2,4.2)),
                  ('D2','窄水门',(600,-45,612,-26)),('D3','南堤侵泊',(370,-15,396,-8))]:
        cases[v]=check_route('反例 '+v,traces[k],[(v,rect(*b))],*SHAPES[routes()[k][0]])['min_d']==0
    cases.update({'直洞可见':visible([(-16,-2.5+i*.5) for i in range(11)])>0,
                  '低脊漫水':-5.2-(-4.5)<0,'窄桥并行':1.6-2*.9<0,'浅礁擦底':1.2-1.4<0,
                  '方城角穿崖':86/2*2**.5>55,'横案截轴':poly_dist(rect(-3,-10,3,8),rect(-8,-8,8,-6))[0]==0,
                  '堆衣侵浅滩':poly_dist(rect(-31,130,-25,140),rect(-30,132,-18,137))[0]==0})
    assert all(cases.values()),cases
    # 浅滩与深渊不用同一寻路表。高水时浅滩淹没，静态通道只核桥。
    assert abs((162.5*120)/1000-19.5)<1e-10 and abs(2.08/13-.16)<1e-9
    assert abs(4.8-30*.16)<1e-8 and 8<=ROCK[2][1]-ROCK[1][1]<=12
    assert ROCK[0][0]<-140 and ROCK[1][0]>-64
    assert all(abs(x-u)>6+w for x,y in CLOTH for u,w in [(-28,3),(0,1.8),(28,5)])
    assert -6+.5==-5.5 and -13.5+8==-5.5
    assert all(a+b>0 for a,b in [(-1.2,4.5),(-1.2,5),(9.4,-7.4),(7.2,-4.6)])
    # 先验厅内实物；转轮堂按中轴保留4米。判官司两室与公廨另见详图。
    for i in range(1,11):
        door=HALLS[i-1][9]
        x,y=hall_center(i)
        l,t,r,b=hall_box(i)
        obs=hall_furniture(i)
        path = rect(-2,t,2,b) if i==10 else (
            rect(x-2,y-1.4,r,y+1.4) if door=='东' else
            rect(x-1.4,y,x+1.4,b) if door=='南' else rect(x-1.4,t,x+1.4,y))
        inside=[]
        for a in obs:
            w,d,_=a['size_mm']
            box=area(a['world_m'],w/1000,d/1000)
            assert l+.45<=box[0]<box[2]<=r-.45 and t+.45<=box[1]<box[3]<=b-.45,(a,box,hall_box(i))
            assert all(poly_dist(rect(*box),p)[0]>0 for p in inside+[path]),a
            inside.append(rect(*box))
    for o in field_items():
        if o['zone']=='森罗总殿':
            assert abs(o['world_m'][0])-o['size_mm'][0]/2000>=3
    # 洞间连廊：两端各留8米平地，踏深320，每15级一平台。
    rises=[]
    for a,b in zip(LF_PATH,LF_PATH[1:]):
        length=hypot(b[0]-a[0],b[1]-a[1])
        n=round(abs(b[2]-a[2])/.16)
        assert abs(n*.16-abs(b[2]-a[2]))<1e-8
        used=n*.32+1.6*(ceil(n/15)-1)
        assert used+16<length
        rises.append([n,round(used,4),round(length,4)])
    for i,p in enumerate(LF):
        assert p[3]-p[2]>12 and 36-p[3]>=26
        assert pt_in_poly(p[:2],cave_outline(i))
        if i:assert poly_dist(cave_outline(i-1),cave_outline(i))[0]>0
    assert 90*.15==13.5 and abs(95*.16-15.2)<1e-8
    assert 30<=RADIUS<=40 and CENTER[1]-RADIUS>240
    assert 2*16*sin(pi/len(SPOKES))>5.6 and len(SPOKES)==6
    tests['engineering']=dict(rock_cover_m=[round(36-a[3],2) for a in LF],rays_visible_each=visible(far),
        lf_flights_steps_run_length_m=rises,bridge_slope_pct=16,bank_freeboard_m=[3.3,3.8],
        sea_under_keel_m=2,sea_overhead_m=2.6,cart_ramp_pct=round(570/68,4),
        north_grades_pct=[round(460/47,4),round(540/55,4)],negative_tests=cases)
    return tests,traces


def footprint(obj):
    w,d,h=[q/1000 for q in obj['size_mm']]
    return hull((*obj['world_m'][:2],radians(obj['yaw_deg'])),w/2,w/2,d/2)

def axis_clear(route,poly):
    return min(poly_dist([a[:2],b[:2]],poly)[0] for a,b in zip(route,route[1:]))

def verify_control(tests,land,field,cy,hell):
    from 幽冥施工图_翠云宫 import verify_cuiyun_geometry
    from 幽冥施工图_十八层地狱 import verify_hell_geometry
    assert len(ZONES)==len(WAVES)==13
    assert set(range(1,14))=={o['zone'] for o in land}
    assert set(ROUTES)==set(WIDTHS)
    assert len(set(o['id'] for o in land+field+cy+hell))==len(land+field+cy+hell)
    assert tests['A1']['end_xy_rad']==tests['D1']['start_xy_rad'] or tuple(tests['A1']['end_xy_rad'])==tests['D1']['start_xy_rad']
    assert tests['A3']['end_xy_rad'][:2]==[57,-39.5]
    assert tests['D1']['end_xy_rad'][:2]==[358,-24]
    geometries={o['id']:o for o in field}
    for o in land+field+cy+hell:
        x,y,z=o.get('center_m',o.get('world_m'))
        assert cm([x,y,z])==o.get('center_uu',o.get('ue5_center_uu'))
        assert min(o['size_uu'])>0
        (l,r),(t,b),(lo,hi)=LIMITS[o['sublevel']]
        if 'size_mm' in o:
            assert all(abs(a*.1-b)<.001 for a,b in zip(o['size_mm'],o['size_uu']))
            shape=footprint(o)
        else:
            assert cm(o['size_m'])==o['size_uu']
            shape=rect(*area((x,y),*o['size_m'][:2]))
        assert all(l<=u<=r and t<=v<=b for u,v in shape),o
        top=z+o['size_uu'][2]*.01
        assert lo<=z<=top<=hi+1e-6,o
    for i in range(6):
        g=footprint(geometries[f'LF-{i+1}'])
        poly=cave_outline(i)
        assert all(pt_in_poly(q,poly) for q in g)
        assert not any(seg_hits_any_poly(q,g[j-1],[poly]) for j,q in enumerate(g))
        assert axis_clear(LF_PATH,g)>2.4
        assert axis_clear(P2,g)>2.8 and axis_clear(P3,g)>2.8
        assert min(z for x,z in vault_xz(i))-LF[i][2]>=5
    pit=footprint(geometries['LF-J'])
    assert all(pt_in_poly(q,cave_outline(2)) for q in pit)
    assert axis_clear(LF_PATH,pit)>2.4 and poly_dist(pit,footprint(geometries['LF-3']))[0]>0
    for row in LF_GRADES:
        stairs=slope_steps(row)
        assert max(step['steps'] for step in stairs['flights'])<=16
        assert abs(stairs['signed_rise_mm']*row[3]*.001+row[1][2]-row[2][2])<1e-7
        assert stairs['flights'][-1]['end']==stairs['end']
    # 断碑按随葬朝向旋转后取长方形外廓，谷径按实宽验两肩。
    tombs=[footprint(o) for o in field if o['zone']=='蒿里']
    assert all(poly_dist(q,p)[0]>0 for j,p in enumerate(tombs) for q in tombs[:j])
    bank_gap=min(axis_clear(ROUTES['驿亭东岔'][2:],a)-1.8 for a in tombs)
    assert bank_gap>1 and min(axis_clear(ROUTES['驿亭东岔'][:3],a) for a in tombs)>2.7
    # 河岸。桥口、两水径和两岸的会合线同服从一份路线表。
    for i in range(1,5):
        box=footprint(geometries[f'NH-{i}'])
        for name,w in [('桥渡',2.8),('浅滩涉渡',6),('深渊险渡',6)]:
            assert axis_clear(ROUTES[name],box)>w/2
    assert 178.5-176-.9-1.5>.09 and abs(-1.2+.16*13-.88)<1e-6
    assert 44-38-.48>1.5 and 56-52-1.9>.0
    assert max(ROUTES['入宫'][i][0] for i in range(6))<80.1
    # 以中心线、阈限反推主通道。给定横截面，验一个宽0.9高2.1的静态人形代理。
    walk=[
        ('羁押笼东门',1.3,2.3),('三径中石桥',2.8,3.2),('衣领树下',3,3.2),
        ('登舟跳板',1.6,4.6),('渊坛石堤',5.6,None),('螺旋阶',4.5,None),
        ('大铁城西口',6,6),('内宫石廊',4.8,5),('外宫南门',3.9,5.2)]
    assert all(w>.9 and (not h or h>2.1) for _,w,h in walk)
    def joint(a,b):
        assert all(abs(u-v)<1e-6 for u,v in zip(a,b)),(a,b)
    for n,m in [('北崖石阶','黄泉路'),('西交割道','南麓访山'),('南麓访山','盘山石阶'),
                ('盘山石阶','高脊廊'),('转轮登簿','移牒送汤'),('移牒送汤','遗忘台南下')]:
        joint(ROUTES[n][-1],ROUTES[m][0])
    joint(P2[-1],LF_PATH[0])
    joint(P3[-1],LF_PATH[-1])
    joint(ROUTES['港池入井'][-1],spiral()[0]['entry'])
    joint(ROUTES['井内换径'][-1],spiral()[1]['entry'])
    joint(ROUTES['东绕望乡'][-1],ROUTES['桥渡'][0])
    joint(ROUTES['桥渡'][-1],ROUTES['转轮登簿'][0])
    # 泊湾与水门。收板时，舷侧到石岸和港内平台净水一致，落板各搭0.3。
    for i,y in enumerate([-36,-12,-28]):
        yc=BOATS[i][1] if i<2 else -24
        assert abs(abs(y-yc)-2.2-1.8)<1e-7
        assert abs(2.4-(abs(y-yc)-2.2)-.6)<1e-7
    for i in (0,1):
        assert BOATS[i][0]+18-7-396==2
        assert 644-634-7==3
    assert 110>=72*2**.5 and len(HELL_LAYERS)==18
    # 冰谷悬笼与下层顶、灰河底与下一层顶分开。
    assert -186-5.4>-192>-208+15 and -211>-228+14
    tests['engineering'].update(haoli_shoulder_m=round(bank_gap,4),walk_sections_m=walk,
        cuiyun=verify_cuiyun_geometry(),hell=verify_hell_geometry())
    return tests


def export_json(stem,data):
    """数字向量各占一行，变更可在版本差异中逐点核对。"""
    import re
    target=TECH/(stem+'.json')
    txt=json.dumps(data,ensure_ascii=False,indent=2,allow_nan=False)
    txt=re.sub(r'\[\s*(?:-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?[,]?\s*)+\]',
               lambda m:json.dumps(json.loads(m.group()),ensure_ascii=False),txt)
    target.write_text(txt+'\n',encoding='utf8',newline='\n')
    assert json.loads(target.read_text('utf8'))==json.loads(json.dumps(data))
    print(target.name,target.stat().st_size)

def main():
    if not __debug__:
        raise RuntimeError('验算依赖断言，请去掉 Python 的 -O 参数')
    from 幽冥施工图_翠云宫 import build_cuiyun_objects,build_ym_a01,build_ym_a02,ROOMS,DOORS_X,CAVE_CROWN
    from 幽冥施工图_十八层地狱 import build_hell_objects,build_ym_h00_h01,build_ym_h02_h18,build_section
    from 幽冥施工图_全境 import (build_city,build_south,build_lf,build_lf_detail,build_lf_section,build_east,
                               build_ring,build_ferry,build_region,build_control,build_world)
    tests,traces=measure()
    land,field,cy,hell=landmarks(),field_items(),build_cuiyun_objects(),build_hell_objects()
    verify_control(tests,land,field,cy,hell)
    eng=tests['engineering']
    for i in range(6):next(l for l in land if l['id']==f'YM_LF_In{i+1:02}')['vault_xz_m']=vault_xz(i)
    for o in field+hell:
        if 'local_m' not in o:o['local_m']=o['world_m']
    for obj in land:
        assert obj['wave']==WAVES[obj['zone']-1]
    for name,j in [('A1',1),('A2',1),('A3',1),('C1',1),('D1',1),('D2',1),('D3',1)]:
        tests[name]['origin_xy_m']=TURN if name=='C1' else [0,0]
    def gap(k):return round(tests[k]['safe_gap'],4)
    paths=['幽冥舆图/'+s+'.svg' for s in SHEETS]
    control=dict(schema='K8_YM_UE59_Geography_V2_20261230',
        coordinate_system=dict(unit='1 m = 100 uu',axes='+X East, +Y South, +Z Up',origin='森罗总殿中轴街面 (0,0,0)',
            rotation='yaw_deg 从 +X 顺时针。未给偏航的外廓均为世界轴长宽。',
            center='center_uu 的 XY 取平面中心，Z 取基准面。禁止再加半高。水、路、台面与顶界见 notes。'),
        blueprints=paths,sublevel_limits_xyz_m=LIMITS,
        zones=[dict(zone=i+1,name=n,wave=WAVES[i]) for i,n in enumerate(ZONES)],
        portals=[dict(id=code,name=n,contacts_m=a,contacts_uu=[cm(p) for p in a],source=b,destination=c)
                 for code,n,a,b,c in PORTALS],
        verification_summary=dict(A1_cart_north_to_east_safe_gap_m=gap('A1'),A2_cart_west_gate_safe_gap_m=gap('A2'),
            A3_cart_shed_safe_gap_m=gap('A3'),B_dike_margin_naihe_flood_m=3.3,B_dike_margin_xuewu_surge_m=3.8,
            B_naihe_bridge_width_m=2.8,B_naihe_bridge_slope_pct=16,C1_luofeng_stair_safe_gap_m=gap('C1'),
            C_luofeng_rock_isolation_m=min(eng['rock_cover_m']),C_vestibule_leaked_rays=eng['rays_visible_each'],
            D1_zhenyu_gate_safe_gap_m=gap('D1'),D1_heishi_slope_pct=eng['cart_ramp_pct'],
            D2_boat_yehai_safe_gap_m=gap('D2'),D3_boat_yehai_safe_gap_m=gap('D3'),
            D2_D3_gate_only_safe_gap_m=round(tests['D2']['gate']['safe_gap'],4),
            D2_boat_ukc_m=2,D2_tiewei_headroom_m=2.6),
        recommended_art_benchmark_slice=dict(name='三径、北岸湿衣、衣领树和池南岩脊',x=[-150,62],y=[104,184]),
        landmarks=land,city_gates=[dict(name=n,center_m=[x,y,0],opening_m=w,clear_m=[g,h],leaf_m=.25) for n,x,y,w,g,h in GATES],
        chambers=[dict(name=n,box_xyxy_m=b,base_z_m=z,height_m=h,entry=door,clear_width_m=w,wall_m=t)
                  for n,b,z,h,door,w,t in ROOM_PLAN],
        halls=[dict(hall=i,king=t[1],hall_box_xyxy_m=hall_box(i),entrance=('东西' if i==6 else '北南' if i==10 else t[9]),
                    clear_width_m=4 if i==10 else 3.2,wall_m=.45,light_K=t[12],interior=t[11])
               for i,t in enumerate(HALLS,1)],
        routes=[dict(name=k,main_width_m=WIDTHS[k],exceptions=WIDTH_NOTES.get(k,''),nodes_m=[rnd(v) for v in q],
                     nodes_uu=[cm(v) for v in q]) for k,q in ROUTES.items()],
        luofeng_stairs=[slope_steps(r) for r in LF_GRADES],
        cuiyun_annexes=[dict(name=n,box_xyxy_m=b,door=d,clear_m=3.6,threshold_m=4.8,
            door_xy_m=[DOORS_X[n],b[3] if d=='南' else b[1]] if n in DOORS_X else [b[0],(b[1]+b[3])/2]) for n,b,d in ROOMS],
        cuiyun_crown_at_y96_xz_m=CAVE_CROWN,
        river=dict(centerline_xy_m=RIVER,width_m=26,surface_m=-5.5,flood_m=-4.5,pool_xyxy_m=[-140,106,-64,130],
            pool_z_m=[-9,-6,-5],ridge_xy_m=ROCK,ridge_crest_min_m=-1.2,clothes_centers_xy_m=CLOTH,pieces_per_heap=80),
        rebirth=dict(outer_radius_m=36,inner_radius_m=16,radial_profile_rz_m=[[36,-3],[31.4,-3],[28,-4.6],
            [26.4,-4.6],[23,-6.2],[21.4,-6.2],[18,-7.8],[16,-7.8]],spokes_from_north_cw=SPOKES,spoke_width_m=5.6,
            wheel_center=[0,280,4],wheel_diameter_m=24),
        sea=dict(center=WELL,water_m=-6,bed_m=-9.4,annuli_r_outer_inner_m=[[n,ro,ri] for n,ro,ri,_,_ in LAND],
            cove_xyxy_m=[370,-48,389,0],piers_xyxy_m=PIERS,boat_centers_xy_m=BOATS,
            reef_exclusions_xyxy_m=REEFS,water_gate_obstacles_xyxy_m=WATER_GATE,port_xyxy_m=PORT,quay_xyxy_m=QUAY),
        movement_inputs_back_front_halfwidth_radius_step_m=SHAPES,verification=tests)
    inventory=dict(schema='K8_YM_UE59_Construction_V2_20261230',
        standard='XY 为基底中心，Z 见构件说明。size_mm 按偏航前的 X、Y、Z，弧件按径宽、弧长、厚高。1 m = 100 uu。',
        origin_notes='CY 的 local_m 相对 (32,64,2.4)，狱层构件相对 (784,-24,各层底)。其余 local_m 同 world_m。姿态角用度，井阶段角用弧度。',
        blueprints=paths,counts=dict(field_objects=len(field),cuiyun_palace_objects=len(cy),
            hell_18_sample_objects=len(hell),total_objects=len(field)+len(cy)+len(hell)),
        hell_18_layers_roster=layer_data(),well_center_xy_m=WELL,spiral_flights=spiral(),
        field_objects=field,cuiyun_palace_objects=cy,hell_18_objects=hell)
    print('锚点',len(land),'路线',len(ROUTES),'物件',inventory['counts'])
    build_city(traces)
    build_south()
    build_ym_a01()
    build_ym_a02()
    build_lf_detail(traces)
    build_lf_section()
    build_lf()
    build_ym_h00_h01()
    build_ym_h02_h18()
    build_section()
    build_ferry(traces)
    build_ring(traces)
    build_east()
    build_region()
    build_control()
    build_world()
    assert set(m.stem for m in MAPS.glob('*.svg'))==set(SHEETS)
    export_json('幽冥UE5放样坐标',control)
    export_json('幽冥施工物件清册_样板批',inventory)
    print('已完成 16 图与两份数据表。另运行审核记录中的复核.py 检验排版及链接。')

if __name__=='__main__':
    main()
