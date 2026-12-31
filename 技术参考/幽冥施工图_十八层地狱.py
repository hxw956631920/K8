"""铁围关井阶、十八层层场与阿鼻大铁城。所有层廊由井的正东切出，楼层之间按同轴同高连接。"""
from 幽冥放样 import *
from 幽冥图例 import *

# (层号、件名、局部偏移、尺寸、材料)。每层的主件与廊道分开，严禁将轴井落在层场中央。
DETAIL={
 1:[('拔舌钳台',(-9,-10),(10,5,2.1),'Iron'),('铁牛犁渠',(3,10),(32,4,1.6),'Iron+Slate')],
 2:[('吊筋铁桁',(-1,-9),(34,3,10),'Iron'),('卷索墩',(10,9),(4,4,4),'CharredOak')],
 3:[('双柱墨绳架',(-4,-10),(24,2,6),'Iron+Hemp'),('悬剪',(9,9),(7,4,7.8),'Blade')],
 4:[('铜钉树列',(2,-10),(29,5,9),'Bronze+Iron'),('钉床',(-8,10),(12,4,1.4),'Copper')],
 5:[('叠笼铜釜',(-7,-9),(8,8,9),'SteamedBronze'),('双灶',(5,9),(16,6,3.6),'FiredStone')],
 6:[('鼓风炉',(24,13),(6,8,8.5),'VolcanicRock')],
 10:[('石磨',(-8,-9),(14,14,4.5),'Basalt'),('悬梁铁碓',(8,10),(23,5,10.2),'Iron')],
 11:[('对合悬岩',(2,-10),(28,9,11),'MountainRock'),('千斤楔',(0,10),(18,5,7),'Iron')],
 12:[('裂车架',(-2,-10),(38,6,5.8),'Iron+Wood'),('悬秤',(9,10),(17,6,12),'Bronze')],
 13:[('阻光石壁',(-4,-10),(32,2,9),'Obsidian'),('灼铁丸槽',(5,10),(25,3,1.1),'HotIron')],
 14:[('熔岩火桥',(4,-14),(34,6,5),'Basalt'),('灼链悬笼',(-9,13),(9,8,14),'Iron')],
 15:[('铁刑台列',(-3,-9),(32,6,1.6),'Iron'),('悬钩拱架',(5,10),(20,3,10),'Iron')],
 16:[('侧廊铁床',(4,-12),(30,6,1.5),'HotIron'),('铁蛇铁狗兽槛',(-2,13),(26,5,6.5),'DarkIron')],
 17:[('双框锯架',(0,-11),(24,5,11.5),'Blade'),('铡砧台',(1,10),(22,6,1.2),'Iron')]}
def build_hell_objects():
    a=[]
    # 每个歇脚弧坪有控制半径、角度和基面，外阶护栏贴 R18 线的内侧。
    a.append(item('HL-03-00','西口接坪','井缘',station(20.25,pi+1.3/20.25,-4.95),
                  (4.5,2.6,.45),'Basalt','先平接，再起步',SEA,yaw=degrees(pi+1.3/20.25)))
    for j,b in enumerate(spiral()[0]['segments']):
        u,v=b['tread_end_rad'],b['to_rad']
        ang=(u+v)/2
        a.append(item('HL-03-%02d'%(j+1),'外阶弧坪','井缘',station(20.25,ang,b['z1_m']-.45),
                      (4.5,b['landing_m'],.45),'Basalt','净宽×中线弧长×板厚，按井阶段表弯制',SEA,yaw=degrees(ang)))
        start=b['from_rad']
        if j==7:v=u  # 末段歇坪内缘整段留口
        for k in range(5):
            t=start+(v-start)*(k+.5)/5
            z=max(b['z1_m'],b['z0_m']-(b['z0_m']-b['z1_m'])*(t-start)/(u-start))
            a.append(item(f'HL-02-{j*5+k+1:02}','内缘铁栏','井缘',station(17.89,t,z),(.22,17.89*(v-start)/5,1.45),
                          'ForgedIron','按阶段表随坡，折平处断开重接',SEA,yaw=degrees(t),cam='SeeThrough'))
    layers=layer_data()
    def add(n,code,name,x,y,w,d,h,mat,z=0,notes='',cam='NoCamCollision',fg='None'):
        b=layers[n-1]
        o=item(f'HL-{n:02}-'+code,name,b['name'],(HUB[0]+x,HUB[1]+y,b['z_bottom_m']+z),
               (w,d,h),mat,notes,b['sublevel'],fg,0,cam)
        o['local_m']=[x,y,z]
        a.append(o)
    for n,props in DETAIL.items():
        for j,(name,xy,whd,mat) in enumerate(props):
            add(n,'F'+str(j+1),name,*xy,*whd,mat)
    for j in range(12):
        add(6,'01-'+str(j+1).zfill(2),'赤烧中空炮烙铸铜火柱',-20+8*(j%6),-12 if j<6 else 12,1.4,1.4,4.8,
            'ForgedCopper+Basalt',notes='V3，粗凿独石高600，柱Ø850×4200 mm')
    for j in range(16):
        add(7,'01-'+str(j+1).zfill(2),'剑叶树',-24.5+7*(j%8),8 if j<8 else 16,4.2,4.2,6.8,'Iron+Basalt',
            notes='以树冠为包络，树座Ø2200 mm')
    add(7,'02','十二级刀山台',0,-12,26,14,6.4,'Blade+Iron')
    add(7,'03','高架巡栈',0,0,42,3.2,1.45,'Iron',2.45,'板面+2.8，栏高1.1，东西各14×200/360 mm踏步')
    add(7,'04','铁网',0,0,62,42,.8,'DarkIron',15.2,fg='FG_H07_Ceiling')
    for j,x in enumerate([-14,14]):
        add(8,'01-'+str(j+1),'冰谷吊桥',x,0,3.2,18.4,3.6,'ColdIron',-.4,'板面齐坪，净跨18')
        add(9,'02-'+str(j+1),'压魂天桥',x,0,3.4,16,3.2,'DarkIron',-.4,'板面齐坪，跨灰河14')
    for j in range(6):
        add(8,'02-'+str(j+1),'悬冰铁笼',[-25,0,25][j%3],-7.3 if j<3 else 7.3,3.2,3.2,3.8,'ColdIron',-5.4,'笼底悬于冰刺以上')
        add(9,'01-'+str(j+1),'铜镬石灶',-25+j*10,-16,4.2,4.2,3.8,'HotBronze+Stone',notes='镬Ø3000×2400，灶高1400 mm')
    add(8,'03','冻风闸',-33,-17,1.4,5.6,5.4,'FrozenSteel')
    for j,x in enumerate([-26,0,26]):
        add(9,'03-'+str(j+1),'捞魂吊臂',x,14,2.4,2.4,5.2,'CastIron',notes='臂扫半径4.5，图示虚圆')
    # 城墙留四个通口。两对壁段长33与28.5米，四角碰口齐平。门过梁与墙身同铸。
    for j in range(4):
        ns=j<2
        sign=1 if j%2 else -1
        def axes(a,b):return (a,b) if ns else (b,a)
        for i in [-1,1]:
            length=33 if ns else 28.5
            add(18,f'W{j+1}'+('A' if i<0 else 'B'),'焦铁城壁',*axes(i*(3+length/2),sign*33.75),
                *axes(length,4.5),16,'ScorchedIron',fg='FG_H18_WallTop')
        add(18,f'W{j+1}C','整铸门楣',*axes(0,sign*33.75),*axes(6,4.5),10,'ScorchedIron',6,'洞宽高各6',fg='FG_H18_WallTop')
    for j,y in enumerate([-8,0,8]):
        add(18,'BED'+str(j+1),'炽热大铁床',0,y,24,5,1.4,'IncandescentIron',notes='直落铁地，床间露地3 m')
    for j in range(3):
        add(18,'NET'+str(j+1),'倒钩铁罗网',0,0,72,72,5,'OxidizedIron',10+3*j,
            '低点含垂钩，下网锚铁壁，上两网接岩肩，层间错目',fg='FG_H18_Ceiling')
    for j in range(4):
        x=22*(-1 if j%2==0 else 1)
        y=20*(-1 if j<2 else 1)
        add(18,'S'+str(j+1),'铜蛇',x,y,8,4.2,3.6,'GildlessCopper')
        add(18,'D'+str(j+1),'铁狗',x,(-1 if j<2 else 1)*11,4.2,1.8,2.6,'ScorchedIron')
    return a

def verify_hell_geometry():
    steps=spiral()
    for j,run in enumerate(steps):
        assert run['landing_m']>1.7
        assert abs(run['radius_m']*radians(run['angle_deg'])-run['steps']*run['tread_mm']/1000-run['lead_m']-sum(d['landing_m'] for d in run['segments']))<1e-6
        for flat in [run['lead_m'],run['tail_m']]:
            assert run['radius_m']*sin(flat/run['radius_m'])>run['width_m']/2
        assert abs(sum(sum(s['rise_mm']) for s in run['segments'])/1000 - run['z_entry']+run['z_exit'])<1e-7
        assert all(0<len(s['rise_mm'])<=15 for s in run['segments'])
        if j:
            assert steps[j-1]['z_exit']==run['z_entry']
            if j>1:assert steps[j-1]['exit']==run['entry']
            assert run['exit']==[708,-24,run['z_exit']]
            layer=layer_data()[j-1]
            assert run['z_exit']+layer['clear_height_m']<=layer['z_top_m']
            assert layer['west_entry_m'][0]>710.25
    assert 2*RAD*pi>200*.30+13*1.7+5.6
    assert ABHI_W/2*2**.5<55 and 10+3*2+5<26
    assert 36-(4.5+12)>=6 and min(8-5,10-1.4)>=3
    a=build_hell_objects()
    for i in a:
        if 'local_m' not in i:continue
        r=layer_data()[int(i['id'].split('-')[1])-1]
        x,y,z=i['local_m']
        w,d,h=[t/1000 for t in i['size_mm']]
        assert abs(x)+w/2<=r['size_m'][0]/2 and abs(y)+d/2<=r['size_m'][1]/2
        assert z+h<=r['clear_height_m']+1e-6
        if r['layer']==18 and i['id'].split('-')[-1].startswith(('W','BED','D','S')):
            assert hypot(abs(x)+w/2,abs(y)+d/2)<55
        if r['layer'] in DETAIL:
            assert abs(y)-d/2>=2
    return dict(count=len(a),corner_margin_m=round(55-ABHI_W/2*2**.5,4),well_total_steps=sum(r['steps'] for r in steps),
                min_landing_m=min(r['landing_m'] for r in steps),outer_arc_deg=steps[0]['angle_deg'])


def draw_spiral(p,show_inner=True):
    p.dot(*WELL,23.4,'url(#cliff)',INK,1.8)
    p.dot(*WELL,18,'url(#well)',INK,1.6)
    for j in ([1,0] if show_inner else [0]):
        data=spiral()[j]
        r=data['radius_m']
        p.sector(WELL,r-2.25,r+2.25,data['start_rad'],data['segments'][0]['from_rad'],AMBER,SOFT,.8,8)
        for i,a in enumerate(data['segments']):
            t,u,v=a['from_rad'],a['tread_end_rad'],a['to_rad']
            p.sector(WELL,r-2.25,r+2.25,t,v,'#dfcfac' if not j else '#a5c1b8',INK,1.1,18)
            p.sector(WELL,r-2.25,r+2.25,u,v,AMBER if not j else '#689b91',SOFT,.8,12)
            count=len(a['rise_mm'])
            for k in range(count):
                b=t+(u-t)*k/count
                p.pl([point(WELL,r-2.25,b),point(WELL,r+2.25,b)],SOFT,.75)
            if j==0 and show_inner and i<7:
                p.pin(*point(WELL,r,(u+v)/2),i+1,RUST,10,12)
    p.box((666,-26.25,673.75,-21.75),FLOOR,GOLD)
    p.arrow([(666,-24),(673,-24)],RUST,2)
    if show_inner:
        p.box((708,-26.25,722,-21.75),MIST,TEAL,1.6)
        p.arrow([(708,-24),(722,-24)],TEAL,2.4)
        a,b=point(WELL,20.25,END),point(WELL,14,END)
        p.pl([a,b],AMBER,p.k*4.5)
        d=spiral()[0]['segments'][-1]
        p.pin(*point(WELL,21.2,d['tread_end_rad']+.048),8,RUST,10,12)
        p.arrow([a,b],RUST,2.3)
        p.tag(694,-29,'垂井  Ø36',18,WHITE,True,None)
        p.tag(694,-26,'外阶 R20.25',14,WHITE,False,None)
        p.tag(694,-23,'内阶 R14',14,WHITE,False,None)
        p.tag(694,-20,'净宽均为 4.5',14,WHITE,False,None)
        p.tag(694,-17,'顺时针下行',14,AMBER,True,None)
    else:
        p.tag(694,-24,'直下',14,WHITE,True,None)

def build_ym_h00_h01():
    s=Sheet(13,'YM-H01','铁围关直通垂井螺旋阶  /  十八层放样','北 ↑   ·   +Y 向南    /    层底即层廊标高    ·    m',1900,1460,RUST)
    s.panel(32,108,778,823,'一   井口至第一层','1 m = 12 px   /   西入，正东出层廊')
    p=Plan(s,420,509,12,694,-24)
    draw_spiral(p)
    p.tag(668,-28,'港池来路',15)
    p.tag(668,-20,'−4.50',15)
    p.tag(720,-28,'一层',15)
    p.tag(720,-20,'−40',15)
    p.tag(716,-7,'P5  −24',16,RUST)
    p.line(710,-9.2,714,-8,RUST,1.5)
    s.bar(80,833,12,10)
    s.text(275,838,'外圈  120 级   /   8 段   /   224.09°',16,RUST,'start',True)
    s.text(275,878,'内圈至一层  100 级   /   7 段   /   315.91°',16,TEAL,'start',True)
    s.panel(828,108,1040,823,'二   各层自井阶向东展开','同轴井心 (694, −24)    ·    层场中心 (784, −24)')
    rows=[]
    for r,step in zip(layer_data(),spiral()[1:]):
        rows.append([f"{r['layer']:02}",r['name'],str(r['z_bottom_m']),r['footprint_m'],str(r['clear_height_m']),
                     str(step['steps']),str(step['runs']),f"{step['landing_m']:.3f}",r['key_objects']])
    s.table(846,171,[54,157,71,89,64,61,58,82,364],['层','层场','底 Z','外廓','净高','级','段','中间坪','层内主件'],rows,36,15,(1,7,13,18))
    s.lines(850,878,['上段 01–06    /    中段 07–12    /    深段 13–18      ·      内阶首尾坪各 2.8，中间坪列中线弧长。'],28,16)
    s.panel(32,950,965,436,'三   展开断面  /  井口至第一层','横 5 px/m   ·   竖 6 px/m    /    实线为行走面')
    x=77
    def level(z):return 1035+(-z-4.5)*6
    for z in [-4.5,-24,-40]:
        y=level(z)
        s.line(69,y,954,y,HAIR,1,'5 4')
        s.text(956,y-14,f'{z:g} m',15,SOFT,'end')
    for j,run in enumerate(spiral()[:2]):
        if j:
            s.line(x,level(-24),x+31.25,level(-24),AMBER,5)
            s.text(x+12,level(-24)-29,'P5  同高换径',15,RUST,bold=True)
            x+=31.25
        pts=[(x,level(run['z_entry']))]
        x+=run['lead_m']*5
        pts.append((x,level(run['z_entry'])))
        for b in run['segments']:
            z=b['z0_m']
            for h in b['rise_mm']:
                z-=h/1000
                pts.append((x,level(z)))
                x+=5*run['tread_mm']/1000
                pts.append((x,level(z)))
            x+=b['landing_m']*5
            pts.append((x,level(z)))
        s.pl(pts,RUST if not j else TEAL,1.75)
    s.text(103,1128,'外阶  162.5 × 360 mm',16,RUST,'start',True)
    s.text(620,1128,'内阶  160 × 320 mm',16,TEAL,'start',True)
    s.text(69,1312,'入口从盆地西缘走至外圈起步。第八段落坪敞开，向井内平移 6.25 m。',17,INK,'start')
    s.text(69,1347,'井缘栏柱在净宽外。换径口、层廊开口断栏。所有弧坪按中线弧长放样。',17,SOFT,'start')
    s.panel(1014,950,854,436,'四   井阶节点与层廊','剖面方向由西向东')
    s.table(1035,1015,[191,155,155,100,210],['节点','X','Y','Z','控制边'],[
        ['外阶起步','673.750','−24.000','−4.5','井外半径 22.50'],
        ['P5 外','708.544','−9.910','−24','井缘半径 18.00'],
        ['P5 内','704.055','−14.259','−24','内阶外缘 16.25'],
        ['逐层正东落坪','708.000','−24.000','见上表','中心半径 14.00'],
        ['东廊起点','710.250','−24.000','同层底','廊宽 4.50'],
        ['阿鼻西口','748.000','−24.000','−430','开口净 6 × 6']],37,16)
    s.text(1035,1313,'第二层起，每层一转。上、中、深三段按落坪预载，交界不设高差。',16,SOFT,'start')
    s.text(1035,1348,'详见 H18 的火床与铁罗网剖面、全井纵剖及逐段踏步表。',16,SOFT,'start')
    s.finish()

def draw_mid(p,n):
    r=layer_data()[n-1]
    w,d,_=r['size_m']
    b=area((0,0),w,d)
    p.box(b,FLOOR,WALL,1.5)
    if n==7:
        p.room(b,'东南西北',4.5,2.5)
        for sign in (-1,1):
            p.stair((21, -1.6,26.04,1.6) if sign>0 else (-26.04,-1.6,-21,1.6),14,'x')
    else:
        p.rec(0,0,72,18 if n==8 else 14,ICE if n==8 else '#785751',WALL)
        p.rec(-34,0,4,24,FLOOR,WALL)
        for x in range(-30,32,5):p.line(x,-3,x+1.6,.5,WHITE if n==8 else AMBER,.9)
    p.rec(-w/2-2.5,0,5,4.5,ROAD,SOFT,.8)
    for o in build_hell_objects():
        if o['zone']!=r['name']:continue
        x,y,z=o['local_m']
        if n==7 and '铁网' in o['name']:continue
        if n==7 and '剑叶树' in o['name']:
            p.dot(x,y,2.1,WALL,INK)
            p.dot(x,y,1.1,STONE,WHITE,.6)
        elif n==9 and '吊臂' in o['name']:
            p.dot(x,y,4.5,'none',RUST,.9,'stroke-dasharray="3 2"')
            p.rec(x,y,2.4,2.4,WALL)
        elif '刀山' in o['name']:
            p.stair((x-13,y-7,x+13,y+7),12,'y',STONE,INK)
        else:
            p.rec(x,y,o['size_mm'][0]/1000,o['size_mm'][1]/1000,
                  WALL if n==7 else (INDIGO if z<-1 else AMBER),INK,.9)
            if n==9 and '铜镬' in o['name']:p.dot(x,y,1.5,FIRE,RED,.8)


def abhi(p):
    p.dot(0,0,55,'url(#cliff)',INK,2)
    # 火从四壁落下，留西侧来路。外缘火纹凹入，四角实测仍以 R55 为边界。
    for i in range(88):
        a=2*pi*i/88
        if abs(a-pi)<.09:continue
        p.poly([point((0,0),54,a-.034),point((0,0),50.6,a),point((0,0),53.9,a+.04),
                point((0,0),53,a+.008),point((0,0),45+i%6,a-.02)],FIRE if i%3 else '#c04429')
    p.box((-36,-36,36,36),'#e4c3a2',INK)
    p.rec(-46,0,22,4.5,FLOOR,SOFT,1)
    p.arrow([(-56,0),(-29,0),(-19,0)],RUST,2.6)
    for i in range(-27,28,9):
        p.line(i,-31,i,31,'#ac8067',1,'3 4')
        p.line(-31,i,31,i,'#ac8067',1,'3 4')
    for o in build_hell_objects():
        if not o['id'].startswith('HL-18-'):continue
        x,y,z=o['local_m']
        w,d,h=[t/1000 for t in o['size_mm']]
        if '城壁' in o['name']:p.rec(x,y,w,d,'url(#iron)',INK,1)
        if '床' in o['name']:
            p.rec(x,y,w,d,'url(#ember)',RUST,2)
            for v in range(-10,11,2):p.line(v,y-2.2,v,y+2.2,'#782c24',1.1)
        if '铜蛇' in o['name']:
            p.s.path('M'+pair(p.p(x-4,y))+' C'+ ' '.join(pair(p.p(u,v)) for u,v in [(x-3,y-4),(x,y-1),(x,y),(x,y+2.6),(x+3,y+2.6),(x+4,y)]),'none','#965027',p.k*.9)
            p.dot(x+3.6,y,.75,GOLD,INK)
        if '铁狗' in o['name']:
            p.rec(x,y,3.4,1.75,WALL,INK)
            p.dot(x-1.55,y,.82,INK)
    p.tag(0,-42,'业火绝壁',16,WHITE,True,None)
    p.tag(0,42,'大铁城  72 × 72',17,WHITE,True,None)
    p.tag(-46,-5,'西口',14,WHITE,True,None)
    p.tag(0,-19,'炽热大铁床 × 3',17,RUST)
    p.tag(0,19,'铜蛇与铁狗',16,INK)
    p.tag(0,26,'地坪 −430',15,SOFT)
    p.line(-38,0,-36,0,RUST,2)
    p.arc((0,0),55,0,2*pi,WALL,1.5)
    for x in (-30,30):
        for y in (-30,30):
            p.rec(x,y,3,3,'url(#net)',WALL,.8)

def build_ym_h02_h18():
    s=Sheet(14,'YM-H18','阿鼻大铁城  /  核心狱层与铁罗网','北 ↑    /    层场心 (784, −24)    ·    详图为局部坐标，单位 m',1890,1610,RUST)
    s.panel(32,108,922,922,'一   阿鼻地狱  /  撤顶平面','1 m = 7 px   ·   西入')
    p=Plan(s,482,556,7)
    abhi(p)
    s.dim(*p.p(-55,58),*p.p(55,58),'绝壁内径 110')
    s.bar(69,849,7)
    s.text(490,1004,'焦铁整壁厚 4.5   /   四向开口净 6 × 6   /   火床 24 × 5 × 1.4',16,SOFT)
    texts=[
        ['刀山剑树狱    −164','68 × 48  /  四壁厚 2.5','北坡十二级  26 × 14 × 6.4','剑树两列各八，冠幅 4.2','巡栈宽 3.2，板面高出地坪 2.8','东西各十四级，网底离坪 15.2'],
        ['寒冰裂谷狱    −186','72 × 44  /  谷宽 18','双桥  3.2 × 18.4，桥面齐坪','六笼  3.2 × 3.2 × 3.8','冰刺顶 −192，西接岸台','冻风闸偏北，主廊从西入'],
        ['灰河沸油狱    −208','72 × 48  /  河宽 14','北岸六镬，灶座 4.2 见方','双桥  3.4 × 16，桥面齐坪','南岸吊臂扫掠 R4.5，虚线为界','臂端与桥侧向相隔至少 5.8']]
    for j in range(3):
        y=108+310*j
        s.panel(971,y,885,301,f'{j+2}   H0{7+j}  /  {texts[j][0]}','1 m = 4.5 px')
        q=Plan(s,1195,y+170,4.5)
        draw_mid(q,7+j)
        s.lines(1410,y+82,texts[j][1:],42,16)
    s.panel(32,1048,1824,487,'五   大铁城西东剖面  /  Y = −24','横纵等尺  10 px/m   ·   西口剖切穿门楣，虚线示两侧实墙')
    q=Plan(s,640,1445,10)
    q.box((-56,0,56,3.6),'url(#iron)',INK)
    for sign in [-1,1]:
        q.poly([(sign*x,y) for x,y in [(55,0),(55,-8),(53,-15),(54,-22),(58,-28),(59,0)]],'url(#cliff)',INK)
        q.poly([(sign*x,y) for x,y in [(53,-3),(43,-19),(49,-14),(48,-25),(54,-14)]],'url(#ember)',RUST)
        q.rec(sign*33.75,-11,4.5,10,'url(#iron)',INK)
        q.rec(sign*33.75,-3,4.5,6,'none',SOFT,1.2,extra='stroke-dasharray="4 4"')
        q.tag(sign*43,-4.5,'业火',16,RUST)
    for j in range(3):
        pts=[(x,-(10.5+j*3+4.5*(x/36)**2)) for x in range(-36,37)]
        if j:
            for side in (-1,1):q.line(36*side,-15-3*j,55*side,-18-3*j,WALL,2.2)
        q.pl(pts,[WALL,'#805947',RUST][j],2.7)
        for x,y in pts[::3]:
            q.pl([(x-.25,y+.12),(x,y+.5),(x+.32,y+.26)],WALL,1.4)
    q.rec(0,-.7,24,1.4,'url(#ember)',RUST)
    q.tag(0,-5,'炽热大铁床',16,RUST)
    q.tag(0,-22,'倒钩铁罗网  ·  三层错目',17)
    q.tag(-22,-3,'西向层廊',14,SOFT)
    q.tag(23,-7,'最低钩尖 +10',15,TEAL)
    q.tag(0,2,'−430 m',16,WHITE,True,None)
    s.lines(1270,1148,[('铁地向上，城火向下',RUST),'崖盆半径 55。城角半径 50.912，余 4.088。','整铸城墙高 16，东、西两孔沿剖面贯通。',
        '三层网钩尖距地 10、13、16，边缘高 15、18、21。','上两重从两侧岩肩拉起，铁网随分层切顶保影。',
        '',('刑场与来路',RUST),'由西廊抵城内铁地。三床南北并列，床间净 3。','铜蛇沿床角盘曲，铁狗走墙根。火缝止在踏面外。',
        '床体局部透红，墙面留锻痕，倒钩的影子落在地上。'],35,16)
    s.finish()


def build_section():
    s=Sheet(15,'YM-H00','十八层地狱  /  纵向剖面与层场索引','左图沿 Y = −24  向北看    /    右图均为北 ↑，西接东廊',1880,1890,RUST)
    s.panel(32,108,859,1708,'一   同一垂井，逐层向东出廊','横 3.25 px/m   ·   竖 3.5 px/m')
    def u(x):return 146+(x-655)*3.25
    def v(z):return 205-3.5*z
    s.rect(u(660),v(-4.5),u(842)-u(660),v(-437)-v(-4.5),'url(#basalt)')
    s.rect(u(671.5),v(-4.5),45*3.25,19.5*3.5,'url(#well)')
    s.rect(u(676),v(-24),36*3.25,406*3.5,'url(#well)')
    s.line(u(654),v(-4.5),u(673.75),v(-4.5),GOLD,5)
    s.text(74,188,'港池  −4.5',15,TEAL,'start',True)
    s.text(u(694),188,'井轴 694',16,INK,bold=True)
    s.text(u(784),188,'场心 784',16,INK,bold=True)
    s.text(807,188,'底 Z',15,SOFT,bold=True)
    lip=[(u(673.75),v(-4.5))]
    for seg in spiral()[0]['segments']:
        for key,zkey in [('from_rad','z0_m'),('tread_end_rad','z1_m'),('to_rad','z1_m')]:
            lip.append((u(694+20.25*cos(seg[key])),v(seg[zkey])))
    lip.append((u(spiral()[1]['entry'][0]),v(-24)))
    s.pl(lip,AMBER,2.6)
    s.text(130,v(-24),'P5   −24',15,RUST,bold=True)
    for q in layer_data():
        n=q['layer']
        col=('#f0dfbd' if n<7 else '#c0d7d7' if n<13 else '#e4b39c')
        z=q['z_bottom_m']
        w,d,h=q['size_m']
        x=u(784-w/2)
        y=v(z)
        s.rect(x,v(z+h),w*3.25,h*3.5,col,INK,1.2)
        s.rect(u(708),y-12,x-u(708)+1,12,ROAD)
        s.line(u(708),y,u(784+w/2),y,INK,1.5)
        s.pin(92,y-10,f'{n:02}',TEAL if n<=6 else INDIGO if n<=12 else RUST,15,14)
        s.text(811,y-12,str(z),17,RUST,bold=True)
        s.text(u(784),v(z+h/2),q['name'],15,INK,bold=True)
        # 从侧面投影，不改变出层廊的水平标高。
        row=spiral()[n]
        pts=[(u(row['entry'][0]),v(row['z_entry']))]
        for j,b in enumerate(row['segments']):
            t,d0,d1=b['from_rad'],b['tread_end_rad'],b['to_rad']
            for k in range(7):
                t0=t+(d0-t)*k/6
                pts.append((u(694+14*cos(t0)),v(b['z0_m']+(b['z1_m']-b['z0_m'])*k/6)))
            pts.append((u(694+14*cos(d1)),v(b['z1_m'])))
        s.pl(pts,AMBER,2.8)
    for text_,z,c in [('上段',-85,TEAL),('中段',-196,INDIGO),('深段',-351,RUST)]:
        s.text(132,v(z),text_,16,c,bold=True)
    s.text(460,1776,'黄线为螺旋阶侧投影，横向浅色为层廊。剖面保留层场净高。',16,SOFT)
    s.panel(910,108,936,1708,'二   十八处刑场  /  同向揭顶','1 m = 2.25 px   ·   末层 1.47 px/m，详见 H18')
    for j,r in enumerate(layer_data()):
        col=j%3
        row=j//3
        x=926+col*303
        y=172+row*266
        s.rect(x,y,296,254,'#f4f0e5',GRID,1,3)
        s.text(x+148,y+24,f"{j+1:02}   {r['name']}   {r['z_bottom_m']} m",16,RUST if j in (0,6,12,17) else INK,bold=True)
        p=Plan(s,x+148,y+125,2.25 if j<17 else 1.47)
        if 7<=j+1<=9:draw_mid(p,j+1)
        elif j==17:
            p.dot(0,0,55,'url(#cliff)',INK)
            p.room((-36,-36,36,36),'东西南北',6,4.5,'#e2b18a')
            for y0 in (-8,0,8):p.rec(0,y0,24,5,'url(#ember)',RUST,1)
            p.rec(-45,0,20,4.5,ROAD,GOLD)
        else:
            w,d,_=r['size_m']
            p.box(area((0,0),w,d),FLOOR,WALL,1.6)
            p.rec(-w/2-4,0,8,4.5,ROAD,GOLD,.9)
            p.line(-w/2,0,w/2-2,0,TEAL,1,'5 3')
            for obj in build_hell_objects():
                if obj['zone']!=r['name']:continue
                a,b,_=obj['local_m']
                ow,od,_=obj['size_mm']
                w0,d0=ow/1000,od/1000
                p.rec(a,b,w0,d0,WOOD if b<0 else INDIGO,INK,1)
                kind=obj['name']
                if '磨' in kind or '铜釜' in kind or '双灶' in kind:
                    for cx in ([a-4,a+4] if '双灶' in kind else [a]):
                        p.dot(cx,b,d0*.47,GOLD,WHITE,.8)
                        p.dot(cx,b,d0*.24,WALL,INK,.6)
                elif any(m in kind for m in ('锯','钉','犁渠','床','悬剪','楔','碓','丸槽','刑台')):
                    for k in range(7):
                        station_x=a+(k-3)*w0/7
                        p.poly([(station_x-.8,b+d0*.4),(station_x,b-d0*.46),(station_x+.8,b+d0*.4)],AMBER)
                elif any(m in kind for m in ('架','桁','槛','笼','火桥')):
                    for k in range(5):
                        station_x=a+(k-2)*w0/5
                        p.line(station_x,b-d0*.4,station_x,b+d0*.4,AMBER,.9)
                        if '桁' in kind or '钩' in kind:p.line(station_x,b+d0*.4,station_x,b+d0*.4+3,INK,.9)
                elif '悬岩' in kind or '石壁' in kind:
                    p.pl([(a-w0*.48+w0*.08*k,b-d0*.35*(-1)**k) for k in range(13)],WALL,1.4)
                elif '铜火柱' in kind:p.dot(a,b,.58,FIRE)
                elif '悬秤' in kind:
                    for station_x in [a-5,a+5]:p.dot(station_x,b,2,AMBER)
                else:p.line(a-w0*.3,b,a+w0*.3,b,AMBER,1.6)
        s.text(x+148,y+229,r['key_objects'] if j!=17 else '大铁城  /  另按 1.47 px/m',14,SOFT)
    s.finish()

if __name__=='__main__':
    from 幽冥施工校验 import main
    main()
