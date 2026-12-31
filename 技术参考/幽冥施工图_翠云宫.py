"""翠云宫的行宫石坪、岩室平剖和可定位构件。单独执行时也走总导出，避免两份清册版本错开。"""
from 幽冥放样 import *
from 幽冥图例 import *

ROOMS=[
    ('善缘簿室',(62,66,85,76),'南'),('写经石室',(88,66,108,76),'南'),
    ('静思窟',(100,82,110,97),'西'),('茶药窟',(100,100,110,110),'西'),
    ('侍者歇处',(69,116,88,126),'北'),('藏经窟',(88.8,116,105.2,126),'北')]
DOORS_X = {'善缘簿室':73.5,'写经石室':95,'侍者歇处':78.5,'藏经窟':95}
CAVE_CROWN=[(58,16),(65,18),(76,22.1),(85,22.8),(96,19),(100,14)]

def build_cuiyun_objects():
    a=[]
    def add(id,n,zone,xyz,size,m,notes='',fg='Hall_1F',cam='NoCamCollision'):
        o=item('CY-'+id,n,zone,xyz,size,m,notes,fg='FG_Cuiyun_'+fg if fg else 'None',cam=cam)
        o['local_m']=rnd((xyz[0]-32,xyz[1]-64,xyz[2]-2.4))
        a.append(o)
    add('05','三足铸铜宝鼎与石座','西坪',(47,84,2.4),(2.4,2.4,2.45),'DarkBronze+Slate','沿用通过稿，离开中轴','Ledge')
    add('07','临崖宽阶','西坪',(57.44,96,2.4),(5.12,12,2.4),'BlueStone','16×150/320 mm','')
    add('08','入坪石阶','西坡',(29.44,96,0),(5.12,5,2.4),'BlueStone','16×150/320 mm','')
    add('10','地藏王菩萨与莲花须弥座','大愿殿',(91,96,4.8),(3.8,4.6,5.8),'Gilt+Vermilion','V2，面西，背光计入外廓')
    add('10B','锡杖立座','大愿殿',(91,91.8,4.8),(.55,.55,2.4),'PatinaBronze')
    add('11','大漆经案','大愿殿',(86,96,4.8),(1.1,3.8,.92),'DarkLacquer','案面朝西')
    add('12B','青石雕莲伏台','大愿殿',(81,96,4.8),(1.8,2.8,.38),'BlueStone','上承 CY-12A')
    add('12A','谛听','大愿殿',(81,96,5.18),(1.7,2.65,1.65),'Azurite+Gilt','V3 闭口伏卧，预留至耳角')
    for j in range(2):
        y=81 if j==0 else 111
        for k,x in enumerate([62,69,76,84,92,98]):
            add(f'P{j*6+k+1:02}','檐柱与覆莲础','大愿殿',(x,y,4.8),(1.2,1.2,7.2),'WornOak+Stone','Ø720，础1200，梁下净7200',cam='SeeThrough')
        for k,x in enumerate([66,82,91]):
            add(f'15-{j*3+k+1}','龛灯','大愿殿',(x,y+(-2 if j==0 else 2),5.8),(.65,.65,1.6),'Bronze','2800 K')
        for k,x in enumerate([69,75,81,87,93]):
            add(f'17-{j*5+k+1:02}','来谒石榻','大愿殿',(x,85 if j==0 else 107,4.8),(2.6,1.7,.72),'Bluestone+Elm','两侧各五')
        for k,x in enumerate([36,51]):
            add(f'19-{j*2+k+1}','风蚀石灯','西坪',(x,78 if j==0 else 114,2.4),(.8,.8,2.2),'Slate+Bronze','石坪边缘，暖光','Ledge')
    for j in range(4):
        add(f'23-{j+1}','藏经木柜','藏经窟',(91.3+3.9*j,124,4.8),(2.4,.55,2.6),'Elm','靠南壁','Rock')
    for j in range(3):
        add(f'24-{j+1}','善缘簿案','善缘簿室',(66+7*j,70,4.8),(2.4,.9,.82),'OiledElm','采北壁漫反射','Rock')
    add('24B','写经长几','写经石室',(98,69,4.8),(6,.88,.82),'Elm',fg='Rock')
    add('25','侍者长榻','侍者歇处',(78,123,4.8),(5,1.6,.55),'Elm',fg='Rock')
    add('27','静修石床','静思窟',(107,89,4.8),(2.2,4,.52),'BareStone',fg='Rock')
    add('30','茶药灶','茶药窟',(107,105,4.8),(1.5,3,1.2),'Soapstone',fg='Rock')
    for j in range(4):
        add(f'31-{j+1}','主梁','大愿殿',([69,76,84,92][j],96,12),(.82,31.2,1.25),'WornOak','两端嵌岩','Hall_Roof','SeeThrough')
    return a

def verify_cuiyun_geometry():
    objects=build_cuiyun_objects()
    bounds={n:b for n,b,_ in ROOMS}
    bounds.update({'西坪':(32,76,60,116),'西坡':(26.88,93.5,32,98.5),'大愿殿':HALL})
    for n,b,direction in ROOMS:
        bounds[n]=(b[0]+.65,b[1]+.65,b[2]-.65,b[3]-.65)
    for i,o in enumerate(objects):
        w,d,h=[t/1000 for t in o['size_mm']]
        x,y,z=o['world_m']
        l,t,r,b=bounds[o['zone']]
        assert x-w/2>=l-1e-6 and y-d/2>=t-1e-6 and x+w/2<=r+1e-6 and y+d/2<=b+1e-6,o
        for p in objects[:i]:
            u,v,q=p['world_m']
            a,c,e=[t/1000 for t in p['size_mm']]
            assert (abs(u-x)>=(a+w)/2-1e-6 or abs(v-y)>=(c+d)/2-1e-6 or
                    z>=q+e-1e-6 or q>=z+h-1e-6), (o['id'],p['id'])
    for name,x in DOORS_X.items():
        north=name in ['善缘簿室','写经石室']
        for o in objects:
            ox,oy,oz=o['world_m']
            if o['zone']!='大愿殿' or oz>=11.4:continue
            if (north and oy<=83) or (not north and oy>=109):
                assert abs(x-ox)>=(3.6+o['size_mm'][0]/1000)/2,(name,o)
    assert HALL[2]-HALL[0]==40 and HALL[3]-HALL[1]==36
    assert abs(16*.15-2.4)<1e-9 and abs(16*.32-5.12)<1e-9
    assert 4.8+5.8<12 and 4.8+.38+1.65<12
    # 取主位北缘至北榻南缘、南缘至南榻北缘、主位与经案之间三处逐段比较。
    g={q['id']:q for q in objects}
    def gap(l,r,axis):
        a,b=g['CY-'+l],g['CY-'+r]
        return round(abs(b['world_m'][axis]-a['world_m'][axis])-(a['size_mm'][axis]+b['size_mm'][axis])/2000,3)
    gaps=[gap('12B','11',0),gap('11','10',0),gap('10','17-10',1),gap('10B','17-05',1)]
    assert min(gaps)>2.2
    return dict(count=len(objects),clearances_m=gaps,seat_head_m=1.4,screen_cut_z_m=11.4)

def cliff(p):
    p.box(CY,'url(#basalt)',WALL)
    p.poly([(32,76),(35,79),(37,74),(46,77),(52,73),(55,77),(60,73),(60,118),(56,122),(46,117),(40,119),(32,116)],FLOOR,SOFT)
    p.box((32,76,54.88,116),'#e6dac0','none')
    for j in range(9):
        y=77+j*4.6
        if 93<y<100:continue
        p.line(32,y,28+(j%3),y+2,STONE,2)
    for j in range(11):
        y=67+j*5.2
        p.poly([(110.2,y),(111+j%3*.4,y-2),(112,y+3),(110.5,y+6)],STONE,WALL,.8)
    p.box((58,76,100,116),'#e4d6b9',WALL)
    p.box((60,78,100,114),FLOOR,'none')
    for n,b,door in ROOMS:
        p.room(b,door,3.6,.65,'#e7e0cf',door_x=DOORS_X.get(n))
        if n in DOORS_X:
            y=77 if b[1]<78 else 115
            p.rec(DOORS_X[n],y,3.6,2,FLOOR,'none')
    p.stair((54.88,90,60,102),16,'x')
    p.stair((26.88,93.5,32,98.5),16,'x')
    p.line(32,76,32,93.5,WALL,3)
    p.line(32,98.5,32,116,WALL,3)

def plan_hall(p,details=True):
    for x in [62,69,76,84,92,98]:
        p.line(x,78,x,114,'#bcaa8b',.9,'6 5')
    for y in (81,85,96,107,111):
        p.line(60,y,100,y,'#bcaa8b',.9,'6 5')
    p.box((99.35,78,100,114),'url(#basalt)',WALL)
    for y in (89.5,105):p.rec(99.6,y,1,3.6,FLOOR,'none')
    p.line(60,78,100,78,WALL,.6*p.k)
    p.line(60,114,100,114,WALL,.6*p.k)
    for y in (78,114):
        for x in (73.5,95) if y==78 else (78.5,95):
            p.line(x-1.8,y,x+1.8,y,FLOOR,.65*p.k)
    for o in build_cuiyun_objects():
        x,y,z=o['world_m']
        lab=o['id'][3:]
        if o['zone']!='大愿殿' or lab.startswith('31'):continue
        if lab.startswith('P'):
            p.obj(o,STONE)
            p.dot(x,y,.36,RUST,INK,1)
        elif lab.startswith('15'):
            p.dot(x,y,.33,AMBER,GOLD)
        elif lab.startswith('17'):
            p.obj(o,'#b1a790')
            p.line(x-1,y-.35,x+1,y-.35,WHITE,1)
        elif lab=='10':
            p.obj(o,AMBER,GOLD,2)
            p.dot(x,y,1.4,'#edc675',GOLD,1.4)
            p.dot(x,y,.73,'#9d452d',GOLD)
        elif lab=='12A':
            p.s.ellipse(*p.p(x,y),.75*p.k,1.21*p.k,INDIGO,INK,1.2)
            p.dot(x-.43,y-.65,.42,TEAL,AMBER,1.1)
        else:p.obj(o,WOOD if lab=='11' else STONE)
    if details:
        p.arrow([(60,96),(69,96),(75.8,96)],TEAL,2,'6 4')
        p.tag(69,94.5,'正对宽阶  12 m',15,TEAL)
        p.tag(73,89,'十王来谒  ·  北席五榻',15,SOFT)
        p.tag(73,103,'南席五榻  ·  留出中庭',15,SOFT)
        for x,y,l,u in [(81,94.5,'谛听伏台',90.6),(86,93.9,'经案',88.7),(91,98.5,'地藏王菩萨',102.5)]:
            p.line(x,y,x,u,SOFT)
            p.tag(x,u,l,15,RUST)
        p.tag(95,91.8,'锡杖',14,SOFT)
        p.tag(81,99.8,'净 3.55',14,TEAL)
        p.tag(88.1,99.8,'净 2.55',14,TEAL)

def build_ym_a01():
    s=Sheet(5,'YM-A01','翠云宫  /  临谷石坪与岩居','西临望乡台    ·    东入崖腹    /    北 ↑    ·    m',1760,1390)
    s.panel(32,108,1085,828,'一   行宫总平','1 m = 10.5 px    /    褐色为石坪，斜纹为实岩')
    p=Plan(s,135,226,10.5,32,64)
    p.grid(32,64,112,128,8)
    cliff(p)
    plan_hall(p,False)
    for o in build_cuiyun_objects():
        if o['zone'] not in ('大愿殿','西坡') and o['id']!='CY-07':
            p.obj(o,AMBER if o['id']=='CY-05' else WOOD)
    p.arrow([(25,96),(43,96),(54,96),(64,96),(75,96)],RUST,2,'7 4')
    p.tag(44,92,'临谷石坪  +2.40',18,TEAL)
    p.tag(43.5,100,'由望乡台东坡入',15,SOFT)
    p.tag(46,81,'宝鼎',15,RUST)
    p.tag(56.8,87,'十六级',14)
    for n,(x,y,u,v),_ in ROOMS:
        if n in ('静思窟','茶药窟'):p.tag(105,(y+v)/2-3,n,15)
        else:p.tag((x+u)/2,y+6.6 if y<76 else y+3.1,n,15)
    p.tag(80,90,'大愿殿  40 × 36',19,TEAL)
    p.tag(80,102,'殿坪  +4.80',16,SOFT)
    p.tag(43,110,'临崖止步',14,RUST)
    s.dim(*p.p(32,130.5),*p.p(112,130.5),'80 m  /  X 32–112')
    s.dim(*p.p(118,64),*p.p(118,128),'64 m')
    s.bar(155,176,10.5,10)
    s.panel(1135,108,592,828,'二   从望乡台入石坪','不设过境车道')
    s.table(1154,171,[164,148,136,98],['部位','X','Y','基面'],[
        ('西坡梯','26.88–32','93.5–98.5','0'),
        ('临谷石坪','32–54.88','76–116','+2.4'),
        ('宽阶','54.88–60','90–102','+2.4'),
        ('大愿殿','60–100','78–114','+4.8'),
        ('善缘簿室','62–85','66–76','+4.8'),
        ('写经石室','88–108','66–76','+4.8'),
        ('静思窟','100–110','82–97','+4.8'),
        ('茶药窟','100–110','100–110','+4.8'),
        ('侍者歇处','69–88','116–126','+4.8'),
        ('藏经窟','88.8–105.2','116–126','+4.8')],35,16)
    s.lines(1157,593,[('住处与来谒分开',TEAL),'谷风自西入。近崖只留一尊铜鼎，绕开来路。',
                     '宽阶正对经案。谛听伏在明处，主位退入岩阴。','北去校簿，南入藏经窟。静思与茶药在案后。',
                     '',('施工截面  A—A   /   Y = 96',TEAL),'西坡梯与殿前宽阶各升 2.40，踏面均为 0.32。',
                     '石坪宽 22.88，崖下石纹与阶侧同一收边。','崖顶以 +26.40 收头，脊外不再接路。',
                     '软雾只在西崖下回旋。殿内借岩壁反光。'],32,17)
    s.panel(32,953,1695,365,'三   A—A 西东剖面','横纵等尺  1 m = 10 px    /    标高为世界 Z')
    q=Plan(s,83,1281,10,24,0)
    # 剖面用负Z投影，向上为正标高。
    q.poly([(24,0),(26.88,0),(32,-2.4),(54.88,-2.4),(60,-4.8),(110,-4.8),(112,1),(24,1)],'url(#basalt)',WALL)
    q.poly([(58,-18),(65,-23),(78,-26.4),(94,-25),(111,-26.4),(112,-12),(112,1),(110,-4.8),(110,-10),(100,-10),(100,-14),(96,-19),(85,-22.8),(76,-22.1),(65,-18),(58,-16)],'url(#basalt)',WALL)
    for x,z in [(26.88,0),(54.88,2.4)]:
        pts=[(x,-z)]
        for j in range(16):pts.extend([(x+.32*j,-z-.15*(j+1)),(x+.32*(j+1),-z-.15*(j+1))])
        q.pl(pts,GOLD,1.6)
    for x in (69,76,84,92):q.rec(x,-12.625,.82,1.25,WOOD)
    q.box((89.1,-10.6,92.9,-4.8),AMBER,GOLD)
    q.box((85.45,-5.72,86.55,-4.8),RUST)
    q.box((80.1,-6.83,81.9,-4.8),INDIGO)
    q.tag(42,-4.9,'石坪 +2.40')
    q.tag(69,-7.1,'岩居 +4.80')
    q.tag(85,-16,'岩顶 +22.80')
    q.box((100,-10,100.65,-4.8),WALL)
    q.tag(105,-7.6,'静思窟',14)
    s.lines(1060,1047,[('大愿殿  /  取光与承托',TEAL),'岩壳在西唇压低，进殿后抬至 18 m。四道木梁嵌在两帮。',
        '梁下净 7.20，背光最高 +10.60。切顶面定在 +11.40。','案后窟口离开主位。东壁保留岩层，剖切至实面。',
        '',('相机与光照',TEAL),'先淡出近侧岩檐，再淡出梁和穹顶。保留侧光阴影。','伏台到案边 3.55，案后至须弥座 2.55。平面详见 A02。'],32,16)
    s.finish()


def build_ym_a02():
    s=Sheet(6,'YM-A02','大愿殿  /  经案、主位与十王来谒','翠云宫岩居   ·   北 ↑   /   平面单位 m，构件单位 mm',1810,1510)
    s.panel(32,108,958,892,'一   大愿殿揭顶平面','1 m = 19 px   /   西开东深')
    p=Plan(s,151,222,19,60,78)
    p.box(HALL,FLOOR,WALL)
    p.box((98,78,100,114),'#ddceb0','none')
    plan_hall(p)
    p.stair((54.88,90,60,102),16,'x')
    for j,x in enumerate([62,69,76,84,92,98]):
        p.pin(x,76,j+1)
    for y,n in [(81,'甲'),(111,'乙')]:p.pin(58.5,y,n)
    s.dim(*p.p(60,116.5),*p.p(100,116.5),'40  /  X 60–100')
    s.dim(*p.p(102,78),*p.p(102,114),'36')
    s.bar(78,967,19,5)
    s.text(302,978,'北接善缘簿室、写经石室。东入静思窟与茶药窟。',16,SOFT,'start')
    s.panel(1008,108,768,425,'二   西面望入岩口','顺 +X 看，左北右南    /    等尺 16 px/m')
    q=Plan(s,1082,484,16,76,0)
    q.poly([(74,1),(74,-10),(78,-12),(82,-16),(89,-18),(102,-17),(111,-14),(118,-10),(118,1)],'url(#basalt)',WALL)
    q.poly([(78,0),(78,-8),(81,-9.4),(88,-10.8),(96,-11.7714),(107,-10.5),(114,-8),(114,0)],DEEPW,INK)
    for y in [81,111]:
        q.rec(y,-3.6,.72,7.2,WOOD,INK)
        q.rec(y,-.2,1.2,.4,STONE)
        q.rec(y,-6.9,1.6,.6,WOOD)
    q.rec(96,-7.825,31.2,1.25,WOOD)
    q.rec(96,-.9,4.6,1.8,GOLD)
    q.s.ellipse(*q.p(96,-3.5),30,36,AMBER,GOLD)
    q.rec(96,-.46,3.8,.92,RUST)
    q.rec(96,-.19,2.8,.38,STONE)
    q.s.ellipse(*q.p(96,-1.2),21,13,INDIGO,AMBER,1.5)
    for y in [85,107]:
        q.rec(y,-.36,1.7,.72,STONE)
        q.dot(y,-1.65,.42,AMBER)
    q.line(76,0,116,0,WALL,3)
    q.tag(96,-10.15,'崖檐下见主位',17,WHITE,True,None)
    s.panel(1008,548,768,452,'三   向北看横剖  /  Y = 96','世界标高   ·   横纵等尺 15 px/m')
    q=Plan(s,1060,932,15,58,0)
    q.poly([(58,-13.2),(65,-18.2),(78,-21.6),(94,-20.2),(103,-20.94),(103,-5.2),(100,-5.2),(100,-9.2),(96,-14.2),(85,-18),(76,-17.3),(65,-13.2),(58,-11.2)],'url(#basalt)',WALL)
    q.box((100,-5.2,100.65,0),WALL)
    q.box((58,0,103,1.4),STONE,WALL)
    for x in [69,76,84,92]:
        q.rec(x,-7.825,.82,1.25,WOOD,INK)
    q.line(58,-6.6,100,-6.6,RUST,1.7,'7 5')
    q.tag(71,-5.3,'切顶 +11.40',16,RUST)
    q.tag(83,-14,'岩顶 +22.80',16)
    q.tag(68,-1.5,'殿坪 +4.80',15,TEAL)
    q.rec(91,-.9,3.8,1.8,GOLD)
    q.rec(91,-3.8,2.8,4,AMBER,GOLD)
    q.rec(86,-.46,1.1,.92,RUST)
    q.rec(81,-.19,1.8,.38,STONE)
    q.s.ellipse(*q.p(81,-1.18),12,12,INDIGO)
    q.tag(93,-9.8,'梁底 +12.00',14)
    s.panel(32,1017,1744,415,'四   过审造型外廓与基座','正投影控制尺寸   /   物件明细与实例坐标见清册')
    for j,(cx,n,info) in enumerate([(251,'CY-10   地藏王菩萨','连座与背光  3800 × 4600 × 5800'),
                                 (691,'CY-12A / B   谛听与伏台','伏台  1800 × 2800 × 380'),
                                 (1121,'CY-11   经案','漆木  1100 × 3800 × 920'),
                                 (1554,'CY-05   三足铸铜宝鼎','连石座  2400 × 2400 × 2450')]):
        if j:s.line(cx-215,1085,cx-215,1412,HAIR)
        s.text(cx,1098,n,18,TEAL,bold=True)
        s.line(cx-155,1350,cx+155,1350,SOFT,1.7)
        s.text(cx,1395,info,15,SOFT)
    s.ellipse(251,1226,76,91,'#f5ddad',GOLD,2)
    s.rect(159,1278,184,72,AMBER,GOLD,2)
    s.rect(195,1244,112,34,GOLD)
    s.poly([(208,1243),(223,1183),(251,1142),(279,1183),(294,1243)],RUST,GOLD)
    s.dim(365,1118,365,1350,'5800')
    s.rect(565,1315.8,252,34.2,STONE,INK,2)
    s.ellipse(692,1256,110,56,INDIGO,TEAL,2)
    s.ellipse(614,1226,44,38,TEAL,INK,1.5)
    s.poly([(585,1202),(599,1167.3),(604,1207)],GOLD)
    s.text(694,1144,'角色  1700 × 2650 × 1650',14,SOFT)
    s.rect(969,1276.4,304,12,RUST,INK,2)
    for u in (991,1231):
        s.rect(u,1288.4,18,61.6,WOOD,INK)
    s.rect(1041,1243,120,33.4,AMBER,GOLD,1.2)
    s.text(1121,1188,'经函另置，案前不摆供器',15,SOFT)
    s.rect(1458,1326,192,24,STONE,INK)
    for x in (1504,1582):s.rect(x,1287,22,39,WOOD,INK)
    s.ellipse(1554,1244,64,53,'#a17b4a',INK,2)
    s.rect(1490,1191,128,10,AMBER,INK)
    for x in (1498,1590):s.rect(x,1154,20,37,GOLD,INK)
    s.finish()

if __name__=='__main__':
    from 幽冥施工校验 import main
    main()
