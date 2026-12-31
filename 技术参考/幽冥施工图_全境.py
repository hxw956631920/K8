"""由同一放样母表画区域、总控和相邻门户。线宽表示实体净宽时用世界米，文字和图例用纸面像素。"""
from math import atan2, sqrt
from 幽冥放样 import *
from 幽冥图例 import *
from 幽冥施工图_十八层地狱 import draw_spiral

def trace(p,poses,body,tint=TEAL,stride=15):
    """按各采样姿态的外侧边界画扫掠带，另画若干完整朝向与前轴。"""
    from 幽冥施工校验 import hull
    b,f0,h=body[:3]
    hs=[hull(q,b,f0,h) for q in poses]
    # 四边逐帧并集。透明度仅赋给整个组，避免帧间重复叠色。
    p.s.s.append('<g opacity=".26">')
    for a in hs[::max(1,stride//4)]+hs[-1:]:p.poly(a,tint)
    p.s.s.append('</g>')
    for a in hs[::stride*8]+hs[-1:]:p.poly(a,'none',tint,.85)
    p.pl([q[:2] for q in poses[::stride]]+[poses[-1][:2]],tint,1.6,'6 3')

def building(p,i,labels=True):
    code,king,x,y,w,d,h,bw,bd,face,prop,feel,temp=HALLS[i-1]
    # 各堂开敞的外坪只画铺地。踏步均向坪内收，不以小墙围地。
    p.rec(x,y,w,d,'#e8e0cd','none')
    l,t,r,b=hall_box(i)
    cx,cy=hall_center(i)
    p.room((l,t,r,b),('东西' if i==6 else face) if i!=10 else '南北',3.2 if i!=10 else 4,.45)
    if i<10:
        if face=='东':p.stair((r,cy-1.6,r+1.28,cy+1.6),4,'x')
        elif face=='南':p.stair((cx-1.6,b,cx+1.6,b+1.28),4)
        else:p.stair((cx-1.6,t-1.28,cx+1.6,t),4)
    for j,o in enumerate(hall_furniture(i)):p.obj(o,[RUST,WOOD,'#859c94',WOOD,AMBER][j],SOFT,.7)
    if labels:
        if i in [1,2,4,6,8]:
            p.tag(cx+2,cy,f'{i}  {king}',14,INK)
        elif i==10:
            p.tag(0,195,'十殿  转轮王',14,INK)
        else:p.pin(cx,cy,i,TEAL,10)
def assembly(p,detail=False):
    p.rec(0,-1,40,26,'#d7c7a5',SOFT)
    p.room((-17,-11,17,9),'北南',6,.6,'#fae6c6',WALL)
    p.stair((-4,-17.84,4,-14),12)
    p.stair((-4,12,4,15.84),12)
    for i in [-15,-11,-7,-3.6,3.6,7,11,15]:
        for j in [-10,8]:p.dot(i,j,.37,RUST,INK,.7)
    for x in (-15,-11,11,15):
        for y in (-4,2):p.dot(x,y,.37,RUST,INK,.7)
    for o in field_items():
        if o['zone']!='森罗总殿':continue
        p.obj(o,AMBER if '-L' in o['id'] else WOOD,SOFT,.7)
    p.arrow([(0,-18),(0,16)],TEAL,2,'5 4')
    if detail:
        p.tag(-8,-12.5,'前门  净 6',15,RUST)
        p.tag(8,10.5,'后门  净 6',15,RUST)
    else:
        p.tag(0,-1,'森罗总殿',16,RUST)
def citywall(p):
    for b in [(-76,-74,-2.95,-70),(2.95,-74,76,-70),(-76,52,-2.95,56),(2.95,52,76,56),
              (-76,-70,-72,-26.55),(-76,-21.45,-72,36.05),(-76,39.95,-72,52),
              (72,-70,76,-26.55),(72,-21.45,76,52)]:
        p.box(b,'url(#basalt)',INK,1.5)
    for x in [-72,72]:
        for y in [-70,52]:p.rec(x,y,7.5,7.5,WOOD,INK,1.6)
    for n,x,y,w,gap,h in GATES:
        for a in (-1,1):
            if not x:p.rec(x+a*(gap+.25)/2,y, .25,w/2,RUST,RUST,1)
            else:p.rec(x,y+a*(gap+.25)/2,w/2,.25,RUST,RUST,1)
def difu(s,paths):
    from 幽冥施工校验 import SHAPES
    p=Plan(s,1316,260,7.1,0,-74)
    p.grid(-80,-80,80,60,20,False)
    for x in range(-80,81,20):
        if x:p.tag(x,-82,x,12,SOFT,False)
    for y in range(-80,61,20):
        if y not in (-20,40,60):p.tag(-91,y,y,12,SOFT,False)
    p.box((-72,-70,72,52),'#edeedf','none')
    p.box((-88,-28,88,-20),ROAD,GOLD,1)
    p.box((-5,-69,5,-24),ROAD,GOLD,.8)
    p.box((-2.95,-83,2.95,-68),ROAD,'none')
    p.road([(0,-21),(0,63)],6)
    p.road([(-88,38),(-67,38),(-67,32),(-24,32)],3.3)
    for x in (-24,24):p.road([(x,-65),(x,50)],4.8)
    p.road([(-24,50),(24,50)],4)
    p.road([(24,32),(66,32)],3)
    for i in range(1,10):building(p,i)
    p.stair((-60.28,39.15,-59,42.35),4,'x')
    for o in field_items():
        if o['id'] in ['DF-01-M','DF-01-B']:p.obj(o,'#cab38d')
    p.tag(-59,-53,'镜',14,RUST)
    p.tag(-53,-37,'补经所',14)
    p.tag(-37,-37,'候审',14,SOFT)
    p.room((34,-61,59,-49),'南',4,.55,MIST)
    p.room((31,-45,44,-34),'东',3.5,.55,MIST)
    p.road([(51,-24),(57,-28),(57,-34)],6)
    p.room((51,-45,63,-34),'南',4.6,.55,MIST)
    p.tag(46,-55,'阴差公廨  /  点卯',14)
    p.tag(37.5,-39.5,'枷库',14)
    p.tag(57,-42,'车棚',14)
    # 东厢朝西开门，留中央送卷廊。
    p.rec(46,-1,36,30,'#e8e0cd','none')
    p.room((31,-15,62,-2),'西',3.2,.5)
    p.room((31,0,62,13),'西',3.2,.5)
    p.room((50,.5,61.5,12.5),'西',2,.55,'#bec6b8')
    for o in field_items():
        if o['zone']=='判官司':p.obj(o,WOOD)
    for y in (-8.5,6.5):p.stair((29.72,y-1.6,31,y+1.6),4,'x')
    p.tag(51,-4.25,'生死簿司房',13)
    p.tag(55.7,6.5,'寄库',14)
    p.tag(40,10.4,'勘合厅',13)
    p.tag(45,-18.2,'判官司  +0.60',14,TEAL)
    assembly(p)
    citywall(p)
    for k in ('A1','A2'):
        # 只绘本图窗内的姿态，北段在关楼分图中接续。
        seq=[q for q in paths[k] if q[1]>=-81 and q[0]>=-86]
        trace(p,seq,SHAPES['cart'],TEAL,14)
    trace(p,paths['A3'],SHAPES['cart'],RUST,14)
    p.tag(65,-35,'A3',14,RUST)
    for x,y,txt in [(12,-78,'北正门  幽冥界'),(12,59,'南正门'),(-65,-29.6,'西交割门'),(65,-29.6,'东发配门'),(-64,44,'西南侧门')]:
        p.tag(x,y,txt,15,RUST)
    p.tag(0,-59,'北入  A1',15,TEAL)
    p.tag(41,-26.6,'8 m  发配大道',14,TEAL)
    p.tag(-42,-26.6,'A2  西来',14,TEAL)
    p.tag(0,30,'前后通门',17,TEAL)
    p.tag(0,37,'通望乡台',15,SOFT)
    s.dim(*p.p(-76,66),*p.p(76,66),'152  /  X −76 至 +76')
    s.dim(*p.p(88, -74),*p.p(88,56),'130',14)
    s.bar(680,1200,7.1,10)

def north(s,paths):
    from 幽冥施工校验 import SHAPES
    p=Plan(s,324,201,7,0,-228)
    p.box((-36,-231,36,-220),'url(#basalt)',WALL)
    p.road([(0,-228),(0,-205)],6)
    p.stair((-3,-226,3,-219.6),20)
    p.stair((-3,-216.4,3,-210),20)
    p.tag(0,-229,'P1   酆都东关  +18',15,INK,True,WHITE)
    p.tag(17,-215,'下四十级',15)
    p.rec(0,-200,48,12,'#e3e6d7',SOFT)
    for x,l in [(-14,'无常班值房'),(14,'关兵验引房')]:
        p.room(area((x,-200),18,10),'东' if x<0 else '西',3.2,.65)
        p.tag(x,-200,l,15)
    p.room((-5,-205,5,-195),'北南',6,.8,'#e2c495')
    p.tag(0,-207.5,'验引楼  +12',15,RUST)
    p.stair((-3,-193.6,3,-189.52),12)
    p.box((-24,-189.52,24,-182),FLOOR,SOFT)
    p.rec(-15,-186,5.4,4,'url(#iron)',INK,1)
    p.rec(12,-185,.36,.36,WALL)
    p.tag(-15,-192,'逃魂羁押笼',15)
    p.tag(12,-192,'交押拴桩',15)
    p.box((-3,-195,3,-193.6),FLOOR,'none')
    p.tag(-12,-179,'收魂坪  +10',15,TEAL)
    p.box((-5,-182,5,-119),ROAD,GOLD,1)
    p.road([(-35,-132),(35,-132)],5.4)
    p.room((-16,-142.5,-6,-135.5),'东南',3,.4)
    for o in field_items():
        if o['zone']=='驿亭':p.obj(o,WOOD)
    p.tag(-17,-146,'交割驿亭',16,RUST)
    p.tag(-23,-128,'西赴罗酆',15)
    p.tag(23,-128,'东向蒿里',15)
    p.tag(13,-136.8,'三岔  +5.40',15,TEAL)
    p.tag(13,-163,'黄泉路宽 10',15,TEAL)
    p.tag(14,-121,'南入地府',15,RUST)
    trace(p,[q for q in paths['A1'] if q[1]<-122],SHAPES['cart'],TEAL,18)
    s.bar(74,805,7)
    s.lines(70,998,['关楼中洞净宽 6。坪西暂押，坪东交缰。','驿亭在岔口西北，值吏只用一张交割长案。'],31,16)


def build_city(paths):
    s=Sheet(3,'YM-C01','鬼门关与地府城郭  /  五门、十王分署','北 ↑    ·    +X 东    /    标高与平面 m    ·    灯温 K',2030,2030)
    s.panel(32,108,580,958,'一   北崖关楼与交割驿亭','1 m = 7 px')
    north(s,paths)
    s.panel(629,108,1368,1180,'二   地府揭顶平面  /  殿号见下表','1 m = 7.1 px   ·   青带为车体扫掠，点线为中线')
    difu(s,paths)
    s.text(673,1269,'囚车 4.8 × 2.4，转弯 R8。A1、A2 扣开扇后距门 1.35，保守余 1.316。赭色 A3 驶入车棚，东柱前余 0.898。',16,SOFT,'start')
    s.panel(32,1084,580,562,'三   收押与交割','构件独立放样')
    s.text(166,1168,'羁押笼  /  东立面',16,TEAL,bold=True)
    x,y=66,1203
    s.rect(x,y,200,165,'#dcd1b5',WALL,3)
    for j in range(23):
        xx=x+12+j*8
        s.line(xx,y+10,xx,y+155,WALL,2)
    for xx in (x,x+188):s.rect(xx,y,12,165,WOOD,INK)
    for yy in (y,y+146):s.rect(x,yy,200,15,WOOD,INK)
    s.rect(128,1238,76,127,'none',INK,5)
    s.rect(195,1291,24,6,RUST,INK)
    s.dim(x,y+190,x+200,y+190,'4.00')
    s.text(438,1168,'驿亭  /  西北角平面',16,TEAL,bold=True)
    p=Plan(s,441,1290,25,-11,-139)
    p.room((-16,-142.5,-6,-135.5),'东南',3,.4)
    for o in field_items():
        if o['zone']=='驿亭':p.obj(o,WOOD)
    p.tag(-11,-140.35,'封套格',13)
    p.tag(-8.15,-140.35,'长凳',13)
    p.tag(-11.5,-138.5,'交割案',14)
    p.arrow([(-6,-139),(-9,-139),(-9,-136.7),(-10.5,-135.3)],TEAL,1.5,'4 3',7)
    s.lines(57,1444,[('GM-04  /  5.4 × 4 × 3.3',RUST),'榫接木框，四角铁箍，栅顶封网，东门净 1.3 × 2.3。',
        '栅径 40 mm，中距 160 mm。门闩从外侧横插。','亭内东收路引，西案勾对，转身入北格，南面交班。','大队沿亭外十米主道南行，亭下只容值吏与递牒人。'],37,16)
    s.panel(32,1664,580,286,'四   门扇开启至 90°','各侧扣 0.25')
    s.table(50,1726,[184,113,116,129],['洞口','结构宽','净宽','净高'],[
        ['南北正门','6.40','5.90','5.60'],['东西交割与发配','5.60','5.10','5.20'],['西南侧门','4.40','3.90','4.60']],39,16)
    s.text(50,1917,'墙厚 4，高 8.5。署前只做台阶和排水石槽。',15,SOFT,'start')
    s.panel(629,1306,1368,644,'五   同署异案  /  阎王座、公案、证物与灯位','十殿位于南岸，编号与本表相同')
    s.table(650,1370,[74,125,155,77,242,100,545],['殿','殿主','堂身','入面','陈设重点','灯温','由职司推陈设'],[
        [f'{i:02}',a[1],f'{a[7]} × {a[8]}',a[9],a[10],str(a[12]),a[11]] for i,a in enumerate(HALLS,1)],40,16,(1,5,10))
    s.lines(656,1846,[('会审堂  +1.80   /   南北两面各 12 级入堂，中缝净 6，两翼各五案。正门进光，后门见天。',TEAL),
        '分署  +0.60   /   抬高的署坪收进四级，面向公街。一殿西北置孽镜，六殿向西留侧口。十殿在南岸抬高 1.2。',
        '司房与寄库分门朝西。案灯落在纸面，窗侧补面光。总殿切顶 +6.80，梁影保留。'],34,16)
    s.finish()


def draw_river(p,fine=False):
    zoom=fine and p.k>6
    channel=[(-65,153),(65,153)] if zoom else [(-140,153),(104,153)] if fine else RIVER
    p.pl(channel,BLOOD,p.k*26+1.5)
    p.pl(channel,'#aa3c39',p.k*24)
    for y in (144,150,156,162):
        for x in (range(-70,65,18) if zoom else range(-144,107,18) if fine else range(-200,132,18)):
            if -36<x<36:continue
            p.line(x,y,x+9,y-.3,'#d36850',1.4)
    for x in ((-42,42) if zoom else (-121,-76,73) if fine else (-121,-76,73,124)):
        p.arrow([(x-12,153),(x+10,153)],'#ffddb0',2.3)
    p.box((-31,140,-25,166),'#cf7556','#f2ab7a',1)
    for j in range(14):p.dot(-30+(j*3%5),141+1.8*j,.38,'#f6b88b')
    p.s.ellipse(*p.p(28,153),5*p.k,13*p.k,'#551b26','#73212b',2)
    for j in range(3):
        p.s.ellipse(*p.p(28,153),(4-j)*p.k,(11-j*3)*p.k,'none','#9b3132',1.2)
    p.rec(0,153,3.6,26,'#d8caba',WALL,1.5)
    for x in (-1.4,1.4):p.line(x,140,x,166,WALL,.9)
    for j in range(1,25):p.line(-1.35,140+j*26/25,1.35,140+j*26/25,STONE,.6)
    if fine:
        p.stair((-31,130.4,-25,140),30)
        p.stair((-31,166,-25,175.6),30)
        p.stair((25,131.04,31,140),28)
        p.stair((25,166,31,174.96),28)
        for x,y in CLOTH:
            for j in range(20):
                cx=x-5.25+(j%5)*2.4
                cy=y-1.8+j//5*1.15
                p.poly([(cx,cy),(cx+.8,cy-.4),(cx+2,cy-.15),(cx+1.7,cy+.65),(cx+.4,cy+.7)],
                       [INDIGO,WOOD,STONE,'#794342'][j%4],WALL,.45)
        for x in (-28,28):
            p.arrow([(x,139),(x,166)],WHITE,1.6,'3 4',7)
    p.s.ellipse(*p.p(-6,176),7*p.k,5*p.k,'#758d74',INK,1.1,'opacity=".44"')
    p.dot(-6,176,.9,'#5c4029',INK,.8)
    for end in [(-10,172),(-7,180),(-1,173),(0,176)]:p.line(-6,176,*end,'#65432b',1.6)
    for x in (-3.6,-8.4):p.dot(x,174,.55,AMBER,INK)
def draw_wangsi(p):
    p.box((-142,54,-82,104),'#e9dbc8','none')
    for pts in [[(-142,60),(-142,54),(-125,54)],[(-121,54),(-82,54),(-82,77)],
                [(-82,81),(-82,96)],[(-82,99),(-82,104),(-110,104)],
                [(-114,104),(-141,104),(-141,83)],[(-142,79),(-142,65)]]:
        p.pl(pts,WALL,1.5*p.k)
    for x,y in [(-124,54),(-82,97),(-142,81),(-142,62)]:
        for i in range(4):p.rec(x+i%2*.9,y+i//2,.8,.85,STONE,SOFT,.6)
    p.road([(-82,79),(-125,79)],4)
    p.road([(-112,70),(-112,96)],4)
    p.stair((-114,96,-110,102.4),20)
    p.rec(-112,104,4,3.2,STONE)
    for o in field_items():
        if o['zone']!='枉死城':continue
        x,y,_=o['world_m']
        w,d,_=o['size_mm']
        if '棚' in o['name']:p.obj(o,WOOD)
        else:p.room(area((x,y),w/1000,d/1000),'南' if y<72 else '东' if y==79 else '北',3,.7,'#d6c4ab')
    p.tag(-112,64,'残宅里巷',14)
    p.tag(-130,92,'哭祠',14,RUST)
    p.tag(-132,79,'旧厅',13)
    p.tag(-99,84,'鬼市',13,SOFT)
    p.tag(-112,50,'枉死城  −1.50',16,RUST)
def ridge(p):
    p.box((-140,106,-64,130),'url(#mud)',MUD,2,7)
    p.poly(ROCK,'url(#basalt)',WALL,1.5)
    for i in range(19):
        x=-148+i*4.7
        p.poly([(x,135),(x+.7,130+i%3),(x+4.4,130),(x+5,137),(x+2,140),(x+.4,139)],
               ['#454c4e','#646c67','#343b42'][i%3],INK,.7)
    p.tag(-102,115,'血污池   −6.00',17,WHITE,True,None)
    p.tag(-102,123.5,'暗紫泥沼  ·  玄黑血痂',14,'#f0d2ce',False,None)
    p.tag(-102,135,'崩落玄武岩脊  10 m',15,WHITE,True,None)
def rebirth(p,labels=True):
    p.dot(*CENTER,RADIUS,'url(#well)',INK,1.7)
    for r in (35.2,33.5,31.4,28,26.4,23,21.4,18,16):
        p.dot(*CENTER,r,'none','#617572',1.3)
    for i in range(36):
        a=i*pi/18
        p.pl([point(CENTER,31.4,a),point(CENTER,36,a)],STONE,1.3)
    for j,title in enumerate(SPOKES):
        a=radians(j*60-90)
        def rot(u,v):
            return CENTER[0]+cos(a)*u-sin(a)*v,CENTER[1]+sin(a)*u+cos(a)*v
        arc=[rot(sqrt(36**2-(i*.28)**2),i*.28) for i in range(-10,11)]
        p.poly([rot(16,-2.8)]+arc+[rot(16,2.8)],'#b1aaa0',WHITE,1.1)
        for i in range(30):
            t=18+(i//10)*5+i%10*.34
            p.pl([rot(t,-2.8),rot(t,2.8)],INK,.65)
        if labels:
            p.tag(*rot(27,7.7),title,14,WHITE,True,None)
    for j in range(6):
        pts=[]
        for k in range(41):
            t=k/40
            pts.append(point(CENTER,2+13*t,j*pi/3+2.9*t))
        p.pl(pts,AMBER if j%2 else WATER,2.1)
    p.rec(0,280,24,3,AMBER,GOLD,1.4)
    p.dot(0,280,2.1,GOLD,WHITE,1)
def south_block(p):
    p.rec(-58,212,60,56,'#e6d4b1',GOLD,1.2)
    p.room((-84,187,-32,198),'南',4,.55)
    p.room((-84,202,-66,225),'东',4,.55)
    p.room((-47,201,-32,214),'南',4,.55)
    p.room((-80,226,-62,237),'东',3.6,.55)
    p.rec(55,208,54,48,'#d6e2db',TEAL,1.2)
    p.rec(55,206,38,28,FLOOR,GOLD)
    p.rec(55,188,40,8,'#ebdfc8',GOLD)
    for x in [38,46,56,66,72]:
        for y in (193,219):
            p.dot(x,y,.48,RUST)
    p.room((68,204,79,217),'西',3,.55)
    p.road([(-58,198),(-58,240),(0,240),(44,232),(44,205),(52,205),(52,232),(20,239.8),(0,240),(0,244)],3)
    p.road([(-66,213.5),(-58,213.5),(-58,216),(52,216)],3.6)
    p.road([(-62,231.5),(-58,231.5)],3)
    p.road([(-39.5,214),(-39.5,216)],3)
    p.road([(0,178.5),(0,216)],4)
    building(p,10)
    p.stair((-2,180,2,182.56),8)
    p.stair((-2,210,2,212.56),8)
    p.stair((-2,240,2,243.84),12)
    for o in field_items():
        if o['zone']=='转劫所':p.obj(o,WOOD)
        if o['id']=='YW-02':p.obj(o,RUST)
    p.dot(62,205,1.9,WOOD,INK)
    p.dot(62,205,1.1,DEEPW,AMBER)
    p.tag(-58,194,'九柜  ·  八十一籍格',13)
    p.tag(-75,219,'合籍',13)
    p.tag(-39.5,204,'收牒',13)
    p.tag(-71,233,'移交',13)
    p.tag(-58,181,'转劫所',16,RUST)
    p.tag(57,181,'遗忘台',16,RUST)
    p.tag(55,188,'望河雾廊',13,TEAL)
    p.tag(55,199,'孟婆汤亭',15,TEAL)
    p.tag(73.5,211,'药房',13)
    p.tag(0,206.5,'转轮殿',13,SOFT)
    p.tag(-20,220.5,'移牒',13,TEAL)
def south_detail(s):
    p=Plan(s,745,227,4.28,0,40)
    p.grid(-140,40,100,320,20,False)
    p.box((-76,38,76,56),'#eeedde','none')
    p.line(-76,56,-3,56,WALL,13)
    p.line(3,56,76,56,WALL,13)
    p.line(-76,40,-76,56,WALL,13)
    p.road(ROUTES['西南押解'],3.2)
    p.tag(-60,43,'西南侧门',14)
    p.tag(0,48,'地府南正门',16,RUST)
    for t in ['西绕望乡','东绕望乡']:p.road(ROUTES[t],4)
    p.rec(0,85,28,26,'#cbbb99',SOFT)
    for sign in (-1,1):
        p.road(ROUTES[('西' if sign==-1 else '东')+'登台'],3.2,FLOOR)
        for x in (16,20):p.stair((x*sign-1.6,75,x*sign+1.6,95),20)
    for j in range(8):p.dot(*point((0,85),9,pi*j/4),.55,RUST)
    p.tag(0,83,'望乡台',16)
    p.tag(0,89,'+6',14)
    p.box(CY,'url(#basalt)',WALL)
    p.box((32,76,60,116),FLOOR)
    p.box(HALL,'#e9d3ac')
    p.stair((26.88,93.5,32,98.5),16,'x')
    p.stair((54.88,90,60,102),16,'x')
    p.rec(91,96,3.8,4.6,AMBER,GOLD)
    p.tag(72,70,'翠云宫  /  临崖行宫',16,WHITE,True,None)
    p.tag(80,88,'大愿殿',15,RUST)
    p.tag(80,104,'+4.80',14)
    p.tag(44,84,'石坪',14)
    p.tag(44,109,'+2.40',13)
    p.tag(69,122,'背崖止路',14,WHITE,False,None)
    draw_wangsi(p)
    ridge(p)
    p.road([(-28,131),( -28,124),(28,124),(28,131)],3.2)
    p.road([(0,124),(0,140)],3.2)
    p.road([(-28,175.6),(-28,178.5),(28,178.5),(28,174.96)],3)
    p.road([(0,166),(0,178.5)],3)
    draw_river_local(p)
    p.tag(-28,151,'浅滩',15,WHITE,True,BLOOD)
    p.tag(0,151,'奈何桥',15,INK)
    p.tag(28,151,'深渊',15,WHITE,True,BLOOD)
    p.tag(-102,149,'奈何河  ·  腥臭血水东流',16,WHITE,True,None)
    p.tag(85,159,'东入暗渊沉槽',14,WHITE,True,None)
    p.tag(-53,129,'北岸亡者衣物堆',14,RUST)
    p.tag(-11,169,'衣领树',14,RUST)
    p.tag(58,172,'夺衣婆  ·  悬衣翁',14,SOFT)
    south_block(p)
    rebirth(p)
    p.tag(-67,280,'六道轮回',18,TEAL)
    p.tag(-67,287,'渊坛  Ø72',16)
    p.tag(67,277,'立轮 Ø24',15,RUST)
    p.tag(67,284,'轮顶 +16',15,SOFT)
    s.bar(95,1362,4.28,20)
    s.lines(85,1453,['北崖下来的亡魂从台侧绕行。两路过台后会合，桥面与水路分开。','三径都到树下。西院收牒，东亭分汤，南下石阶入渊坛。'],30,16)
def draw_river_local(p):
    draw_river(p,True)

def build_south():
    s=Sheet(4,'YM-C02','望乡台、翠云宫与奈何河  /  南岸轮回','北 ↑    ·    西浅中桥东深    /    m',2100,2120)
    s.panel(32,108,1230,1410,'一   城南揭顶平面','1 m = 4.28 px   /   北起西南侧门，南至轮回渊坛')
    south_detail(s)
    s.panel(1280,108,787,429,'二   城南水界  /  过 X = −112 向东看','横 8 px/m，竖 15 px/m')
    p=Plan(s,1310,219,8,96,0)
    def xy(y,z):return p.p(y,0)[0],219-z*15
    def poly(pts,*args):s.poly([xy(y,z) for y,z in pts],*args)
    poly([(96,-1.5),(102.4,-4.5),(106,-4.5),(109,-9),(127,-9),(130,-1.2),
          (140,-1.2),(142,-10),(164,-10),(166,-1.2),(183,-1.2),(183,-13),(96,-13)],'url(#basalt)',WALL)
    poly([(107,-6),(109,-9),(127,-9),(128.83,-6)],'url(#mud)',MUD)
    poly([(140.98,-5.5),(142,-10),(164,-10),(165.02,-5.5)],'url(#red)',BLOOD)
    for a,b,z in [(106,130,-5),(140,166,-4.5)]:s.line(*xy(a,z),*xy(b,z),RUST,1.7,'5 4')
    s.text(*xy(117,-7.4),'泥面 −6',15,WHITE,bold=True)
    s.text(*xy(153,-7.5),'常水 −5.5',15,WHITE,bold=True)
    s.text(*xy(117,-3.3),'涨限 −5',15,RUST)
    s.text(*xy(153,-3),'汛位 −4.5',15,RUST)
    s.text(*xy(135,1.6),'最低脊顶 −1.2',16,TEAL,bold=True)
    s.dim(*xy(130,-11.8),*xy(140,-11.8),'10 m',14)
    s.lines(1306,448,['两端入母岩各 8。高出池涨限 3.80，高出河汛位 3.30。',
        '虚线为各自的高水控制线。横剖面只验漫顶，泥沼与河流分材质、分体积。'],34,16)
    s.panel(1280,555,787,469,'三   奈何桥与两条水径  /  北向南展开','横向 12 px/m，竖向 13 px/m')
    def pt(y,z):return 1318+12*(y-124),655-13*z
    s.poly([pt(y,z) for y,z in [(140,-5.5),(166,-5.5),(166,-13.5),(140,-13.5)]],'url(#red)')
    s.pl([pt(y,z) for y,z in [(124,-1.2),(140,-1.2),(153,.88),(166,-1.2),(182,-1.2)]],WALL,6)
    for x in (140,166):s.line(*pt(x,-1.2),*pt(x,-13.5),STONE,2)
    s.pl([pt(y,z) for y,z in [(130.4,-1.2),(140,-6),(166,-6),(175.6,-1.2)]],AMBER,3,'7 3')
    s.pl([pt(y,z) for y,z in [(131.04,-1.2),(140,-5.4),(153,-5.5),(166,-5.4),(174.96,-1.2)]],TEAL,2,'4 4')
    s.text(*pt(153,2.65),'桥顶 +0.88',16,TEAL,bold=True)
    s.text(*pt(129,.9),'北岸 −1.20',15)
    s.text(*pt(176,.9),'南岸 −1.20',15)
    s.text(*pt(153,-8.8),'浅床 −6.00   /   水深 0.50',16,WHITE,bold=True)
    s.text(*pt(153,-11.7),'渊底 −13.50   /   水深 8.00',16,WHITE,bold=True)
    s.dim(*pt(140,-16.8),*pt(166,-16.8),'净跨 26')
    s.lines(1307,910,['灰线为石桥，净宽 2.80，两半坡各 16%。黄线是浅床，青虚线是险渡水面。',
                       '浅滩南北各三十级。深渊各二十八级至水边，水下无桥板。','北岸四堆共三百二十件衣物。南岸衣领树下取衣、悬枝称业。'],34,16)
    s.panel(1280,1042,787,476,'四   渊坛展开  /  立轮正投影与对置石道','横纵等尺  9 px/m')
    q=Plan(s,1672,1283,9)
    q.poly([(-36,3),(-31.4,3),(-28,4.6),(-26.4,4.6),(-23,6.2),(-21.4,6.2),(-18,7.8),(-16,7.8),(-16,20),(-36,20)],'url(#basalt)',INK)
    q.poly([(36,3),(31.4,3),(28,4.6),(26.4,4.6),(23,6.2),(21.4,6.2),(18,7.8),(16,7.8),(16,20),(36,20)],'url(#basalt)',INK)
    q.dot(0,-4,12,'url(#well)',GOLD,4)
    for j in range(6):
        a=pi*j/3
        q.pl([point((0,-4),2,a),point((0,-4),11.5,a)],AMBER,2.4)
    q.dot(0,-4,2,AMBER,GOLD)
    q.tag(0,-19,'轮顶 +16.00',16,TEAL)
    q.tag(-25,-2,'坛缘 −3.00',15)
    q.tag(24,-2,'内缘 −7.80',15)
    q.tag(0,14,'轮底 −8.00',15)
    s.text(1672,1490,'外径 72   ·   内渊 Ø32   ·   立轮 Ø24   ·   六条玄岩石道各宽 5.6',16,SOFT)
    s.panel(32,1538,1230,506,'五   树前会合与三径北口','1 m = 7.5 px   /   橙点为在场职役，实圆为树干')
    q=Plan(s,647,1660,7.5,0,132)
    q.road([(-28,175.6),(-28,178.5),(28,178.5),(28,174.96)],3)
    q.road([(0,124),(0,178.5)],2.8)
    q.road([(-28,132),(-28,124),(28,124),(28,132)],3.2)
    draw_river_local(q)
    for x,label in [(-28,'浅滩  6'),(0,'古石奈何桥'),(28,'深渊  10')]:
        q.tag(x,133.5,label,14,INK)
    q.tag(-59,135,'北岸湿衣',15,RUST)
    q.tag(59,135,'北岸湿衣',15,RUST)
    q.tag(-57,153,'奈何河向东',16,WHITE,True,None)
    q.tag(55,157,'腥臭血水',16,WHITE,True,None)
    q.tag(-15,171,'悬衣翁',14)
    q.tag(8,171,'夺衣婆',14)
    q.tag(-14,177,'衣领树',14)
    q.tag(54,177,'树前通往第十殿',15,TEAL)
    q.line(-12,172,-8.4,174,INK,1.3)
    q.line(5,172,-3.6,174,INK,1.3)
    s.panel(1280,1538,787,506,'六   三处南岸公用场','通路标高与日常用法')
    s.table(1301,1600,[149,176,412],['锚点','坪面与尺度','一眼能分辨的用处'],[
        ['转轮殿','0  /  44 × 30','北收批文，东西分案，南门递交'],
        ['转劫所','−1.2  /  60 × 56','东收牒，北查格，西合籍，南移交'],
        ['遗忘台','−1.2  /  54 × 48','北廊望河，东置药室，南阶下渊坛'],
        ['轮回渊坛','−3  /  Ø72','扇形观阶环列，中央立轮浮于雾中']],40,16)
    s.lines(1308,1840,[('六道石堤  /  从北顺时针读',TEAL),'天、阿修罗、地狱、人、饿鬼、畜生。北面来路接外缘环道。',
                       '每道自 R36 至 R16，分三段下三十级。下缘没入雾幕。','石堤与轮体留出空隙。轮体厚 3，阴影不作踏面。','由北缘向南望，前景让出轮心，侧道只见断续的石面。'],35,16)
    s.finish()


def grades(p,rows):
    for r in rows:
        d=slope_steps(r)
        for run in d['flights']:
            (x,y,z),(u,v,h)=run['start'],run['end']
            k=d['width_m']/2/hypot(u-x,v-y)
            a,b=(v-y)*k,(x-u)*k
            for j in range(run['steps']+1):
                dx=x+j*(u-x)/run['steps']
                dy=y+j*(v-y)/run['steps']
                p.line(dx-a,dy-b,dx+a,dy+b,GOLD,.7)

def mountain(p):
    # 地表以绝壁和缓坡区分，浅色为高脊，深色为寒崖。
    outline=[(-437,-162),(-424,-178),(-368,-172),(-322,-184),(-293,-179),(-271,-184),
             (-227,-179),(-196,-182),(-168,-165),(-148,-115),(-125,-92),(-135,-53),
             (-157,-25),(-186,-13),(-234,0),(-281,19),(-307,8),(-355,-9),
             (-397,7),(-420,-14),(-414,-45),(-433,-94)]
    for i,c in enumerate(['#b5c5b5','#a7b7aa','#94a69b','#899e94']):
        p.poly([(-284+(x+284)*(1-i*.037),-115+(y+115)*(1-i*.06)) for x,y in outline],c,SOFT,1)
    p.poly([(-430,-159),(-422,-173),(-367,-171),(-323,-183),(-293,-178),(-271,-183),
            (-227,-178),(-196,-181),(-171,-165),(-196,-156),(-234,-151),(-300,-159),(-357,-153)],
            'url(#cliff)')
    p.box((-423,-148,-164,-114),'#cfd1bf',SOFT,.75)
    for i in range(9):
        x=-402+i*25
        p.s.hill(*p.p(x,-71+9*sin(i*3.9)),p.k*.42,'#657c73')

def outer_court(p,x,front=True):
    p.room(area((x,-134),32,28),'南',3.9,.68,'#e6d1b0')
    p.room(area((x,-141),22,10),'南',4,.54)
    for s in (-1,1):
        p.room(area((x+11.2*s,-128),5.4,11),'西' if s>0 else '东',2,.4,'#d2ab7c')
    p.road([(x,-136),(x,-116)],3.9)
    if not front:
        p.tag(x,-141,'曹局  22 × 10',15,RUST)
        p.tag(x-11.2,-128,'籍库',14)
        p.tag(x+11.2,-128,'值房',14)
        p.tag(x,-129,'仪庭',15)
        p.tag(x,-118,'南口净 3.9',14,TEAL)

def draw_outer(p,detail=True):
    mountain(p)
    p.rec(-220,8,80,28,'#e4d5b8',GOLD)
    for n,w in [('南麓隐径',2.8),('南麓访山',4.6),('盘山石阶',4.6),('高脊廊',4.8),('北天门',4.6)]:
        p.road(ROUTES[n],w)
    p.road(ROUTES['西交割道'][1:],8)
    p.road(ROUTES['驿亭西岔'][1:],5.4)
    p.room(area((-305,-13),26,22),'南北',4.5,.7)
    p.rec(-315,-12,4,14,WOOD,SOFT)
    p.rec(-296,-12,5,14,WOOD,SOFT)
    p.room(area((-271,-166),24,12),'南北',4.5,.7)
    p.rec(-279,-166,4,9,WOOD,SOFT)
    p.rec(-263,-166,4,9,WOOD,SOFT)
    if detail:grades(p,LF_GRADES[:5])
    for i,(x,_,z,_,w,d,n,who,use) in enumerate(LF,1):
        outer_court(p,x)
        if detail:
            p.tag(x,-141,n,14,RUST)
            p.tag(x,-129,f'{i}   {who}',14)
        else:p.pin(x,-135,i)
    if detail:
        p.tag(-270,-168,'北天门  +44',15,RUST)
        p.tag(-349,-165,'极北寒崖  /  崖外止路',15,WHITE,True,None)
        p.tag(-208,-160,'威北营在门楼两翼',14,WHITE,True,None)
        p.tag(-342,-109,'高脊廊  +36  ·  自一宫东行',15,TEAL)
        p.tag(-373,-91,'首登纣绝阴天宫',15)
        p.arrow([(-379,-104),(-406,-104),(-406,-115)],RUST,2)
        p.tag(-305,-13,'南天门  +16',15,RUST)
        p.tag(-246,5,'南麓外坪',16,TEAL)
        p.tag(-246,13,'+1.50',14)
        p.tag(-305,27,'沿南麓隐径去 P2',14,TEAL)
        p.tag(-382,-18,'C1  折返坪',15,RUST)
        p.arrow([(-380,-23),(-365,-37),(-352,-37)],RUST,1.6)
        p.tag(-294,-65,'盘山石阶',16)
        p.arrow([(-280,-50),(-280,-90)],TEAL,2.4)
        p.tag(-227,-36,'山中内六宫见下图',15,TEAL)
        p.tag(-118,-110,'去交割驿亭',15,RUST)
        p.tag(-142,-12,'东接西交割门',15,RUST)
    for pt,txt in [(P2[0],'P2'),(P3[0],'P3')]:
        p.pin(*pt[:2],txt,RUST,15,14)

def cave_palaces(p,detail=True):
    for i,(x,y,z,top,w,d,n,who,use) in enumerate(LF):
        pts=cave_outline(i)
        p.poly(pts,['#efdcbb','#bbc9bb','#cbdde1','#e9c8a9','#c4bdad','#d0b598'][i],STONE,2)
        for j,shrink in enumerate([.92,.84]):
            p.pl([(x+(u-x)*shrink,y+(v-y)*shrink) for u,v in pts+[pts[0]]],SOFT,.9,'5 3')
    for pts,w in [(LF_PATH,4.8),(P2,5.6),(P3,5.6)]:
        p.road(pts,w,'#e9cfa0',GOLD)
    if detail:grades(p,LF_GRADES[5:])
    for i,o in enumerate([q for q in field_items() if q['id'].startswith('LF-') and q['id']!='LF-J']):
        x,y,z,top,w,d,n,who,use=LF[i]
        x0,y0,_=o['world_m']
        p.obj(o,[SOFT,GOLD,INDIGO,RUST,WALL,WOOD][i],INK)
        for j in range([5,3,3,7,7,2][i]):
            q=x0+o['size_mm'][0]/1000*((j+.5)/[5,3,3,7,7,2][i]-.5)
            if i==3:
                u,v=[(-4,0),(-2.4,.75),(-1,-.75),(.6,.6),(1.8,.3),(2.9,-.3),(4,-.9)][j]
                p.dot(x0+u,y0+v,.36,AMBER,INK,.6)
            else:p.dot(q,y0,.44,WHITE,INK,.6)
        if i==2:p.dot(-325.5,-108,2,'url(#well)',GOLD,1.4)
        if detail:
            p.tag(x,y,f'内{i+1}  {z:+g}',14,INK)
            xx=x if i!=5 else x-9
            p.tag(xx,y+(d/2+5)*(1 if i%2 else -1),n,15,WHITE,True,DEEPW)
        else:p.pin(x,y,i+1,RUST)
    for pt,txt in [(P2[0],'P2'),(P3[0],'P3')]:p.pin(*pt[:2],txt,RUST,15,14)
    if detail:
        p.tag(-381,-32,'90 级',14,WHITE,True,None)
        p.tag(-345,5,'南麓洞门  +1.50',15,WHITE,True,None)
        p.tag(-202,-23,'东崖侧洞  +0.80',15,WHITE,True,None)
        p.tag(-150,-54,'95 级',14,WHITE,True,None)
        p.tag(-290,-16,'山体实岩   /   内宫沿岩隙依次连通',16,'#ddede4',True,None)
        p.tag(-283,1,'斜线为阶，彩色为石室，点列为贴壁器物',14,WHITE,False,None)

def build_lf():
    s=Sheet(7,'YM-L01','罗酆山  /  高脊与洞天','两图同向、同尺   ·   北 ↑    /    m',1910,1910)
    s.panel(32,108,1846,982,'一   山上外六宫与南北天门','1 m = 4.15 px    ·    岩外曹局受文，东西廊通六宫')
    p=Plan(s,78,196,4.15,-440,-184)
    draw_outer(p)
    s.bar(1530,1042,4.15,50)
    s.panel(32,1108,1846,724,'二   洞中内六宫  /  岩腔揭顶','同一宫沿用外宫 X 轴。山腹向南错落，纵深与地坪见 L03。')
    p=Plan(s,78,1190,4.15,-440,-136)
    p.box((-444,-143,-106,16),'url(#cliff)','none')
    cave_palaces(p)
    s.lines(1512,1210,[('双洞口  /  仅通山腹',TEAL),'P2 从南麓隐径折北，','直抵内一宫。','P3 从交割道向西入岩，','九十五级下到内六宫。','',('南北两行',TEAL),'一、三、五宫依深崖。','二、四、六宫向南探出。','同名两宫不设直梯。','',('西来与东往',TEAL),'旧档进第一宫石架，','移卷在第六宫分台交割。'],35,16)
    s.bar(1515,1775,4.15,40)
    s.finish()


def build_lf_detail(paths):
    from 幽冥施工校验 import STAIR_OBS, SHAPES
    s=Sheet(8,'YM-L02','罗酆山放样  /  仪庭、折返坪与双洞口','北 ↑   ·   X 东、Y 南   /   m',1990,1770)
    s.panel(32,108,663,682,'一   外一宫  /  曹局文簿院','外宫共用  ·  1 m = 14 px')
    p=Plan(s,330,226,14,-406,-148)
    p.road([(-423,-116),(-388,-116)],4.8)
    outer_court(p,-406,False)
    s.dim(*p.p(-422,-150),*p.p(-390,-150),'32')
    s.dim(*p.p(-387,-148),*p.p(-387,-120),'28')
    p.tag(-406,-114.8,'高脊廊  4.8  /  +36',15,TEAL)
    s.lines(63,737,['一门入庭。旧牒归西库，东房值守，正堂面南接卷。'],28,16)
    s.panel(714,108,1244,682,'二   C1  /  三列步队折返，局部原点 (−324, −34)','1 m = 26 px   ·   青带为 2.4 × 2.4 队形扫掠')
    q=Plan(s,1695,464,26)
    for n,b in STAIR_OBS:q.box(b,'url(#basalt)',WALL)
    for k in (-5.6,0):
        for x in (-15.8,-9.1):q.stair((x,k-2.3,x+5.1,k+2.3),15,'x')
    trace(q,paths['C1'],SHAPES['squad'],TEAL,12)
    q.tag(-10,-8.8,'北岩壁',16,WHITE,True,None)
    q.tag(-10,3.25,'南护壁',16,WHITE,True,None)
    q.tag(-9,-2.8,'中隔岩墩  1.0',14,WHITE,True,None)
    q.tag(-26.8,-6.9,'R 2.8',15,RUST)
    q.tag(-28,1.4,'坪 +20.80',15,RUST)
    q.arrow([(1,0),(-2.4,0)],RUST,2.4)
    q.arrow([(-2.4,-5.6),(1,-5.6)],RUST,2.4)
    q.tag(2.4,-5.6,'东出',15,RUST)
    q.tag(2.4,0,'西入',15,RUST)
    s.dim(*q.p(5,-7.9),*q.p(5,-3.3),'4.6')
    s.dim(*q.p(5,-2.3),*q.p(5,2.3),'4.6')
    s.dim(*q.p(-31.2,5.7),*q.p(-23.2,5.7),'8.00')
    # 西侧标注向外排，避开紧贴尺寸线的岩壁。
    dx,dy1=q.p(-34.2,-7.9)
    _,dy2=q.p(-34.2,2.3)
    s.line(dx,dy1,dx,dy2,SOFT,1.1)
    for dy in (dy1,dy2):s.line(dx-4,dy+4,dx+4,dy-4,SOFT,1.4)
    s.text(dx-9,(dy1+dy2)/2,'10.2',14,SOFT,'end',halo=WHITE)
    s.lines(750,659,[('折返净坪  8.0 × 10.2   /   内墩端 X = −347.2，外崖面 X = −355.2。转心 (−348, −36.8)。',TEAL),
          '下列从 +16 西行，上列向东到 +25.60。每列 2 × 15 级，踏高 160 mm，踏深 340 mm，直段歇坪 1.60。',
          '步距采样 0.05。最小平面净距 0.924 在回转南护壁，扣离散误差后余 0.884。仅量转向，未验步态。'],38,17)
    s.panel(32,810,982,876,'三   两处折角  /  外明内暗','1 m = 8 px    ·    入口净宽 5.6，顶净高 5.0')
    # 此图北上，P2 向上，另置 P3 以免遮挡。
    p=Plan(s,307,1493,8,-388,6)
    for j,(pts,q) in enumerate([(P2,p),(P3,Plan(s,884,1415,8,-152,-24))]):
        x,y,_=pts[0]
        xx,yy,_=pts[2]
        x1,y1,_=pts[3]
        if j==0:
            q.box((-415,-54,-379,6),'url(#cliff)',WALL)
            q.road(pts[:4]+[(-400,-54)],5.6)
            q.tag(-399,-59,'向北接内一宫',16,TEAL)
            q.tag(-383,-2,'16',16,WHITE,True,None)
            q.tag(-394,-16,'12',16,WHITE,True,None)
            q.tag(-391,-31,'90 级',15,WHITE,True,None)
            q.tag(-388,12,'P2  南麓洞门  +1.50',16,RUST)
        else:
            q.box((-181,-82,-152,-15),'url(#cliff)',WALL)
            q.road(pts[:5]+[(-181,-76)],5.6)
            q.tag(-165,-87,'向西接内六宫',16,TEAL)
            q.tag(-160,-18,'16',16,WHITE,True,None)
            q.tag(-174,-30,'12',16,WHITE,True,None)
            q.tag(-159,-53,'95 级',15,WHITE,True,None)
            q.tag(-163,-10,'P3  东崖侧洞  +0.80',16,RUST)
        grades(q,[LF_GRADES[5+j]])
        q.line(*((-170.8,-36,-165.2,-36) if j else (-400,-12.8,-400,-7.2)),RUST,3)
    s.lines(64,1599,['红线为转角后的遮挡截面。P2 北入西折再北下，P3 西入北折。','从各洞外 3 米处向折后截面各取 11 × 11 条平面视线，均被内角岩体截住。'],36,16)
    s.panel(1034,810,924,876,'四   岩腔与石阶定位','洞心标地坪，拱顶为最高点')
    s.table(1056,878,[78,183,134,117,105,263],['内宫','X，Y','宽 × 进深','地坪','顶','主官'],[
       [str(i+1),f'{x}，{y}',f'{w} × {d}',str(z),f'{top:+g}',who] for i,(x,y,z,top,w,d,n,who,use) in enumerate(LF)],40,16,(2,4,6))
    s.text(1060,1203,'内廊净宽 4.80。每段阶组放在两洞心连线的正中，余长两端平分。',16,TEAL,'start',True)
    s.table(1056,1240,[156,152,136,116,139,181],['段','总长','中段阶长','级数','高差','每端平长'],[
        [g[0],f'{r:.3f}',f'{t:.2f}',str(g[3]),f'{g[2][2]-g[1][2]:+.2f}',f'{(r-t)/2:.3f}']
        for g,a,b in zip(LF_GRADES[7:],LF_PATH,LF_PATH[1:]) for r,t in [(hypot(a[0]-b[0],a[1]-b[1]),slope_steps(g)['length_m'])]],39,16)
    s.lines(1060,1520,['每级踏高 160 mm，踏深 320 mm，段间平台 1.6。洞口下阶另表。','岩壁切至廊边，洞室顶与连廊顶分段处理。平地临崖侧退栏，净宽从栏内算。','验放样用洞壁折点与实尺寸，洞心连线不代替槽底边界。'],42,16)
    s.finish()


def build_lf_section():
    s=Sheet(9,'YM-L03','罗酆山  /  山腹六宫与折阶纵剖','各宫向北投影   ·   西左东右    /   m',1920,1590)
    s.panel(32,108,1856,768,'一   外宫与对应内宫合投影','X 每米 6.4 px，Z 每米 8.0 px   ·   错开 Y 见 L01')
    def tr(x,z):return 91+(x+430)*6.4,604-8*z
    def gpoly(pts,*args):s.poly([tr(*p) for p in pts],*args)
    gpoly([(-431,4),(-426,36),(-163,36),(-157,16),(-157,-24),(-431,-24)],'url(#cliff)',INK,2)
    for z in (-20,-10,0,10,20,30,36,46):
        s.text(*tr(-434,z),f'{z:+g}',14,SOFT,'end')
        s.line(*tr(-431,z),*tr(-157,z),STONE,.8,'4 5')
    for j,(x,y,z,top,w,d,n,who,use) in enumerate(LF):
        gpoly([(x-16,36),(x+16,36),(x+16,37),(x-16,37)],GOLD,WOOD)
        gpoly([(x-11,37),(x-11,43),(x+11,43),(x+11,37)],FLOOR,WALL,1.5)
        gpoly([(x-14,43),(x-9,44),(x,46),(x+9,44),(x+14,43)],TEAL,INK,1.6)
        for k in (-10,-5,5,10):s.line(*tr(x+k,37),*tr(x+k,43),RUST,2.5)
        s.text(*tr(x,50.7),'外'+str(j+1)+'    '+n,16,INK,bold=True)
        # 轴线在各行字上下各留 14 px，第四宫另避让高脊说明。
        axis_y=tr(x,36)[1]
        axis_x,end_y=tr(x,top)
        for label_z in [28,23]+([16] if j==3 else [])+[top+3.1]:
            label_y=tr(x,label_z)[1]
            s.line(axis_x,axis_y,axis_x,label_y-14,WHITE,1.3,'6 6')
            axis_y=label_y+14
        s.line(axis_x,axis_y,axis_x,end_y,WHITE,1.3,'6 6')
        rock='#34434a'  # cliff 岩纹底色
        s.text(*tr(x,28),f'X {x}',15,WHITE,halo=rock)
        s.text(*tr(x,23),f'岩厚 ≥ {36-top:.1f}',16,WHITE,bold=True,halo=rock)
        roof=vault_xz(j)
        gpoly([(x-w/2,z)]+roof+[(x+w/2,z)],['#efdcbb','#bbc9bb','#cbdde1','#e9c8a9','#c4bdad','#d0b598'][j],WHITE,1.3)
        s.text(*tr(x,top+3.1),f'拱顶 {top:+g}',15,WHITE,bold=True,halo=rock)
        s.text(*tr(x,z+4.5),f'内{j+1}   {z:+g}',17,INK,bold=True)
        s.text(*tr(x,-27.8),f'洞心 Y {y}',15,SOFT)
    s.text(*tr(-278,16),'高脊控制面 +36    /    洞顶留整岩，仅从山脚两洞入内',16,WHITE,bold=True,halo=DEEPW)
    s.panel(32,896,1856,613,'二   沿洞心折线展开  /  歇坪与出入口','水平每米 5.9 px，竖向每米 11 px。轴线内一至内六。')
    pos=[0]
    for a,b in zip(LF_PATH,LF_PATH[1:]):pos.append(pos[-1]+hypot(b[0]-a[0],b[1]-a[1]))
    def fpt(u,z):return 127+u*5.9,981-z*11
    pts=[(0,-12)]
    for j,r in enumerate(LF_GRADES[7:]):
        data=slope_steps(r)
        t=pos[j]+(pos[j+1]-pos[j]-data['length_m'])*.5
        for g in data['flights']:
            for k in range(g['steps']):
                zz=g['start'][2]+data['signed_rise_mm']*k/1000
                pts.extend([(t,zz),(t,zz+data['signed_rise_mm']/1000)])
                t+=.32
            pts.append((t,g['end'][2]))
            t+=1.6
        pts.append((pos[j+1],LF_PATH[j+1][2]))
        s.text(*fpt((pos[j]+pos[j+1])/2,-23.6),f'{r[3]} 级   {r[2][2]-r[1][2]:+g} m',16,RUST,bold=True)
    s.poly([fpt(0,-21)]+[fpt(*q) for q in pts]+[fpt(pos[-1],-21)],'url(#basalt)',WALL)
    s.pl([fpt(*q) for q in pts],TEAL,2.8)
    for j,u in enumerate(pos):
        z=LF[j][2]
        s.line(*fpt(u,-2.6),*fpt(u,z),STONE,1.1,'4 5')
        s.text(*fpt(u,0),f'内{j+1}   {z:+g}',17,TEAL,bold=True)
        s.circle(*fpt(u,z),4,AMBER,GOLD)
    s.table(64,1283,[248,265,264,249,248,500],['山路','起讫标高','踏高 × 深  mm','级数 / 组数','水平阶长','折向与净宽'],[
        ['南麓登南天门','+1.50 至 +16','145 × 340','100 / 7','43.60','西上北折，宽 4.6。门下净 4.5 × 5.2'],
        ['山腰至脊','+16 至 +36','160 × 340','30 ＋ 30 ＋ 65','11.8 ＋ 11.8 ＋ 28.5','西上东返，接北上高脊。C1 单列净宽 4.6'],
        ['外四、五之间','+36 至 +44','160 × 340','50 / 4','21.80','北上西折，入北天门，止于崖顶'],
        ['P2 南麓洞门','+1.50 至 −12','150 × 320','90 / 6','36.80','向北下阶，宽 5.6，接内一'],
        ['P3 东崖侧洞','+0.80 至 −14.40','160 × 320','95 / 6','38.40','向北下阶，宽 5.6，折西接内六']],34,16,(4,5))
    s.finish()


def ship(p,x,y,c='#4f3230',detail=True):
    # 按包络长14、宽4.4 画舟。靠舷、舵与外伸端都在包络内。
    pts=[(x+u,y+v) for u,v in [(-7,-1.1),(-5.5,-2.2),(3.8,-2.2),(5.2,-1.6),(7,0),(5.2,1.6),(3.8,2.2),(-5.5,2.2),(-7,1.1)]]
    p.poly(pts,c,INK,1.1)
    if detail:
        p.poly([(x+.86*(u-x),y+.74*(v-y)) for u,v in pts],'#d19f64',GOLD,.8)
        for u in (-4.5,-3.4,2,3.5):
            p.line(x+u,y-1.48,x+u,y+1.48,WALL,1.25)
        p.rec(x-1.2,y,2.6,2.3,WOOD,INK,1)
        p.line(x+4.5,y,x+5.9,y,WHITE,1.4)
def islet(p,b,index):
    l,t,r,s=b
    for i in range(3):
        x=l+(r-l)*(.16+i*.32)
        y=t+(s-t)*(.23+(i+index)%3*.24)
        w=(r-l)*.14
        d=(s-t)*.20
        p.poly([(x-w,y+d),(x-.68*w,y-.22*d),(x+.25*w,y-d),(x+w,y-.18*d),(x+.7*w,y+.5*d)],
               ['#9e937b','#4e373b','#1d3036'][index//2],INK,1)
    p.box(b,'none',WALL,.9,extra='stroke-dasharray="4 4"')
def sea(p,detailed=False):
    for name,ro,ri,color,desc in LAND:
        p.dot(*WELL,ro,color,SOFT,1.5)
    for i in range(31):
        a=2*pi*i/31
        x,y=point(WELL,247+42*((17*i)%7)/6,a)
        if x<430 and abs(y+24)<50:continue
        p.s.wave(*p.p(x,y),p.k*.68,'#f4fcf2')
        if i%4==0:p.s.wave(*p.p(x-3,y+7),p.k*.78,WHITE)
    for i in range(14):
        a=2*pi*(i+.17)/14
        x,y=point(WELL,189+8*cos(i*5),a)
        if x<560 and abs(y+24)<48:continue
        for j in range(2):
            p.pl([point((x,y),1.8+.55*h,a+j*pi+h*.22) for h in range(35)],
                 '#823d40' if j else '#d79575',1.7)
    for i in range(16):
        if i in (7,8):continue
        a=i*2*pi/16
        for r in [108,119,132,147]:
            p.pl([point(WELL,r-k*.48,a+k*.021) for k in range(16)],'#829297',1.3)
    p.dot(*WELL,94,'url(#cliff)',INK,1.8)
    p.dot(*WELL,50,'#dbcfad',INK,1.7)
    for i in range(24):
        a=2*pi*i/24
        if 10<i<14:continue
        p.pl([point(WELL,94,a),point(WELL,74,a+.03),point(WELL,61,a+.1)],STONE,1.5)
    p.box((370,-48,389,0),LAND[0][3],'none')
    p.box((597,-28.5,614,-19.5),WATER,'none')
    p.box(PORT,WATER,DEEPW,1.2)
    p.box(QUAY,FLOOR,SOFT,.9)
    for b in WATER_GATE:p.box(b,'url(#iron)',WALL,1)
    p.rec(358,-24,24,48,'#bcaa87',SOFT,1.1)
    for b in PIERS:p.box(b,WALL,INK,.75)
    for j,b in enumerate(REEFS):islet(p,b,j)
    p.arrow([(406,-24),(595,-24)],WHITE,2.3,'6 3',9)
    p.arrow([(601,-24),(634,-24)],WHITE,1.5,'',6)
    for pt in BOATS:ship(p,*pt,detail=False)
    p.pl(ROUTES['港池入井'][1:],GOLD,2.9)
    if detailed:draw_spiral(p,False)
    else:
        p.dot(*WELL,18,'url(#well)',GOLD,2)
        p.arc(WELL,20.25,pi,END,GOLD,3)
    p.line(668,-24,673.75,-24,GOLD,2.1)
def cliffs(p):
    for sgn in [-1,1]:
        y0=-24
        left=[(218+4*cos(i),y0+sgn*(4+i*17)) for i in range(16)]
        right=[(286+10*sin(i*1.8),y0+sgn*(4+i*17)) for i in reversed(range(16))]
        p.poly(left+right,'url(#basalt)',SOFT,1.4)
        for i in range(7):
            p.s.hill(*p.p(247+9*sin(i*4),-24+sgn*(30+i*34)),p.k*.83,'#33474a')
def haoli(p,detail=False):
    ridge=[(98,-68),(105,-102),(128,-110),(155,-103),(167,-109),(199,-107),(202,-75),
           (197,-45),(170,-36),(150,-41),(116,-36),(98,-51)]
    for j,c in enumerate(['#dbe1d7','#bdc9bc','#a6b9b0']):
        p.poly([(150+(x-150)*(1-.12*j),-73+(y+73)*(1-.15*j)) for x,y in ridge],c,'#889d90',1)
    for i in range(19):
        x=104+(i*17%91)
        y=-104+i*29%62
        p.s.wave(*p.p(x,y),p.k*.21,'#edf8f5')
    p.road(ROUTES['驿亭东岔'][2:],3.6,'#e1d5ad')
    for o in field_items():
        if o['zone']!='蒿里':continue
        p.obj(o,'#3d5354' if '碑' in o['name'] else '#869390',INK,1 if detail else .6)
        if detail and '墓' in o['name']:
            x,y,z=o['world_m']
            p.s.ellipse(*p.p(x,y),p.k*1.1,p.k*1.5,'#cdd2be',WALL,.8)
    if detail:
        p.tag(150,-76,'荒径  3.6',15)
        p.tag(150,-111.3,'蒿里  +1.50',15,TEAL)
        p.tag(111,-94,'入岗',14,TEAL)
        p.tag(192,-57,'止于山前',14,TEAL)
        p.tag(156,-39,'贴地冷雾  0.15–1.10',14,TEAL)
def build_east():
    s=Sheet(10,'YM-E01','蒿里、背阴山与铁围山  /  山前山后','北 ↑   ·   东向押解    /    m',1910,1930)
    s.panel(32,108,1846,1166,'一   由地府东门过峡出海','1 m = 1.62 px   ·   奈何河东止暗渊，山后另起三重业海')
    p=Plan(s,78,715,1.62,0,-24)
    p.road(ROUTES['驿亭东岔'][:3],5.4)
    haoli(p)
    cliffs(p)
    p.box((16,-74,76,56),'#e0ddc9',WALL)
    p.line(76,-74,76,-27,WALL,6)
    p.line(76,-21,76,56,WALL,6)
    p.road(ROUTES['东发配道'],7.6)
    p.box((232,-36.5,278,-14),'none',WALL,1.6)
    p.rec(255,-32.25,22,8.5,WOOD,INK,.75)
    p.box(CY,'url(#basalt)',WALL)
    p.box(HALL,FLOOR,INK)
    p.s.ellipse(*p.p(188.5,170.5),23.5*p.k,25.5*p.k,'url(#well)',INK)
    p.pl([(1,153),(140,153),(188.5,170.5)],BLOOD,p.k*26)
    p.arrow([(52,153),(144,153),(179,165)],WHITE,2.5)
    sea(p)
    for x,y,l in [(49,-148,'交割驿亭东岔'),(45,4,'地府东门'),(142,-122,'蒿里旧墟'),(135,-11,'东发配道'),
                  (243,-48,'镇狱关  +1.20'),(346,16,'黑石渡  P4'),(180,207,'暗渊沉槽  −14'),(74,123,'翠云宫东崖止路')]:
        p.tag(x,y,l,16,INK)
    p.tag(67,166,'奈何河东流',15,RUST)
    p.tag(251,-209,'背阴山',18,WHITE,True,DEEPW)
    p.tag(252,109,'分水崖',16,WHITE,True,DEEPW)
    p.tag(682,-292,'第一重    雾滩外海',22,TEAL)
    p.tag(696,-211,'第二重    赤墨旋礁峡',20,WHITE,True,BLOOD)
    p.tag(694,-147,'第三重    铁围深涡环',19,WHITE,True,DEEPW)
    p.tag(694,-92,'铁围山',18,WHITE,True,None)
    p.tag(694,10,'地狱口',16,RUST)
    p.tag(605,13,'铁围关',16,RUST)
    p.tag(462,26,'水面 −6',15)
    p.tag(692,245,'深浅分三环  /  共一水面',18,TEAL)
    s.bar(108,1179,1.62,100)
    s.lines(102,257,[('山西    /    东郊两路',TEAL),'北往蒿里，山前见断碑。','南走押解大道，出峡换舟。','',('山东    /    西壁一口',TEAL),'三海依次收窄，循标入铁围关。','港内北岸下舟，东至井阶。'],34,17)
    s.panel(32,1292,1020,564,'二   蒿里  /  荒岗借谷成路','1 m = 6.1 px   ·   墓碑随葬向错落')
    p=Plan(s,72,1393,6.1,94,-108)
    haoli(p,True)
    s.lines(772,1400,[('十六处石墓与断碑',TEAL),'墓身 3.2 × 5.4','碑身 1.25 × 0.4','墓前斜倒，碑背风蚀。','',('冷雾贴谷',TEAL),'雾下遮枯草，露碑额。','老魂循石缝行走。','荒径止于背阴山西麓。','泰山旧脉只遥应名号。'],35,16)
    s.bar(783,1785,6.1,20)
    s.panel(1072,1292,806,564,'三   山峡至井底的交接','全线沿 Y = −24 进山，泊位处偏转')
    s.table(1094,1362,[147,175,155,277],['节点','X','标高','动作与转向'],[
      ['东发配门','74','0','车出东门'],
      ['镇狱关','232–278','+1.20','北壁交签，东出下坡'],
      ['黑石渡','346–370','−4.50','岸交人，舟东驶'],
      ['铁围关','600–612','−6 水面','一水门，直抵港池'],
      ['关内北岸','622–644','−4.50','上岸后向东折南'],
      ['井口','673.75','−4.50','踏上外圈螺旋阶'],
      ['P5 换径','708.544','−24','向心平接内阶'],
      ['阿鼻大铁城','748 西口','−430','从井东廊入铁城']],40,16,(3,7))
    s.lines(1098,1764,['水路止于港池。井下各层正东出廊，层场与井身分开。','关口与收发详见 E03，层内详见 H01、H18。'],36,16)
    s.finish()


def build_ring(paths):
    from 幽冥施工校验 import SHAPES
    s=Sheet(11,'YM-E02','三重业海  /  环山、航槽与水门','北 ↑    ·    X 向东    /    m',2060,2230)
    s.panel(32,108,1422,1357,'一   从西岸穿越三重业海','1 m = 2 px    ·    圆心 (694, −24)')
    p=Plan(s,774,813,2,*WELL)
    sea(p,True)
    p.tag(690,-296,'第一重    雾滩外海',22,TEAL)
    p.tag(690,-216,'第二重    赤墨旋礁峡',21,WHITE,True,BLOOD)
    p.tag(690,-145,'第三重    铁围深涡环',20,WHITE,True,DEEPW)
    p.tag(694,-97,'铁围山  +65',17,WHITE,True,DEEPW)
    p.tag(694,10,'地狱口',16,RUST)
    p.tag(609,17,'铁围关',16,RUST)
    p.tag(354,-65,'黑石渡',16,RUST)
    p.tag(470,24,'槽底 −9.40',15)
    p.tag(735,227,'西壁入港  /  无第二出海口',17,TEAL)
    for i,(r,n) in enumerate([(50,'盆地'),(94,'山脚'),(154,'内海'),(224,'中海'),(314,'外海')]):
        a=.29+i*.148
        x,y=point(WELL,r,a)
        p.line(*point(WELL,24,a),x,y,WHITE,1,'5 4')
        p.dot(x,y,2.4,AMBER,INK)
        p.tag(x+6,y-6,f'R{r}',14,INK,True,WHITE,'start')
    s.bar(90,1377,2,100)
    s.panel(1475,108,552,746,'二   三海分色与流态','自西向东')
    for i,(name,ro,ri,color,desc) in enumerate(LAND):
        y=181+i*174
        s.rect(1504,y,44,42,color,SOFT,1,3)
        s.text(1567,y+21,f'{i+1}   {name}',21,INK,'start',True)
        s.lines(1508,y+74,[f'R{ri}–{ro}    /    西航段 X {694-ro}–{694-ri}',desc,
                  ['低雾间留浅色滩线，水下露碎石。','墨色回头浪冲击赤色外浪，漩心在槽外。','近山水色深蓝，旋纹绕黑崖压低。'][i]],30,16)
    s.lines(1505,727,[('控船共用标高   /   水面 −6，航床 −9.4',TEAL),
                       '泊湾另伸至 X370。起航后只走西槽。',
                       '深涡环的涡眼在侧面，通航面仍连续。'],38,16)
    s.panel(1475,872,552,593,'三   关口横剖  /  向东看','横纵 20 px/m')
    q=Plan(s,1745,1024,20)
    q.box((-11,-3.3,-4.5,11),'url(#iron)',WALL)
    q.box((4.5,-3.3,11,11),'url(#iron)',WALL)
    q.box((-5,-3.3,5,-1.2),'url(#iron)',WALL)
    q.rec(0,7.7,9,3.4,WATER,DEEPW)
    q.box((-4.5,9.4,4.5,11),'url(#basalt)',WALL)
    q.poly([(-2.2,4.5),(-2.1,6.4),(-1.1,7.4),(1.1,7.4),(2.1,6.4),(2.2,4.5)],WOOD,INK)
    q.rec(0,2.95,3.2,3.1,GOLD,INK,1)
    q.box((-2.2,1.4,2.2,7.4),'none',RUST,1.6,extra='stroke-dasharray="4 4"')
    q.tag(-7.5,3,'北墩',15,WHITE,True,None)
    q.tag(7.5,3,'南墩',15,WHITE,True,None)
    q.tag(0,0,'顶隙 2.6',14,RUST)
    q.tag(0,8.4,'余深 2.0',13,WHITE,True,DEEPW)
    s.dim(*q.p(-4.5,12.4),*q.p(4.5,12.4),'净宽 9')
    s.lines(1503,1322,['结构宽 10，槽边各扣 0.5。拱下净高 7.2。','船宽 4.4，吃水 1.4，水上 4.6。','只计静水刚体。浪峰、侧倾和浪谷分开实测。'],37,16)
    s.panel(32,1485,1995,660,'四   西航槽平面  /  两条起航线先后汇入同一槽','1 m = 6.2 px   ·   色带沿中线展平    /    长框为侧障，淡带为舟体扫掠')
    p=Plan(s,90,1604,6.2,346,-63)
    for x1,x2,c in [(370,470,LAND[0][3]),(470,540,LAND[1][3]),(540,600,LAND[2][3]),(600,612,WATER),(612,644,WATER)]:
        if x1==370:p.box((x1,-48,380,0),c,'none')
        if x1==600:p.box((x1,-54,x2,6),c,'none')
        elif x1==612:p.box(PORT,c,'none')
        else:p.box((max(380,x1),-63,x2,15),c,'none')
    p.rec(358,-24,24,48,'#bcaa87',SOFT)
    for b in PIERS:p.box(b,'url(#basalt)',WALL)
    for b in WATER_GATE:p.box(b,'url(#iron)',WALL)
    p.box(QUAY,FLOOR,SOFT)
    for j,b in enumerate(REEFS):islet(p,b,j)
    for k,c in [('D2','#0d685e'),('D3','#eecc6d')]:trace(p,paths[k],SHAPES['boat'],c,27)
    for pos in BOATS:ship(p,*pos)
    ship(p,634,-24)
    for x,label in [(358,'岸坪'),(420,'R22'),(451,'18'),(505,'24'),(571,'20'),(606,'9'),(634,'下舟')]:
        p.tag(x,-42 if x not in [451,505,571,634] else -34 if x==634 else -51,label,16,INK)
    for x,v in [(389,'P4 东发'),(453,'外海浅槽'),(505,'中海旋礁'),(570,'内海涡壁'),(625,'北岸上陆')]:
        p.tag(x,10,v,16,INK)
    p.arrow([(406,-24),(432,-24)],WHITE,2)
    p.arrow([(528,-24),(560,-24)],WHITE,2)
    for x in [370,396,436,470,540,600,612,644]:p.tag(x,-69,f'X{x}',14,SOFT)
    s.text(61,2120,'两舟静泊时各离石堤 1.80。航进水门净距 2.30，扣采样误差后余 2.233。入港回到 1.80，整段保守余 1.733。',17,TEAL,'start',True)
    s.finish()


def build_ferry(paths):
    from 幽冥施工校验 import SHAPES,PASS_OBS
    s=Sheet(12,'YM-E03','背阴山石峡与黑石渡  /  车、舟与登岸','北 ↑   ·   高程、宽深均以 m 计',2020,2060)
    s.panel(32,108,1956,614,'一   镇狱关西坪至黑石渡  /  关峡与坡道平面','1 m = 10.6 px    ·    Y = −24    /    D1 自东门外 X84 来')
    p=Plan(s,78,190,10.6,205,-46)
    p.box((207,-35,232,-13),'#ece4cd',GOLD,.8)
    p.box((232,-36.5,278,-14),'#c8d0be',SOFT,.9)
    p.box((346,-48,370,0),'#d8d2b9',SOFT,1)
    p.road([(205,-24),(358,-24)],7.6)
    p.road(ROUTES['北坡人行阶'],2.6)
    p.stair((292,-34.3,298.08,-31.7),19,'x')
    p.stair((323,-34.3,329.08,-31.7),19,'x')
    for name,b in PASS_OBS:
        if '房' in name or '棚' in name:p.room(b,'南北' if '棚' in name else '南',3.2,.5)
        else:p.box(b,'url(#basalt)',WALL,.8)
    p.rec(249,-33,5.8,.9,WOOD,INK)
    p.rec(262,-31,2,4,WOOD,INK)
    for x in (236,274):
        for y in (-30,-18):p.rec(x,y,3,4,'url(#iron)',WALL,.7)
    trace(p,[q for q in paths['D1'] if q[0]>=205],SHAPES['cart'],TEAL,22)
    for x,y,l in [(218,-30,'西坪  +1.2'),(254,-32,'北壁交签房'),(236,-38,'西闸'),(274,-38,'东闸'),
                  (310,-38,'北侧人行阶  2 × 19 级'),(310,-14,'囚车东下  68 m   /   8.38%'),(355,-39,'候船棚'),(358,-14,'岸坪  −4.5')]:
        p.tag(x,y,l,16,INK)
    p.arrow([(246,-24),(259,-24)],RUST,2.4)
    p.arrow([(304,-24),(318,-24)],RUST,2.4)
    s.dim(*p.p(232,-8),*p.p(278,-8),'峡长 46')
    s.dim(*p.p(278,-8),*p.p(346,-8),'68')
    s.bar(96,578,p.k,10)
    s.lines(98,637,['D1   囚车外廓 4.8 × 2.4 × 3.4。两闸结构 5.8 × 5.4，槽侧各扣 0.3，净宽 5.2。车身离西闸北墩 1.40，扣离散误差后余 1.366。','坡道横断净宽 7.60。西端 X278 / +1.20，东端 X346 / −4.50。长坡不设横坎，人行阶宽 2.60，单级 150 × 320 mm。'],35,17)
    s.panel(32,742,1198,783,'二   P4  双泊位静泊图  /  舟艏朝东','1 m = 13 px   ·   两跳板均已退回')
    q=Plan(s,84,824,13,344,-49)
    q.box((370,-49,428,1),'#bcd7d6','none')
    q.box((346,-48,370,0),'#e4dac4',WALL)
    q.room((348,-44,362,-34),'南北',3.2,.5)
    q.road([(348,-24),(358,-24),(365,-24)],7.6)
    q.road([(365,-38),(365,-10)],3.2)
    q.road([(365,-38),(372,-38)],3.2)
    q.road([(365,-10),(372,-10)],3.2)
    q.tag(355,-39,'候船棚',16)
    q.tag(357,-24,'交押  −4.50',16)
    q.tag(357,-7,'空地留用',16)
    for j,b in enumerate(PIERS):
        q.box(b,'url(#basalt)',INK)
        q.rec(387,(-38 if j==0 else -10),1.6,2.4,WOOD,GOLD)
        q.tag(377,-38 if j==0 else -10,'北堤' if j==0 else '南堤',15,WHITE,True,None)
        ship(q,*BOATS[j])
        q.box(area(BOATS[j],14,4.4),'none',RUST,1.25,extra='stroke-dasharray="5 3"')
        y=BOATS[j][1]
        q.arrow([(395,y),(405,y)],TEAL,2.4)
        q.tag(402,y-2.1,'直出 18',15,TEAL)
        y0=b[3] if j==0 else -13.8
        y1=-34.2 if j==0 else b[1]
        s.dim(*q.p(382,y0),*q.p(382,y1),'1.80',14,RUST)
        q.tag(375,y,'D'+str(2+j),16,TEAL)
    q.tag(407,-24,'航槽在两泊位前方汇合',16,TEAL)
    s.dim(*q.p(370,-43.4),*q.p(396,-43.4),'突堤长 26，宽 4')
    s.dim(*q.p(380,-4),*q.p(394,-4),'舟长 14')
    q.tag(418,-38,'水面 −6',16,DEEPW)
    q.tag(415,-9,'外海泊湾',16,DEEPW)
    s.panel(1250,742,738,783,'三   从岸边下到船舷','横纵 28 px/m  ·  北泊向东看')
    def xy(y,z):return 1302+(y+45)*28,869-z*28
    def bx(y,z,w,h,c,edge):s.rect(*xy(y,z),w*28,h*28,c,edge,1.4)
    bx(-45,-6,22,3.4,WATER,DEEPW)
    bx(-45,-9.4,22,.9,'url(#basalt)',WALL)
    bx(-40,-4.5,4,.35,'url(#basalt)',WALL)
    for y in [-39.8,-37.1]:bx(y,-4.85,.7,4.55,STONE,WALL)
    s.poly([xy(y,z) for y,z in [(-34.2,-4.5),(-34.1,-6.4),(-33.2,-7.4),(-30.8,-7.4),(-29.9,-6.4),(-29.8,-4.5)]],WOOD,INK,1.8)
    bx(-33.4,-1.4,2.8,3.1,WOOD,INK)
    bx(-36.3,-4.5,2.4,.1,RUST,RUST)
    s.dim(*xy(-36,-3.4),*xy(-34.2,-3.4),'1.8')
    s.text(*xy(-39,-2),'堤顶 −4.50',16,INK)
    s.text(*xy(-27,-5),'甲板 −4.50',15,INK)
    s.text(*xy(-28,-8),'水底 −9.40',15,WHITE,bold=True)
    s.lines(1282,1197,[('跳板独立  1.6 × 2.4 × 0.1',TEAL),
        '板长 2.4 跨过净水 1.8，两端各搭 0.3。落板前先系缆。',
        '板顶齐甲板。解缆前整板退入堤面凹槽，舟体单独运动。',
        '',('开船顺序',TEAL),
        '两舟依次离泊。直驶 18 后以 R22 反向两弧合到 Y−24。',
        '只验单舟通过、邻舟静泊。水面摇摆与靠岸动作留待实测。'],40,16)
    s.panel(32,1545,1956,434,'四   铁围关入港  /  舟靠北岸，由陆路平接井口','1 m = 6 px   ·   港池外框 32 × 32，北岸平台占去东北角')
    p=Plan(s,84,1623,6,596,-49)
    p.box((596,-49,731,1),'url(#cliff)',WALL)
    p.box((596,-28.5,612,-19.5),WATER,'none')
    p.box(PORT,WATER,INK)
    p.box(QUAY,FLOOR)
    p.box((644,-42,726,-6),'#dbcfad','none')
    p.road(ROUTES['港池入井'][1:],4.5)
    p.rec(634,-27.1,1.6,2.4,AMBER)
    ship(p,634,-24)
    draw_spiral(p,False)
    p.arrow([(611,-24),(623,-24)],WHITE,1.9)
    p.tag(605,-34,'水门',15,WHITE,True,None)
    p.tag(633,-36,'北岸',14,INK)
    p.tag(657,-28.6,'东行',14)
    p.tag(630,-15,'靠泊 X634',14)
    p.tag(683,4.7,'外阶西口  −4.50',15,RUST)
    s.lines(980,1640,[('铁围港登岸 / 北岸换步',TEAL),
        '舟心 (634, −24)，艏至东岸 3.00。北舷离平台 1.80，跳板向北搭靠。',
        '过板到 (634, −31)，沿平台东行至 X649，折南至 Y−24，转东走到井缘。',
        '岸坪与外阶首坪均为 −4.50。进井后顺时针下降到 P5，再向井心转接。',
        '',('P5 换径   /   详见 H01',RUST),
        '井轴 (694, −24)。外阶半径 20.25，内阶半径 14，换径平移 6.25。',
        '上层水路止于港池。靠泊板、石阶与水门分件施工。'],38,17)
    s.finish()


def central_base(p,labels=True):
    # 只用于总图、区域图。台地、门洞、河心和穿山路沿用详图米制轮廓。
    coast=[(-227,-191),(-206,-186),(-207,-211),(-140,-213),(-122,-204),(-74,-219),(-49,-211),
           (-39,-226),(-25,-217),(16,-224),(38,-209),(90,-212),(149,-220),(191,-210),(208,-199)]
    p.poly(coast+[(208,-193),(-47,-188),(-85,-167),(-145,-181),(-165,-159),(-207,-182)],'url(#basalt)',WALL)
    p.road([(0,-228),(0,-195)],6)
    p.road(ROUTES['黄泉路'],10)
    p.road(ROUTES['驿亭西岔'],5.4)
    p.road(ROUTES['驿亭东岔'][:3],5.4)
    haoli(p)
    p.road(ROUTES['西交割道'],8)
    p.road(ROUTES['东发配道'][:2],8)
    p.rec(0,-200,48,12,FLOOR,SOFT)
    p.room((-5,-205,5,-195),'北南',6,.7)
    p.stair((-3,-193.6,3,-189.52),12)
    p.box((-24,-189.52,24,-182),FLOOR,SOFT)
    p.rec(-15,-186,5.4,4,'url(#iron)',INK)
    p.rec(-11,-139,10,7,WOOD,INK)
    p.box((-72,-70,72,52),'#ece8d9',HAIR)
    p.box((-4.95,-74,4.95,-24),ROAD,GOLD,.8)
    p.box((-76,-28,76,-20),ROAD,GOLD,.8)
    p.road([(0,-24),(0,56)],6)
    p.road([(-74,38),(-66,38),(-66,32),(-24,32)],3.3)
    p.road([(24,32),(65,32)],3)
    for x in (-24,24):p.road([(x,-65),(x,50)],4.8)
    p.road([(-24,50),(24,50)],4)
    for i in range(1,10):
        h=HALLS[i-1]
        p.rec(*h[2:6],'#e5d4b4','none')
        p.room(hall_box(i),'东西' if i==6 else h[9],3.2,.6)
        if labels:p.pin(*hall_center(i),i,TEAL,9,12)
    p.rec(46,-47,36,30,'#ded4b6',SOFT)
    p.rec(46,-1,36,30,'#dfd5c0',SOFT)
    p.rec(0,-1,40,26,'#d7c7a5',SOFT)
    p.room((-17,-11,17,9),'北南',6,.8,'#f6ddbc')
    p.arrow([(0,-17.84),(0,15.84)],TEAL,2,'4 3',8)
    citywall(p)
    for k in ['西绕望乡','东绕望乡','入宫','西南押解','临池下阶']:p.road(ROUTES[k],3.2 if k in ['西南押解','临池下阶'] else 4)
    p.rec(0,85,28,26,FLOOR,SOFT)
    for k in ['西登台','东登台']:p.road(ROUTES[k],3.2)
    p.box(CY,'url(#basalt)',WALL)
    p.box((32,76,60,116),FLOOR)
    p.box(HALL,'#edca9e',WALL)
    p.stair((26.88,93.5,32,98.5),16,'x')
    p.stair((54.88,90,60,102),16,'x')
    if labels:
        draw_wangsi(p)
        ridge(p)
    else:
        p.box((-142,54,-82,104),'#decbb8',WALL)
        p.box((-140,106,-64,130),'url(#mud)',MUD)
        p.poly(ROCK,'url(#basalt)',WALL)
    p.s.ellipse(*p.p(188.5,170.5),23.5*p.k,25.5*p.k,'url(#well)',INK)
    p.road([(-28,131),(-28,124),(28,124),(28,131)],3.2)
    p.road([(-28,175.6),(-28,178.5),(28,178.5),(28,174.96)],3)
    p.road([(0,124),(0,182)],3.2)
    for x,low,high in [(-28,130.4,175.6),(28,131.04,174.96)]:
        p.box((x-3,low,x+3,140),ROAD,GOLD,.8)
        p.box((x-3,166,x+3,high),ROAD,GOLD,.8)
    draw_river(p)
    for x,y in CLOTH:p.rec(x,y,12,5,INDIGO,INK,.8)
    if labels:
        south_block(p)
    else:
        p.rec(-58,212,60,56,'#e6d4b1',GOLD,1.2)
        p.rec(55,208,54,48,'#d6e2db',TEAL,1.2)
        for k in ['转轮登簿','移牒送汤','东廊交册','遗忘台南下']:p.road(ROUTES[k],3.2)
        p.rec(0,195,44,30,'#efdfbf',GOLD)
        p.room(hall_box(10),'南北',4,.6)
    rebirth(p,labels)
    if labels:
        for x,y,l in [(-4,-238,'人间酆都东城岩坎    +18'),(0,-213,'鬼门关  +12'),(-52,-185,'收魂坪  +10'),
               (-44,-144,'交割驿亭  +5.40'),(28,-161,'黄泉路'),(-146,-116,'向西上罗酆山'),(99,-140,'向东入蒿里'),
               (0,-80,'北正门  ±0.00'),(-161,-38,'P3  东崖侧洞  +0.80'),(-180,18,'西抵南麓外坪'),(137,-13,'向东过镇狱关'),
               (46,-46,'阴差公廨'),(46,-1,'判官司'),(0,-1,'森罗总殿'),(-97,-14,'西交割门'),(97,-33,'东发配门'),
               (-106,33,'西南押解侧门'),(0,63,'南正门'),(0,84,'望乡台'),(0,92,'+6.0'),(80,96,'大愿殿'),(79,87,'+4.80'),
               (-28,153,'浅滩'),(0,153,'奈何桥'),(28,153,'深渊'),(-17,170,'衣领树'),(83,135,'亡者衣物堆'),
               (178,201,'暗渊沉槽  −14'),(-69,276,'六道轮回'),(-69,285,'渊坛  Ø72')]:
            p.tag(x,y,l,16 if y!=92 else 14,TEAL if y<0 or x==0 else INK)
        p.tag(72,70,'翠云宫  /  岩居',16,WHITE,True,None)
        p.tag(150,-75,'蒿里旧墟  +1.50',17)
        p.tag(-120,148,'奈何河  /  腥臭血水向东',17,WHITE,True,None)
        p.tag(98,159,'东南折入山前沉槽',15,WHITE,True,None)
        p.tag(78,171,'夺衣婆 · 悬衣翁',14,RUST)
        p.tag(58,280,'立轮  Ø24',16,RUST)
        p.tag(58,289,'轮顶 +16',14)
        p.tag(-154,-202,'北界高崖',17,WHITE,True,None)
def build_region():
    s=Sheet(2,'YM-C00','地府与奈何河  /  北崖至轮回渊坛','北 ↑    ·    西罗酆，东背阴    /    标高 m',2050,2130)
    s.panel(32,108,1588,1945,'一   中枢与邻境','1 m = 3.28 px   ·   殿号 1 至 9 见右栏    /    十殿单列在南岸')
    p=Plan(s,853,966,3.28)
    p.grid(-225,-225,225,325,25,False)
    central_base(p)
    p.pin(*P3[0][:2],'P3',RUST,15,14)
    p.pin(0,-228,'P1',RUST,15,14)
    s.bar(120,1958,p.k,50)
    s.panel(1640,108,377,811,'二   城郭  /  办事次序')
    s.table(1656,180,[56,113,176],['殿','主官','所在'],[
        [i,h[1],['西北前院','西北内街','东南内巷南','西腰','东南内巷北','西南侧门内','东南内巷南','西南街北','东南内巷北','河对岸'][i-1]] for i,h in enumerate(HALLS,1)],42,16,(1,6,10))
    s.lines(1664,688,['前门进堂，后门见望乡台。','公案分列两翼，堂心通行。','',('横街分流',TEAL),'西接罗酆旧籍。','东押重罪，经石峡到黑石渡。'],34,16)
    s.panel(1640,939,377,588,'三   城南  /  两条岔路')
    s.lines(1664,1022,[('西南侧门',TEAL),'城门折南入枉死城。','残宅、鬼市、哭祠围着旧街。','城南下阶到血污池。','池南横着天然崩落玄武岩脊。','',('南正门',TEAL),
                        '两侧可登望乡台。','东坡上翠云宫，至岩壁止。','绕台南下见北岸湿衣。','浅滩在西，深渊在东，','中间只有一座古石奈何桥。'],39,16)
    s.panel(1640,1547,377,506,'四   南岸  /  称业与受生')
    s.lines(1664,1632,[('树下',TEAL),'三径南合，夺衣、悬衣称业。','再登转轮殿。','',('殿后',TEAL),'西院分籍，东亭给汤。','亭后下十二级到渊坛北缘。','',('图纸',TEAL),'关楼与城郭见 C01，南岸见 C02。','临崖行宫另见 A01、A02。'],36,16)
    s.finish()


def entire(p,control=False):
    cliffs(p)
    central_base(p,False)
    draw_outer(p,False)
    p.road(ROUTES['东发配道'][1:],7.6)
    p.rec(255,-24,46,22,'none',WALL,.8)
    p.rec(255,-32.25,22,8.5,WOOD,INK,.9)
    sea(p)
    if control:
        for k,c,dash in [(CORE,RUST,'10 4'),(OUTER,TEAL,'10 3'),(INNER,INDIGO,'5 4'),(SEA,TEAL,'10 4'),(UP,RUST,'4 5')]:
            ((l,r),(t,b),z)=LIMITS[k]
            p.box((l,t,r,b),'none',c,2.2,extra=f'stroke-dasharray="{dash}"')
        for pts in [P2,P3,LF_PATH]:p.pl(pts,INDIGO,3,'3 5')
        for i,(x,y,z,top,w,d,n,who,use) in enumerate(LF):
            p.poly(cave_outline(i),'#c8cfde',INDIGO,1.3)
        p.dot(*HUB,55,'none',AMBER,2,extra='stroke-dasharray="5 4"')
        p.line(710,-24,748,-24,AMBER,3)
        for i,(x,y) in enumerate([(0,-191),(0,-1),(-299,-90),(76,94),(146,-78),(-114,79),(-50,152),(-58,212),
                                   (55,208),(0,280),(255,-24),(837,-139),(694,-24)],1):
            p.pin(x,y,f'{i:02}',[RUST,TEAL,INDIGO][WAVES[i-1]-1],16,15)
        p.line(379,8,387,-14,RUST,1.3)
        p.line(707,6,708.544,-9.91,RUST,1.3)
        for x,y,n in [(0,-228,'P1'),(379,8,'P4'),(707,6,'P5')]:p.pin(x,y,n,RUST,15,14)
        for x,y,t in [(-290,-204,'Outer  ·  罗酆山'),(-349,0,'Inner'),(65,-248,'Core  ·  地府'),(659,-310,'YeHai  ·  三海环带'),
            (766,54,'Upper / Mid / Deep'),(0,0,''),(-210,-49,'西交割道'),(131,3,'东发配道'),(304,-51,'黑石渡'),
            (-99,116,'血污池'),(0,151,'奈何桥'),(94,154,'奈何河东流'),(197,210,'沉槽'),(140,271,'Ø72 渊坛'),(784,-24,'末层 Ø110'),
            (450,-89,'雾滩'),(524,-87,'旋礁'),(588,-84,'深涡'),(613,22,'铁围关')]:
            if t:p.tag(x,y,t,16,INK)
        p.line(1,1,13,18,RUST,1.2)
        p.tag(16,23,'O',14,TEAL)
        p.arrow([(123,279),(46,279)],TEAL,1.6)
    else:
        p.pin(0,-228,'P1',RUST,16,14)
        p.tag(-287,-214,'罗酆山',27,TEAL)
        p.tag(-271,-176,'北天门  +44',16,INK)
        p.tag(-297,-75,'山上外六宫  +36',19,INK)
        p.tag(-287,-55,'山腹另有内六宫',16,TEAL)
        p.tag(-314,-12,'南天门  +16',15,INK)
        p.tag(-222,23,'南麓外坪',15,INK)
        p.tag(-395,28,'南麓洞门',14,RUST)
        p.tag(-156,-47,'东崖侧洞',14,RUST)
        p.tag(1,-254,'酆都东关  /  北崖 +18',19,RUST)
        p.tag(0,-197,'鬼门关',19)
        p.tag(-69,-164,'黄泉路',17,TEAL)
        p.tag(10,-135,'交割驿亭',17)
        p.tag(-104,-97,'西上高脊',15)
        p.tag(121,-122,'东入蒿里',15)
        p.tag(150,-75,'蒿里旧墟',18,TEAL)
        p.tag(0,-50,'地府城郭',22,RUST)
        p.tag(0,-2,'森罗总殿',17)
        p.tag(-148,0,'西交割门',15,INK)
        p.tag(125,-2,'东发配门',15,INK)
        p.tag(-107,77,'枉死城',17)
        p.tag(-102,116,'血污池',16,WHITE,True,None)
        p.tag(0,83,'望乡台',16)
        p.tag(74,95,'翠云宫',18,INK)
        p.tag(-139,154,'奈何河东流',16,WHITE,True,None)
        p.tag(-33,153,'浅滩',14,RUST)
        p.tag(0,153,'奈何桥',14,INK)
        p.tag(33,153,'深渊',14,RUST)
        p.tag(0,177,'衣领树',14,TEAL)
        p.tag(0,198,'转轮殿',16)
        p.tag(-60,214,'转劫所',16)
        p.tag(59,211,'遗忘台',16)
        p.tag(158,200,'暗渊沉槽',15,INK)
        p.tag(83,282,'六道轮回',19,TEAL)
        p.tag(251,-157,'背阴山',19,WHITE,True,DEEPW)
        p.tag(255,-20,'镇狱关',17,RUST)
        p.tag(351,19,'黑石渡  P4',17)
        p.tag(705,-289,'三重业海',26,TEAL)
        p.tag(690,-262,'一  雾滩外海',18,TEAL)
        p.tag(690,-208,'二  赤墨旋礁峡',18,WHITE,True,BLOOD)
        p.tag(690,-150,'三  铁围深涡环',18,WHITE,True,DEEPW)
        p.tag(694,-94,'铁围山',18,WHITE,True,DEEPW)
        p.tag(596,18,'铁围关',15,RUST)
        p.tag(694,13,'地狱口',17)
        p.tag(694,-25,'P5',15,WHITE,True,None)
        p.tag(488,40,'经西槽向东',16)
        p.tag(699,233,'井下十八层  /  阿鼻大铁城 −430',19,TEAL)
        p.arrow([(420,-69),(398,-69),(387,-39)],TEAL,2.4)
        p.tag(420,-85,'押解舟',16,TEAL)

def build_world():
    s=Sheet(0,'YM-00','幽冥世界简图  /  自酆都入冥','上北下南    ·    左西右东    /    方位索引，尺寸查分图',2340,1770)
    s.panel(32,108,2276,1123,'一   西为罗酆山，中有地府与奈何河，东过背阴山到业海','三径在南，押解舟在东    ·    宫号从西向东')
    p=Plan(s,742,703,1.5)
    entire(p)
    s.lines(102,208,[('人间西北  /  不周山东麓',TEAL),'黑水绕酆都北墙向东，入大漠洼地。','城东岩坎下接 P1，黑水留在人间。'],34,17)
    s.lines(892,247,[('黄泉路南下',TEAL),'一至九殿在城内。','第十殿在奈何河南岸。'],35,17)
    s.lines(107,852,[('西南押解',TEAL),'从城西南门去枉死城。','池南十米玄武岩脊挡水。','普通亡魂另从正南出。'],34,17)
    s.lines(105,1070,[('出入山腹',TEAL),'P2 南麓入第一宫。','P3 东崖入第六宫。','山上无直井通洞天。'],34,17)
    s.lines(1131,1121,[('水界',TEAL),'山前血水入沉槽。','山后业海自成三环。'],31,16)
    s.panel(32,1252,754,442,'二   奈何河  /  西浅、中桥、东深','北岸在上')
    p=Plan(s,411,1379,6,0,135)
    p.box((-58,140,58,166),'url(#red)',BLOOD)
    p.box((-31,140,-25,166),'#da815f',AMBER)
    p.dot(28,153,5,MUD,AMBER)
    p.rec(0,153,3.6,26,'#d3c5b2',WALL)
    for x,y in CLOTH:p.rec(x,y,12,5,INDIGO,INK)
    for x,n in [(-28,'浅滩'),(0,'奈何桥'),(28,'深渊')]:
        p.tag(x,135,n,15)
        p.arrow([(x,144),(x,163)],WHITE if x else INK,2,'5 3',8)
        p.pl([(x,166),(x,173),(0,173)],TEAL,2)
    p.tag(0,127,'北岸  /  亡者衣物堆',16,TEAL)
    p.tag(0,177,'南岸  /  衣领树下称业',16,RUST)
    s.panel(806,1252,730,442,'三   城门与交接','箭头为常行方向')
    s.lines(837,1338,[('北正门    黄泉路 → 秦广王初验',TEAL),'前署取册，森罗总殿会审，东厢判官司勘合。','',('西交割门    地府 ↔ 罗酆',TEAL),'上山交文卷，东崖侧洞交重犯。','',('南正门    望乡台 → 三径 → 转轮殿',TEAL),'西院收牒分籍，东亭孟婆给汤，南下轮回渊坛。'],42,17)
    s.panel(1556,1252,752,442,'四   东发配门至阿鼻地狱','全程车转舟，舟转石阶')
    s.table(1581,1323,[148,181,370],['行段','高程','相邻衔接'],[
        ['出城','0 至 +1.20','镇狱关北壁交签，过峡东下'],
        ['岸坪','−4.50','P4 黑石渡，分两座石堤上舟'],
        ['水路','−6.00','雾滩、赤墨旋礁、涡环，入铁围关'],
        ['登岸','−4.50','港池北岸东去，直抵螺旋阶'],
        ['换径','−24.00','P5 平接内阶，第一层落于 −40'],
        ['井底','−430.00','正东出廊，入阿鼻大铁城']],46,16,(2,5))
    s.finish()


def build_control():
    s=Sheet(1,'YM-UE','幽冥总控  /  坐标分区与十三处放样','北 ↑   ·   +X 向东   /   +Y 向南   /   Z 向上    ·    1 m = 100 uu',2440,1980)
    s.panel(32,108,2376,1263,'一   七个流送范围在同一坐标系内的投影','1 m = 1.5 px    /    网格 100 m    ·    双位圆号为施工区，P 为交接口，虚框为流送边界')
    p=Plan(s,802,755,1.5)
    p.grid(-400,-300,1000,300,100,False)
    for x in range(-400,1001,100):p.tag(x,-376,x,14,SOFT)
    for y in range(-300,301,100):p.tag(-475,y,y,14,SOFT)
    entire(p,True)
    s.lines(158,270,[('高脊与洞天',TEAL),'蓝灰折线投影在山体内。','P2 起于南麓，P3 接西交割道。'],30,16)
    s.lines(144,930,[('原点 O  /  森罗中轴街面',RUST),'总殿台心 (0, −1, +1.80)。','原点与殿心分开，切忌整图平移。','',('三径与血污池',TEAL),'池在枉死城南，脊宽 10。','西浅滩，中石桥，东深渊。'],33,17)
    s.lines(540,249,[('分区同址',TEAL),'七个分区共用世界坐标。','船停泊时先加载水路。','层场沿同一东廊方向叠置。'],31,16)
    s.bar(170,1260,1.5,100)
    s.text(1232,1312,'圆号分批    /    赭色 Wave 1    ·    青色 Wave 2    ·    靛色 Wave 3       |       核对锚点、部件与 Z 基准请查放样表',18,INK)
    s.panel(32,1390,1228,515,'二   分区边界  /  世界米','同名交接面只保留一份碰撞')
    def interval(values):return ' 至 '.join(str(v) for v in values)
    s.table(56,1456,[318,181,200,180,294],['关卡','X','Y','Z','相接处'],[
        [k,*[interval(t) for t in v],i] for (k,v),i in zip(LIMITS.items(),[
            'P1 酆都  /  P4 黑石渡','南麓外坪与驿亭西岔','P2、P3 两洞口','P4 登舟  /  P5 换径',
            'P5 −24 至六层 −132','六层至十二层 −276','十二层至阿鼻 −430'])],44,17,(3,5))
    s.text(59,1854,'交接处取两边共用的 XY、标高和朝向。虚框只控加载，台地和崖壁仍用各区详图的边界。',17,SOFT,'start')
    s.panel(1280,1390,1128,515,'三   分批施工  /  每区入口见放样表','先核走线，再做饰面')
    for j in range(2):
        first,last=(0,7) if j==0 else (7,13)
        s.table(1301+543*j,1456,[70,99,348],['区','批次','放样范围'],[
            [f'{i+1:02}',str(WAVES[i]),ZONES[i]] for i in range(first,last)],44,17)
    s.text(1304,1854,'第十三处包含铁围关港池、地狱口及井东各层。第十殿归城郭分署，地点在南岸。',17,SOFT,'start')
    s.finish()


if __name__=='__main__':
    from 幽冥施工校验 import main
    main()
