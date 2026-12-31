"""幽冥 16 张 SVG 的纸面图例与米制图框，标准库。所有文字保留为可检索的 text。"""
from html import escape
from math import cos,sin,pi,hypot
from xml.etree import ElementTree as ET
from 幽冥放样 import MAPS,SHEETS,point,area

INK='#203b3e'
SOFT='#49615e'
HAIR='#a7ada0'
GRID='#d8d9cc'
PAPER='#f7f4ea'
WHITE='#fffdf5'
RUST='#983e30'
TEAL='#19635f'
GOLD='#a66d31'
AMBER='#dda95e'
STONE='#87968a'
MIST='#e4eae3'
WATER='#719ca1'
DEEPW='#244550'
WALL='#485454'
FLOOR='#f1e3c9'
WOOD='#aa7953'
ROAD='#efd6a5'
RED='#a23932'
DARK='#282635'
BLOOD='#8e2f35'
MUD='#432d44'
FIRE='#e17d3e'
ICE='#7eabb6'
INDIGO='#43566d'
FONT="'Microsoft YaHei','Noto Sans CJK SC','PingFang SC',sans-serif"
TIT="'SimSun','Songti SC','Noto Serif CJK SC','Microsoft YaHei',serif"
def f(n):
    return f'{n:.3f}'.rstrip('0').rstrip('.') if isinstance(n,float) else str(n)
def pair(pt):
    return f(pt[0])+','+f(pt[1])
def attr(col,edge,sw,extra):
    return f'fill="{col}" stroke="{edge}" stroke-width="{f(sw)}" {extra}'.rstrip()
class Sheet:
    def __init__(self,index,code,title,caption,w=1680,h=1220,color=TEAL):
        self.idx,self.w,self.h,self.color=index,w,h,color
        self.s=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" role="img" aria-labelledby="title desc" stroke-linejoin="round" stroke-linecap="round">',
                f'<title id="title">{escape(title)}</title><desc id="desc">{escape(caption)}</desc>',
                '''<defs>
<pattern id="basalt" width="17" height="17" patternUnits="userSpaceOnUse"><rect width="17" height="17" fill="#65716c"/><path d="M-1 1L1 -1M0 17L17 0M16 18L18 16" stroke="#819088" stroke-width="1.1"/></pattern>
<pattern id="cliff" width="23" height="19" patternUnits="userSpaceOnUse"><rect width="23" height="19" fill="#34434a"/><path d="M0 6L8 4 14 10 23 7M8 4L11 0M14 10L12 19" stroke="#526069" stroke-width="1.3" fill="none"/></pattern>
<pattern id="mud" width="53" height="38" patternUnits="userSpaceOnUse"><rect width="53" height="38" fill="#39283d"/><path d="M0 8L14 5 29 17 46 13 53 8M14 5L16 0M29 17L16 38M46 13L50 22 42 35" stroke="#765167" stroke-width="1.4" fill="none"/></pattern>
<pattern id="iron" width="10" height="10" patternUnits="userSpaceOnUse"><rect width="10" height="10" fill="#3c3639"/><path d="M2 0V10M7 0V10" stroke="#645252"/></pattern>
<pattern id="net" width="24" height="18" patternUnits="userSpaceOnUse"><path d="M0 0L24 18M0 18L24 0" stroke="#171d22" fill="none" stroke-width="1.45"/></pattern>
<linearGradient id="red" x2="0" y2="1"><stop stop-color="#72252e"/><stop offset=".55" stop-color="#bb443b"/><stop offset="1" stop-color="#732534"/></linearGradient>
<radialGradient id="well"><stop stop-color="#0c1720"/><stop offset=".7" stop-color="#202f3d"/><stop offset="1" stop-color="#424f57"/></radialGradient>
<radialGradient id="ember"><stop stop-color="#ffcb6e"/><stop offset=".6" stop-color="#c24b2d"/><stop offset="1" stop-color="#63282b"/></radialGradient>
</defs>''']
        self.rect(0,0,w,h,PAPER)
        self.rect(0,0,w,9,color)
        self.rect(34,27,124,48,color,r=3)
        self.text(96,51,code,18,WHITE,bold=True)
        self.text(178,51,title,32,INK,'start',True,serif=True)
        self.text(w-34,52,caption,16,SOFT,'end')
        self.line(34,90,w-34,90,HAIR,1.3)
        self.line(34,h-48,w-34,h-48,HAIR,1.2)
        self.text(35,h-25,'K8   /   幽冥舆图     ·     2026.12.30',15,SOFT,'start')
        self.text(w-35,h-25,f'地理修订  V2     /     {index+1:02}   —   16',15,SOFT,'end')
    def rect(self,x,y,w,h,c='none',st='none',sw=1,r=0,extra=''):
        assert w>=0 and h>=0
        self.s.append(f'<rect x="{f(x)}" y="{f(y)}" width="{f(w)}" height="{f(h)}" rx="{f(r)}" {attr(c,st,sw,extra)}/>')
    def circle(self,x,y,r,c='none',st='none',sw=1,extra=''):
        self.s.append(f'<circle cx="{f(x)}" cy="{f(y)}" r="{f(r)}" {attr(c,st,sw,extra)}/>')
    def ellipse(self,x,y,rx,ry,c,st='none',sw=1,extra=''):
        self.s.append(f'<ellipse cx="{f(x)}" cy="{f(y)}" rx="{f(rx)}" ry="{f(ry)}" {attr(c,st,sw,extra)}/>')
    def poly(self,pts,c='none',st='none',sw=1,extra=''):
        self.s.append(f'<polygon points="{" ".join(map(pair,pts))}" {attr(c,st,sw,extra)}/>')
    def path(self,d,c='none',st='none',sw=1,extra=''):
        self.s.append(f'<path d="{d}" {attr(c,st,sw,extra)}/>')
    def line(self,x,y,u,v,st=INK,sw=1,dash='',alpha=1):
        self.pl([(x,y),(u,v)],st,sw,dash,alpha)
    def pl(self,pts,st=INK,sw=1,dash='',alpha=1):
        self.s.append(f'<polyline points="{" ".join(map(pair,pts))}" fill="none" stroke="{st}" stroke-width="{f(sw)}" stroke-dasharray="{dash or "none"}" opacity="{f(alpha)}"/>')
    def text(self,x,y,label,sz=16,c=INK,align='middle',bold=False,halo=None,serif=False):
        surround=f'paint-order="stroke" stroke="{halo}" stroke-width="4.2"' if halo else ''
        self.s.append(f'<text x="{f(x)}" y="{f(y)}" font-family="{TIT if serif else FONT}" font-size="{sz}" fill="{c}" font-weight="{700 if bold else 400}" text-anchor="{align}" dominant-baseline="central" {surround}>{escape(str(label))}</text>')
    def arrow(self,pts,st=RUST,sw=2.5,dash='',tip=10):
        self.pl(pts,st,sw,dash)
        (x,y),(u,v)=pts[-2:]
        l=hypot(u-x,v-y)
        dx,dy=(u-x)*tip/l,(v-y)*tip/l
        self.poly([(u,v),(u-dx-dy*.42,v-dy+dx*.42),(u-dx+dy*.42,v-dy-dx*.42)],st)
    def panel(self,x,y,w,h,title,note='',shade=WHITE):
        self.rect(x,y,w,h,shade,HAIR,1.1,5)
        self.rect(x+1,y+1,w-2,43,MIST,r=4)
        self.rect(x+1,y+1,5,43,self.color)
        self.text(x+18,y+22,title,19,self.color,'start',True)
        if note:self.text(x+w-16,y+23,note,14,SOFT,'end')
    def lines(self,x,y,lines,dy=28,sz=16,c=INK):
        for j,s in enumerate(lines):
            if isinstance(s,tuple):self.text(x,y+dy*j,s[0],sz,s[1],'start',True)
            elif s:self.text(x,y+dy*j,s,sz,c,'start')
    def table(self,x,y,widths,head,rows,rh=32,sz=15,high=()):
        for j,row in enumerate([head]+list(rows)):
            t=y+j*rh
            col=self.color if not j else ('#f5ddc6' if j in high else ('#eeeee4' if j%2 else WHITE))
            self.rect(x,t,sum(widths),rh,col)
            u=x
            assert len(row)==len(widths),(row,widths)
            for i,(w,s) in enumerate(zip(widths,row)):
                self.text(u+9,t+rh/2,s,sz,WHITE if not j else (RUST if j in high else (self.color if i==0 else INK)),'start',not j or i==0)
                if i:self.line(u,t,u,t+rh,WHITE if not j else GRID,1)
                u+=w
        self.line(x,y+(j+1)*rh,x+sum(widths),y+(j+1)*rh,HAIR,1)
    def dim(self,x,y,u,v,txt,sz=14,c=SOFT):
        self.line(x,y,u,v,c,1.1)
        for a,b in [(x,y),(u,v)]:
            self.line(a-4,b+4,a+4,b-4,c,1.4)
        if y==v:self.text((x+u)/2,y-12,txt,sz,c,halo=WHITE)
        else:self.text(x+9,(y+v)/2,txt,sz,c,'start',halo=WHITE)
    def bar(self,x,y,scale,m=10):
        for i in range(2):
            self.rect(x+scale*m*i/2,y,m*scale/2,5,INK if i==0 else PAPER,INK)
        self.text(x,y+17,'0',13,SOFT)
        self.text(x+m*scale,y+17,str(m)+' m',13,SOFT)
    def pin(self,x,y,n,col=TEAL,r=12,sz=13):
        self.circle(x,y,r,col,WHITE,1.3)
        self.text(x,y,n,sz,WHITE,bold=True)
    def hill(self,x,y,k=1,c='#85998e'):
        self.poly([(x+k*i,y+k*j) for i,j in [(-26,11),(-12,-7),(-7,-3),(2,-19),(16,0),(20,-4),(31,11)]],c)
        self.poly([(x+k*i,y+k*j) for i,j in [(-8,10),(2,-19),(8,5),(12,11)]],'#b0bdae')
    def wave(self,x,y,k=1,c='#e0efea'):
        self.path(f'M{f(x-k*18)} {f(y)}q{f(k*5)} {f(-k*5)} {f(k*10)} 0 t{f(k*10)} 0 t{f(k*10)} 0','none',c,1.5)
    def finish(self):
        raw='\n'.join(self.s+['</svg>'])+'\n'
        ET.fromstring(raw)
        (MAPS/(SHEETS[self.idx]+'.svg')).write_text(raw,encoding='utf8',newline='\n')
        return raw

class Plan:
    def __init__(self,s,x,y,k,xmin=0,ymin=0):
        self.s,self.k=s,k
        self.x,self.y=x-k*xmin,y-k*ymin
    def p(self,x,y,*_):
        return self.x+x*self.k,self.y+y*self.k
    def pts(self,seq):
        return [self.p(*q) for q in seq]
    def box(self,b,c=FLOOR,st=SOFT,sw=1.5,r=0,extra=''):
        x,y,u,v=b
        self.s.rect(*self.p(x,y),self.k*(u-x),self.k*(v-y),c,st,sw,r,extra)
    def rec(self,x,y,w,d,*args,**kw):
        self.box(area((x,y),w,d),*args,**kw)
    def dot(self,x,y,r,*a,**kw):
        self.s.circle(*self.p(x,y),r*self.k,*a,**kw)
    def line(self,x,y,u,v,*a,**kw):
        self.s.line(*self.p(x,y),*self.p(u,v),*a,**kw)
    def pl(self,pts,*a,**kw):
        self.s.pl(self.pts(pts),*a,**kw)
    def poly(self,pts,*a,**kw):
        self.s.poly(self.pts(pts),*a,**kw)
    def arrow(self,pts,*a,**kw):
        self.s.arrow(self.pts(pts),*a,**kw)
    def tag(self,x,y,label,sz=15,c=INK,bold=True,halo=WHITE,align='middle'):
        self.s.text(*self.p(x,y),label,sz,c,align,bold,halo)
    def pin(self,x,y,*args,**kw):
        self.s.pin(*self.p(x,y),*args,**kw)
    def road(self,pts,w=4,c=ROAD,edge='#b99b72'):
        self.pl(pts,edge,w*self.k+1.6)
        self.pl(pts,c,w*self.k)
    def grid(self,x1,y1,x2,y2,step,labels=True):
        for x in range(x1,x2+1,step):
            self.line(x,y1,x,y2,GRID,1,'3 5')
            if labels:self.tag(x,y1-17/self.k,x,12,SOFT,False,None)
        for y in range(y1,y2+1,step):
            self.line(x1,y,x2,y,GRID,1,'3 5')
            if labels:self.tag(x1-17/self.k,y,y,12,SOFT,False,None,'end')
    def stair(self,b,n,direction='y',c=FLOOR,edge='#9e8058'):
        self.box(b,c,edge,1)
        x,y,u,v=b
        for j in range(1,n):
            t=j/n
            if direction=='y':self.line(x,y+t*(v-y),u,y+t*(v-y),edge,.8)
            else:self.line(x+t*(u-x),y,x+t*(u-x),v,edge,.8)
    def room(self,b,doors='南',gap=3.2,thick=.5,c=FLOOR,wall=WALL,door_x=None):
        x,y,u,v=b
        self.box(b,c,'none')
        for d,(a,l,p,q) in zip('北东南西',[(x,y,u,y+thick),(u-thick,y,u,v),(x,v-thick,u,v),(x,y,x+thick,v)]):
            if d not in doors:
                self.box((a,l,p,q),wall,'none')
                continue
            if d in '南北':
                mid=(a+p)/2 if door_x is None else door_x
                self.box((a,l,mid-gap/2,q),wall,'none')
                self.box((mid+gap/2,l,p,q),wall,'none')
                for side in (-1,1):self.dot(mid+side*gap/2,(l+q)/2,thick*.65,RUST)
            else:
                mid=(l+q)/2
                self.box((a,l,p,mid-gap/2),wall,'none')
                self.box((a,mid+gap/2,p,q),wall,'none')
                for side in (-1,1):self.dot((a+p)/2,mid+side*gap/2,thick*.65,RUST)
    def arc(self,c,r,a,b,st,sw=1,dash='',n=128):
        self.pl([point(c,r,a+(b-a)*j/n) for j in range(n+1)],st,sw,dash)
    def sector(self,c,ri,ro,a,b,fill,edge='none',sw=1,n=100):
        seq=[a+(b-a)*j/n for j in range(n+1)]
        self.poly([point(c,ro,t) for t in seq]+[point(c,ri,t) for t in reversed(seq)],fill,edge,sw)
    def obj(self,a,c=WOOD,edge=SOFT,sw=1):
        x,y,_=a['world_m']
        w,d,_=[v/1000 for v in a['size_mm']]
        t=a['yaw_deg']*pi/180
        self.poly([(x+i*cos(t)-j*sin(t),y+i*sin(t)+j*cos(t)) for i,j in area_points(w,d)],c,edge,sw)
def area_points(w,d):
    return [(-w/2,-d/2),(w/2,-d/2),(w/2,d/2),(-w/2,d/2)]
