"""核验 K8 幽冥图册。Python 3 + playwright + markdown-it-py，使用已安装的 Chrome 或 Edge。
从仓库根运行本脚本可重制 16 张原尺寸 PNG 与主册预览。传序号时仅复核对应图。
"""
from pathlib import Path
from playwright.sync_api import sync_playwright
from markdown_it import MarkdownIt
from urllib.parse import unquote, urlsplit
from hashlib import sha256
from xml.etree import ElementTree as ET
import os,sys,re,json
here=Path(__file__).resolve().parent
root=here.parents[2]
sys.path.insert(0,str(root/'技术参考'))
from 幽冥放样 import SHEETS,MAPS
bad=re.compile(r'金桥|银桥|三桥|佛道封印|镇煞封阵|封印门|520\s*龛|北阴法柱|度厄径|封阵|封闸|镇坑|佛印|双印|八卦|HL-01\b(?!-)|HL-18-01\b')
bbox="""async () => {
 await document.fonts.ready;
 const svg=document.documentElement, v=svg.viewBox.baseVal;
 const text=[...document.querySelectorAll('text')].map(e=>{
   const r=e.getBoundingClientRect();
   return {s:e.textContent,x:r.x,y:r.y,r:r.right,b:r.bottom};
 });
 const overlaps=[],clips=[],near=[];
 for(let [i,a] of text.entries()){
   if(!a.s||a.x<0||a.y<0||a.r>v.width||a.b>v.height)clips.push(a.s);
   for(let b of text.slice(i+1)){
     const dx=Math.min(a.r,b.r)-Math.max(a.x,b.x),dy=Math.min(a.b,b.b)-Math.max(a.y,b.y);
     const pair=[a.s,b.s,Math.round(a.x),Math.round(a.y),+dx.toFixed(1),+dy.toFixed(1)];
     if(dx>0&&dy>0)overlaps.push(pair);
     else if(dx>-4&&dy>-3)near.push(pair);
   }
 }
 const ends=[...svg.querySelectorAll('rect,circle,polygon,path,ellipse,polyline,line')].filter(e=>!e.closest('defs')).map(e=>e.getBoundingClientRect());
 const outside=ends.filter(r=>r.x<-.1||r.y<-.1||r.right>v.width+.1||r.bottom>v.height+.1).map(r=>[r.x,r.y,r.right,r.bottom].map(Math.round));
 return {labels:text.length,overlaps,clips,near,outside};
}"""
def digest(f):
    return sha256(f.read_bytes()).hexdigest()
def check_one(p,n):
    f=MAPS/(SHEETS[n-1]+'.svg')
    tree=ET.parse(f)
    r=tree.getroot()
    width,height=map(int,r.get('viewBox').split()[2:])
    p.set_viewport_size(dict(width=width,height=height))
    p.goto(f.as_uri())
    data=p.evaluate(bbox)
    data.update(size_px=[width,height],sha256=digest(f),svg=f.name,obsolete=bad.findall(f.read_text('utf8')))
    target=here/f'{n:02}.png'
    p.screenshot(path=target,animations='disabled')
    data['png_sha256']=digest(target)
    print(n,f.stem,data['labels'],{k:v[:12] for k,v in data.items() if k in ['overlaps','clips','outside','obsolete','near'] and v})
    return data

def browser(p):
    apps=[Path(os.environ.get(key,'C:/Program Files'))/tail for tail in ('Google/Chrome/Application/chrome.exe','Microsoft/Edge/Application/msedge.exe') for key in ('ProgramFiles','ProgramFiles(x86)','LOCALAPPDATA')]
    exe=next((f for f in apps if f.is_file()),None)
    return p.chromium.launch(executable_path=str(exe) if exe else None,headless=True,args=['--disable-gpu','--no-first-run'])
def main():
    for f in [*MAPS.glob('*.svg'),*MAPS.glob('*.md')]:
        assert not re.search(r'金桥|银桥|封印门|佛道封印|520龛|北阴法柱|度厄径|镇煞封阵',f.read_text('utf8')),f
    chosen=list(map(int,sys.argv[1:])) or list(range(1,17))
    with sync_playwright() as pw:
        b=browser(pw)
        p=b.new_page(device_scale_factor=1)
        rows=[check_one(p,n) for n in chosen]
        if not sys.argv[1:]:
            save_report(p,rows,b.version)
        b.close()
    assert all(not any(r[k] for k in ('overlaps','clips','outside','obsolete')) for r in rows)



md=MarkdownIt('commonmark').enable('table')
def slug(s):
    import unicodedata
    return ''.join(c for c in s.strip().lower() if c in ' -_' or unicodedata.category(c)[0] in 'LMN').replace(' ','-')
def headers(f):
    src=f.read_text('utf8')
    toks=md.parse(src)
    items=set(re.findall(r'<a\s+(?:name|id)="([^"]+)"',src))
    for j,t in enumerate(toks):
        if t.type=='heading_open':
            items.add(slug(''.join(c.content for c in toks[j+1].children if c.type in ('text','code_inline'))))
    return items

def check_links(f):
    src=f.read_text('utf8')
    stats=dict(relative=0,anchors=0,embedded=[],errors=[],obsolete=bad.findall(src.replace(SHEETS[14]+'.svg','')) if f.parent==MAPS else [])
    for t in md.parse(src):
        for c in t.children or []:
            if c.type not in ('link_open','image'):continue
            link=c.attrGet('href') or c.attrGet('src')
            u=urlsplit(link)
            if u.scheme or u.netloc:continue
            stats['relative']+=1
            dest=(f.parent/unquote(u.path)).resolve() if u.path else f
            if not dest.is_relative_to(root) or not dest.is_file():
                stats['errors'].append(unquote(link))
                continue
            if c.type=='image':stats['embedded'].append(dest.name)
            if u.fragment and dest.suffix=='.md':
                stats['anchors']+=1
                frag=unquote(u.fragment)
                if frag not in headers(dest) and not re.fullmatch(r'L\d+(-L\d+)?',frag):
                    stats['errors'].append(unquote(link))
    return stats

def svg_refs(f):
    tree=ET.parse(f)
    ids=[e.get('id') for e in tree.iter() if e.get('id')]
    assert len(set(ids))==len(ids),f
    refs=re.findall(r'url\(#([^)]+)\)',f.read_text('utf8'))
    for e in tree.iter():
        for k,v in e.attrib.items():
            if k.endswith('href'):
                if v.startswith('#'):refs.append(v[1:])
                else:assert (f.parent/unquote(v)).is_file(),(f,v)
    assert not set(refs)-set(ids),(f,set(refs)-set(ids))
    return len(refs)
def preview(p,f,save=False):
    content=md.render(f.read_text('utf8'))
    tmp=here/'_render_local.html'
    css='body{margin:30px auto;width:1080px;font:18px/1.7 "Microsoft YaHei";color:#203b3e}a{color:#17635e}h2{border-bottom:2px solid #17635e}img{width:100%;height:auto}table{border-collapse:collapse;width:100%;font-size:15px}td,th{border:1px solid #aaa;padding:6px}code{overflow-wrap:anywhere}'
    tmp.write_text('<!doctype html><meta charset="utf-8"><base href="'+f.parent.as_uri()+'/"><style>'+css+'</style>'+content,encoding='utf8')
    try:
        p.set_viewport_size({'width':1160,'height':980})
        p.goto(tmp.as_uri(),wait_until='load')
        figures=p.evaluate('''async()=>{await document.fonts.ready;return [...document.images].map(i=>[decodeURIComponent(i.src.split('/').pop()),i.naturalWidth,i.naturalHeight,i.alt])}''')
        assert all(w and h and alt for n,w,h,alt in figures),figures
        if save:
            p.add_style_tag(content='body{zoom:.55;margin-left:12px}')
            height=p.evaluate('document.documentElement.scrollHeight')
            p.set_viewport_size(dict(width=1160,height=height))
            p.screenshot(path=here/'主册.jpg',quality=88,clip={'x':0,'y':0,'width':630,'height':height},animations='disabled')
        return figures
    finally:
        p.goto('about:blank')
        tmp.unlink(missing_ok=True)

def save_report(p,rows,version):
    report=dict(chromium=version,svg=rows,markdown={})
    for r in rows:r['local_refs']=svg_refs(MAPS/r['svg'])
    for f in sorted(MAPS.glob('*.md')):
        d=check_links(f)
        ismain=f.name=='幽冥地理构造.md'
        figures=preview(p,f,ismain)
        assert d['embedded']==[g[0] for g in figures]
        d['rendered']=figures
        d['sha256']=digest(f)
        if ismain:
            assert [g[0] for g in figures]==[SHEETS[i]+'.svg' for i in (0,7,2,10,1)]
            raw=f.read_text('utf8')
            assert all(x+'.svg' in raw for x in SHEETS)
            assert all(m.name in raw for m in MAPS.glob('*.md') if m!=f)
        print(f.name,d['relative'],d['anchors'],len(figures),d['errors'],d['obsolete'])
        report['markdown'][f.name]=d
    assert len(report['markdown'])==7 and len(rows)==16
    report['totals']=dict(svg_labels=sum(r['labels'] for r in rows),svg_refs=sum(r['local_refs'] for r in rows),
        relative_links=sum(v['relative'] for v in report['markdown'].values()),anchors=sum(v['anchors'] for v in report['markdown'].values()),
        images=sum(len(v['rendered']) for v in report['markdown'].values()))
    print(report['totals'])
    assert not any(r['errors'] or r['obsolete'] for r in report['markdown'].values())
    assert all(not any(r[k] for k in ('overlaps','clips','outside','obsolete','near')) for r in rows)
    (here/'复核结果.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf8',newline='\n')
if __name__=='__main__':main()
