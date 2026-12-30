#!/usr/bin/env python3
"""天宫全境合拢。Python 3.10+ 标准库，按脚本位置定位仓库。

无参数重验总控、六区和图文，只更新全境数组。--check 连该数组也只读。
加 --edge 重做七套原幅渲染、旧图补标及主文档实测。截图只进系统临时目录。
"""
from __future__ import annotations

import argparse
from collections import Counter
from decimal import Decimal
from functools import lru_cache
import html
import json
import math
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
from urllib.parse import unquote, urlsplit
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True
import 天宫总控校验 as control
from 天宫总控校验 import Invalid, require

ROOT = control.ROOT
MAPS = ROOT / '天宫舆图'
TECH = ROOT / '技术参考'
MAIN = MAPS / '天宫布局与星官.md'
GEOGRAPHY = ROOT / '地理架构.md'
MERGED = TECH / '天宫施工物件清册_全境.json'
ZONES = tuple('TG-' + letter for letter in 'ABCDEF')
PLATES = dict(zip(ZONES, (4, 5, 4, 4, 4, 4)))
OLD = (
    '钟山天庭总图', '紫微垣内宫图', '三台地势剖面图', '太微垣朝堂图', '通明殿布局详图',
    '天市垣坊市图', '梁坊街巷图', '贯索监院图', '天纪官署图', '西北天门与瑶池图',
    '天厩驿与御马监布局图', '御马监内部布局图', '瑶池宫整体布局图', '瑶池宫三阁布局图',
    '瑶池宫北廊图', '蟠桃园整体布局图', '蟠桃园水系与桃林图', '束木山区域地形图',
    '蛟龙山区域地形图', '蛟龙山西段布局详图', '劲草山区域地形图', '平邪山区域地形图',
    '蛟龙山七宿图',  # V1 历史图，单列，不作现行放样依据。
)
EXTRA = (
    '地理架构.md', '考据资料/离恨天兜率宫选址与形制考据.md',
    '考据资料/九天应元府与财部正署星官选址考据.md', '人物设定/03_钟山天庭.md',
    '跨阶段设计记录/地理人物冻结与组织秩序.md', '跨阶段设计记录/西天/总览.md',
    '制作人审美档案/裁决案例库.md', '制作人审美档案/审核记录/天宫UE5总控_V1.md',
    '制作人审美档案/审核记录/天宫地理构造_UE5施工_V1.md',
)
SITES = {'B_LEI': 'TG-B-005', 'C_CAI': 'TG-C-002', 'E_DOU': 'TG-E-004'}
MARKS = {
    '钟山天庭总图': {'tg-lei': '九天应元府', 'tg-cai': '玄坛正署', 'tg-cloud': '云门（通兜率宫）'},
    '太微垣朝堂图': {'tg-lei': '九天应元府'},
    '天市垣坊市图': {'tg-cai': '玄坛正署'},
}


def read(path):
    return path.read_text(encoding='utf-8-sig')


def exact_float(token):
    # 避免输入的小数先被 JSON 转为浮点数、恰好舍入回合法毫米格。
    value = float(token)
    require(math.isfinite(value) and Decimal(str(value)) == Decimal(token), 'PRECISION', token)
    return value


def load(path):
    return json.loads(read(path), object_pairs_hook=control.unique,
                      parse_float=exact_float, parse_constant=exact_float)


def sheets(zone):
    return [f'{zone}-{k:03}' for k in range(1, PLATES[zone] + 1)]


def verify_zone(w, zone, rows):
    """总控负责 Schema、整数毫米和地标引用。另核分片归属、层、图号及三址。"""
    require(isinstance(rows, list) and rows, 'ARRAY', zone)
    control.check_objects(w, rows)
    levels = w.zones[zone]['sublevels']
    for obj in rows:
        require(obj['zone'] == zone, 'SHARD', (zone, obj['id']))
        require(obj['sublevel'] in w.levels and obj['sublevel'] in levels, 'LEVEL', obj['id'])
        require(obj['sheet'] in sheets(zone), 'SHEET', (obj['id'], obj['sheet']))
        if obj['building'] in SITES:
            require(obj['sheet'] == SITES[obj['building']], 'SITE_SHEET', obj['id'])


def collect(w):
    require(set(w.zones) == set(ZONES), 'ZONES', w.zones.keys())
    special = set(SITES) | {'B_TONG', 'E_PEAR', 'E_PAL'}
    require(special <= set(w.d['no_star']) and
            all(w.lm.get(k, {}).get('star_marker') is False for k in special), 'NO_STAR', special)
    all_rows = []
    for zone in ZONES:
        part = w.zones[zone]
        file = TECH / f'天宫施工物件清册_{zone}.json'
        require(file == ROOT / part['objects'], 'SOURCE', zone)
        rows = load(file)
        verify_zone(w, zone, rows)
        ids = set(re.findall(w.d['object_schema']['properties']['id']['pattern'].strip('^$'),
                             read(ROOT / part['manual'])))
        require(ids == {o['id'] for o in rows}, 'MANUAL_IDS', zone)
        counts = Counter(o['sheet'] for o in rows)
        require(set(counts) == set(sheets(zone)), 'COVERAGE', counts)
        print(f'{zone}  {len(rows)} 件  {len(set(o["building"] for o in rows))} 地标  '
              + '  '.join(f'{k}={counts[k]}' for k in sheets(zone)))
        all_rows.extend(rows)  # 区号升序，每区保留生成器与分册原次序。
    control.check_objects(w, all_rows)  # 共用一次 ID 集合，跨片重号不可被覆盖。
    levels = Counter(o['sublevel'] for o in all_rows)
    buildings = Counter(o['building'] for o in all_rows)
    require(set(levels) == set(w.levels) and set(buildings) == set(w.lm),
            'COVERAGE', (set(w.levels) - levels.keys(), set(w.lm) - buildings.keys()))
    print('子关卡  ' + '  '.join(f'{k}={levels[k]}' for k in w.levels))
    print('三处新址  ' + '  '.join(f'{k}={buildings[k]}' for k in SITES))
    print(f'PASS 全境 {len(all_rows)} 件 / {len(buildings)} 处地标 / {len(levels)} 层 / '
          f'{3 * len(all_rows)} 轴  ID 重号 0  最大残差 0 mm')
    return all_rows


def check_rejections(w, row):
    """每次仅改一个条件，必须命中指定断言。反例不写入片区清册。"""
    zone = row['zone']
    tests = (
        ('OBJECT_ID', zone, [row, row.copy()]),
        ('OBJECT_KEYS', zone, [dict(row, extra=1)]),
        ('SHARD', 'TG-B', [row]),
        ('SHEET', zone, [dict(row, sheet=zone + '-999')]),
        ('ENUM', zone, [dict(row, sublevel='L_TG_Missing')]),
        ('OBJECT_REF', zone, [dict(row, sublevel='L_TG_DouShuai')]),
        ('OBJECT_PARENT', zone, [dict(row, building='A_MISSING')]),
        ('OBJECT_MM', zone, [dict(row, local_m=[row['local_m'][0] + .001, *row['local_m'][1:]])]),
        ('GRID', zone, [dict(row, local_m=[.0001, *row['local_m'][1:]])]),
    )
    for expected, source, objects in tests:
        try:
            verify_zone(w, source, objects)
        except Invalid as exc:
            require(exc.code == expected, 'WRONG_REJECTION', (expected, exc))
        else:
            raise Invalid('MISSED_REJECTION', expected)
    print(f'PASS 合拢反例 {len(tests)}/{len(tests)}（与七套脚本分计）')


def publish(rows, check):
    # 每件单独一行。先比对，不以重新生成掩盖 --check 漂移。
    body = '[\n' + ',\n'.join('  ' + json.dumps(o, ensure_ascii=False, allow_nan=False,
                                               separators=(',', ':')) for o in rows) + '\n]\n'
    require(not MERGED.is_symlink(), 'TARGET', MERGED)
    if not MERGED.is_file() or read(MERGED) != body:
        require(not check, 'DRIFT', MERGED)
        with tempfile.TemporaryDirectory(dir=TECH, prefix='.tg-merge-') as name:
            candidate = Path(name) / MERGED.name
            candidate.write_bytes(body.encode('utf-8'))
            require(load(candidate) == rows, 'MERGE', candidate)
            candidate.replace(MERGED)
        print('已生成', MERGED.relative_to(ROOT))
    require(load(MERGED) == rows, 'MERGE', MERGED)
    print('PASS 全境纯数组逐件回读一致')


def verify_xml():
    files = {MAPS / (key + '.svg') for key in OLD} | {control.ATLAS}
    for zone in ZONES:
        files.update(MAPS / zone / (key + '.svg') for key in sheets(zone))
    found = set(MAPS.rglob('*.svg'))
    require(found == files, 'SVG_LIST', (files - found, found - files))
    for path in sorted(found):
        try:
            root = ET.parse(path).getroot()
        except ET.ParseError as exc:
            raise Invalid('XML', f'{path} {exc}') from exc
        require(root.tag == '{http://www.w3.org/2000/svg}svg', 'SVG', path)
        if path.stem in MARKS:
            desc = root.findtext('{*}desc', '')
            for key, label in MARKS[path.stem].items():
                group = root.findall(f".//{{*}}g[@id='{key}']")
                require(len(group) == 1 and label in desc and
                        [''.join(x.itertext()) for x in group[0].iterfind('.//{*}text')] == [label],
                        'MAP_SITE', (path, key))
                for node in group[0].iter():
                    require(node.tag.split('}')[-1] in ('g', 'title', 'text', 'tspan', 'path', 'rect')
                            and 'star' not in node.get('class', '').lower(), 'MAP_STAR', (path, key))
    print(f'PASS XML {len(found)}/{len(files)}（既有 {len(OLD)}、总控 1、分片 {sum(PLATES.values())}）')


def run(script, *args):
    cmd = [sys.executable, '-B', '-X', 'utf8', str(script), '--check', *args]
    print('\n>>>', script.name, '--check', *args, flush=True)
    subprocess.run(cmd, cwd=ROOT, check=True, env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1',
                                                       PYTHONUTF8='1'))


# 现行图册均用内联 Markdown 链接，B、F 手册另有显式 HTML 锚。
LINK = re.compile(r'(!?)\[([^\]\n]*)\]\(\s*(<[^>\n]+>|(?:[^()\s]|\([^()\n]*\))+)'
                  r'(?:\s+["\x27][^"\x27\n]*["\x27])?\s*\)')
TAG = re.compile(r'<(img|a)\b[^>]*?\b(?:src|href)\s*=\s*["\x27]([^"\x27]+)["\x27]', re.I)
ANCHOR = re.compile(r'<[a-zA-Z]+\b[^>]*?\b(?:id|name)=["\x27]([^"\x27]+)["\x27]')
CODE = re.compile(r'(?ms)^ {0,3}(`{3,}|~{3,})[^\n]*\n.*?^ {0,3}\1\s*$|<!--.*?-->')


@lru_cache(maxsize=None)
def anchors(path):
    if path.suffix.lower() == '.svg':
        return {e.get('id') for e in ET.parse(path).iter() if 'id' in e.attrib}
    text = CODE.sub('', read(path))
    result = set(ANCHOR.findall(text))
    for line in re.findall(r'^#{1,6}\s+([^\n]+)', text, re.M):
        title = re.sub('<[^>]*>', '', LINK.sub(r'\2', line).strip())
        slug = re.sub(r'[^\w -]', '', html.unescape(title).lower()).replace(' ', '-')
        key, n = slug, 0
        while key in result:
            n += 1
            key = f'{slug}-{n}'
        result.add(key)
    return result


def references(path):
    text = CODE.sub(lambda m: '\n' * m[0].count('\n'), read(path))
    for number, line in enumerate(text.splitlines(), 1):
        links = list(LINK.finditer(line))
        # 无法拆解的写法也报行号，避免格式写错后静默少验。
        require(len(links) == line.count(']('), 'MARKDOWN', f'{path}:{number} {line[:150]}')
        for m in links:
            yield number, bool(m[1]), m[2], m[3].strip('<>')
        for m in TAG.finditer(line):
            yield number, m[1].lower() == 'img', '', m[2]


def local_target(doc, dest):
    url = urlsplit(html.unescape(dest))
    if url.scheme in ('http', 'https', 'mailto') or dest.startswith('//'):
        return None
    require(not url.scheme and not url.netloc, 'URL', dest)
    rel = unquote(url.path)
    # 先作词法归一，只接受仓库内路径。Windows 下也检查文件名大小写。
    path = Path(os.path.abspath(doc.parent / rel)) if rel else doc
    require(path.is_relative_to(ROOT) and not Path(rel).is_absolute(), 'PATH', dest)
    for parent in path.relative_to(ROOT).parents:
        require(not (ROOT / parent).is_symlink(), 'SYMLINK', dest)
    require(not path.is_symlink() and path.exists(), 'MISSING', dest)
    require(path.is_dir() or path.stat().st_size, 'EMPTY', dest)
    folder = ROOT
    for part in path.relative_to(ROOT).parts:
        require(part in names(folder), 'CASE', dest)
        folder /= part
    if url.fragment:
        require(unquote(url.fragment) in anchors(path), 'ANCHOR', dest)
    return path


@lru_cache(maxsize=None)
def names(folder):
    return {p.name for p in folder.iterdir()}


def verify_links(w):
    docs = sorted(MAPS.glob('*.md')) + [ROOT / name for name in EXTRA]
    errors = []
    internal = images = fragments = 0
    links, embeds = {}, {}
    for doc in docs:
        links[doc], embeds[doc] = set(), []
        for line, image, label, dest in references(doc):
            try:
                target = local_target(doc, dest)
                if target is None:
                    continue
                links[doc].add(target)
                if image:
                    require(target.is_file(), 'IMAGE', dest)
                    embeds[doc].append(target)
                    images += 1
                internal += 1
                fragments += int('#' in dest)
            except (Invalid, OSError, ValueError) as exc:
                errors.append(f'{doc.relative_to(ROOT)}:{line} {exc}')
    require(not errors, 'LINKS', '\n' + '\n'.join(errors))
    print(f'PASS Markdown {len(docs)} 份 / 内部引用 {internal}（内嵌图 {images}、锚点 {fragments}）'
          ' / 断链 0')
    require(Counter(embeds[MAIN]) == Counter([control.ATLAS, *(MAPS / (k + '.svg') for k in OLD)]),
            'MAIN_IMAGES', MAIN)
    require(embeds[control.SPEC] == [control.ATLAS], 'CONTROL_EMBED', control.SPEC)
    require({MERGED, ROOT / EXTRA[-1], ROOT / EXTRA[-2]} <= links[control.SPEC], 'INDEX_LINK', control.SPEC)
    spec = read(control.SPEC)
    require('![天宫世界 UE5 总控与坐标分区图](天宫UE5总控与坐标分区图.svg)' in read(MAIN),
            'CONTROL_TITLE', MAIN)
    counts = Counter(o['sheet'] for o in load(MERGED))
    index = re.findall(r'\[(TG-[A-F]-\d{3}[^\]]*)\]\((TG-[^()]+\.svg)\)\s*\|\s*([\d,]+)\s*\|', spec)
    expected = []
    for zone in ZONES:
        manual = ROOT / w.zones[zone]['manual']
        drawings = [MAPS / zone / (key + '.svg') for key in sheets(zone)]
        require(embeds[manual] == drawings, 'BOOK_IMAGES', manual)
        for _, img, title, target in references(manual):
            if img:
                sheet = Path(target).stem
                require(title.split()[0] == sheet, 'SHEET_TITLE', (manual, title))
                expected.append((title.split(), target, f'{counts[sheet]:,}'))
        require(set(drawings) <= links[control.SPEC], 'INDEX', zone)
        for doc in (MAIN, GEOGRAPHY, control.SPEC):
            require(manual in links[doc], 'BOOK_LINK', (doc.name, zone))
    require([(name.split(), path, n) for name, path, n in index] == expected, 'INDEX_ROWS', control.SPEC)
    require(control.SPEC in links[MAIN] & links[GEOGRAPHY], 'SPEC_LINK', control.SPEC)
    print('PASS 主文 23 旧图（含历史 1）+ 总控 1，规范 26 图索引，六册 25 图直嵌')
    return embeds


# 旧图使用多段曲线、引用图元与平移分组。以 Edge 布局后的屏幕坐标
# 量每行字框。移除文字的内存副本按两倍分辨率复绘，检查字框内的可见轮廓。
# 保留图层次序，避免把被院面遮住的底层线、道路填色误认作压字。
MAP_QA = r"""
const svg = document.querySelector('svg'), page = svg.getBoundingClientRect()
const groups = Array.from(svg.querySelectorAll('#tg-cloud,#tg-lei,#tg-cai'))
const changed = groups.map(e=>e.getBoundingClientRect())
const intersects = (a,b,p=0)=>a.left<b.right+p && a.right>b.left-p &&
                              a.top<b.bottom+p && a.bottom>b.top-p
const pen=document.createElement('canvas').getContext('2d')
const labels = Array.from(svg.querySelectorAll('text'), el=>{
    const r=el.getBoundingClientRect(), b=el.getBBox(), m=el.getScreenCTM()
    const lines=[],em=[]
    const font=getComputedStyle(el)
    pen.font=font.fontWeight+' '+font.fontSize+' '+font.fontFamily
    for(let i=0;i<el.getNumberOfChars();i++){
        const c=el.getExtentOfChar(i)
        const a=new DOMPoint(c.x,c.y).matrixTransform(m)
        const d=new DOMPoint(c.x+c.width,c.y+c.height).matrixTransform(m)
        em.push({left:a.x,top:a.y,right:d.x,bottom:d.y})
        const u=el.getStartPositionOfChar(i), metric=pen.measureText(el.textContent[i])
        const top=new DOMPoint(c.x,u.y-metric.actualBoundingBoxAscent).matrixTransform(m)
        const bottom=new DOMPoint(c.x,u.y+metric.actualBoundingBoxDescent).matrixTransform(m)
        if (metric.actualBoundingBoxAscent+metric.actualBoundingBoxDescent>0)
            lines.push({left:a.x,top:top.y,right:d.x,bottom:bottom.y})
    }
    return {name:el.textContent,r,em,lines,newSite:groups.some(g=>g.contains(el)),
            valid:b.width>0 && b.height>0 && el.getComputedTextLength()>0 && r.height>0}
})
const landmarks={
    '钟山天庭总图':['西北天门','瑶池','西渡','太微垣','北门','南市','市楼','天市垣','天市南门'],
    '太微垣朝堂图':['东太阴门','东路往房宿','上将','次将','郎将','东太阳门','封墙'],
    '天市垣坊市图':['宋坊','宋','南海坊','南海','南门内街','天市南门','市楼','车肆']
}
const adjacent=landmarks[svg.querySelector('title').textContent.split(' · ')[0]]
const near=labels.filter(t=>changed.some(a=>intersects(a,t.r,40))||adjacent.includes(t.name))
const bare=svg.cloneNode(true), ink=svg.cloneNode(true)
ink.querySelectorAll('path,rect,line,circle,ellipse,polyline,polygon,use').forEach(n=>n.remove())
ink.querySelectorAll('text').forEach(n=>n.style.stroke='none')
bare.querySelectorAll('text').forEach((n,i)=>{
    const s=getComputedStyle(svg.querySelectorAll('text')[i])
    if(s.stroke==='none') n.remove()
    else n.style.fill=s.stroke
})
const scale=2, w=page.width*scale, h=page.height*scale
async function raster(copy){
    copy.setAttribute('width',w)
    copy.setAttribute('height',h)
    const im=new Image()
    im.src='data:image/svg+xml;charset=utf-8,'+encodeURIComponent(new XMLSerializer().serializeToString(copy))
    await im.decode()
    const canvas=document.createElement('canvas')
    canvas.width=w
    canvas.height=h
    const ctx=canvas.getContext('2d',{willReadFrequently:true})
    ctx.drawImage(im,0,0)
    return ctx
}
const ctx=await raster(bare), glyph=await raster(ink)
// 天市旧“天市南门”跨在 45/42 px 的两层路面铺色上。单列铺色，框墙仍逐一验。
// 仅在复核旧字时去除宽路带，新增署名字框连路带也不允许相交。
const surf=bare.cloneNode(true)
const pavement=surf.querySelectorAll('#streets path[stroke-width="45"],#streets path[stroke-width="42"]')
pavement.forEach(n=>n.remove())
const outlines=pavement.length?await raster(surf):ctx
const crosses=(r,strict,layer)=>{
    const x=Math.ceil((r.left-page.left)*scale), y=Math.ceil((r.top-page.top)*scale)
    const dx=Math.floor((r.right-page.left)*scale)-x,dy=Math.floor((r.bottom-page.top)*scale)-y
    if(dx<=0 || dy<=0) return true
    const pixels=layer.getImageData(x,y,dx,dy).data
    // 新字逐字符验整个排版框。旧字保留原描边底衬，并按实际着墨区域验底图。
    const alpha=strict?null:glyph.getImageData(x,y,dx,dy).data
    let first=-1
    for(let i=0;i<pixels.length;i+=4){
        if(alpha && alpha[i+3]<64) continue
        if(first<0) first=i
        for(let k=0;k<4;k++) if(Math.abs(pixels[i+k]-pixels[first+k])>16) return true
    }
    return false
}
const clips=[], overlaps=[], lines=[], roadText=[]
for(const t of near){
    const r=t.r
    if(!t.valid||r.left<page.left||r.right>page.right||r.top<page.top||r.bottom>page.bottom)
        clips.push(t.name)
    for(const u of labels) if(t!==u && intersects(r,u.r) &&
        (t.newSite||u.newSite||t.lines.some(a=>u.lines.some(b=>intersects(a,b))))) overlaps.push([t.name,u.name])
    if(t.em.some(r=>crosses(r,t.newSite,ctx))){
        if(!t.newSite && outlines!==ctx && !t.em.some(r=>crosses(r,false,outlines))) roadText.push(t.name)
        else lines.push(t.name)
    }
}
const bounds=near.map(t=>[t.name,...['left','top','right','bottom'].map(k=>+t.r[k].toFixed(2))])
return {texts:labels.length,sites:near.filter(t=>t.newSite).map(t=>t.name),bounds,clips,overlaps,lines,roadText}
"""

BOOK_QA = r"""
document.querySelectorAll('details').forEach(e=>e.open=true)
const images=Array.from(document.images)
await Promise.all(images.map(e=>e.decode()))
return {images:images.map(e=>[e.getAttribute('src'), e.alt, e.naturalWidth, e.naturalHeight,
                               e.getBoundingClientRect().width]), overflow:document.body.scrollWidth>innerWidth}
"""


def edge_page(directory, body, code, width, height):
    page = directory / 'check.html'
    script = """
    addEventListener('load', async () => {
        await document.fonts.ready
        const payload=await (async()=>{""" + code + """})()
        const pre=document.createElement('pre')
        pre.id='qa'
        pre.textContent=JSON.stringify({...payload,ua:navigator.userAgent,fonts:document.fonts.status})
        document.body.replaceChildren(pre)
    })
    """
    page.write_text('<!doctype html><meta charset="utf-8"><style>body{margin:0}</style>' +
                    body + '<script>' + script + '</script>', encoding='utf-8')
    dom = control.run_edge(directory, page, '--allow-file-access-from-files',
                           f'--window-size={width},{height}', '--virtual-time-budget=8000', '--dump-dom')
    match = re.search(r'<pre id="qa">(.*?)</pre>', dom, re.S)
    require(match, 'EDGE_DOM', dom[-250:])
    data = json.loads(html.unescape(match[1]))
    require('Edg/' in data['ua'] and data['fonts'] == 'loaded', 'BROWSER', data)
    return data


def verify_old_maps():
    for key, marks in MARKS.items():
        expected = list(marks.values())
        path = MAPS / (key + '.svg')
        svg = read(path)
        root = ET.fromstring(svg)
        wh = (int(root.get('width')), int(root.get('height')))
        with tempfile.TemporaryDirectory(prefix='K8-TG-map-') as tmp:
            work = Path(tmp)
            shot = work / 'map.png'
            control.run_edge(work, path, f'--window-size={wh[0]},{wh[1]}', '--screenshot=' + str(shot))
            buf = shot.read_bytes()
            require(buf.startswith(b'\x89PNG\r\n\x1a\n') and len(buf) > 20000 and
                    struct.unpack('>II', buf[16:24]) == wh, 'PNG', key)
            data = edge_page(work, svg, MAP_QA, *wh)
        require(not work.exists(), 'TEMP', work)
        require(data['sites'] == expected and data['texts'] == len(root.findall('.//{*}text')),
                'LABELS', (key, data))
        print('Edge', key, '新增及邻字外框', data['bounds'])
        if data['roadText']:
            print('原图跨路面铺色的旧路名（另验建筑和边框）', data['roadText'])
        for tag in ('clips', 'overlaps', 'lines'):
            require(not data[tag], 'MAP_' + tag.upper(), (key, data[tag]))
        print(f'PASS Edge {key} {wh[0]}×{wh[1]} 文字 {data["texts"]} 近邻含新增 {len(data["bounds"])} '
              'clips=0 overlaps=0 lines=0 临时 PNG 已清理')


def verify_edge(embeds):
    import runpy
    verify_old_maps()
    # 沿用 TG-C 离线 Markdown 渲染器，展开历史图另查，不执行制图入口。
    preview = runpy.run_path(str(TECH / '天宫施工图_TG-C.py'))['md_preview']
    for doc in (MAIN, control.SPEC, GEOGRAPHY):
        with tempfile.TemporaryDirectory(prefix='K8-TG-read-') as tmp:
            result = edge_page(Path(tmp), preview(read(doc), doc.parent), BOOK_QA, 1440, 1080)
        images = result['images']
        require([doc.parent / row[0] for row in images] == embeds[doc] and
                all(title and min(w, h, width) > 0 for _, title, w, h, width in images),
                'DOC_LOAD', (doc, images))
        require(not result['overflow'], 'OVERFLOW', doc)
        print('PASS Edge', doc.name, '实载', len(images), '失图 0 横向溢出 0')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='只读，合并清册缺失或漂移即失败')
    parser.add_argument('--edge', action='store_true', help='另做本机 Microsoft Edge 原幅及主文实测')
    args = parser.parse_args()
    master = read(control.SOURCE)
    w = control.World(load(control.SOURCE))
    rows = collect(w)
    check_rejections(w, rows[0])
    flags = ['--edge'] if args.edge else []
    for script in [TECH / '天宫总控校验.py', *(TECH / f'天宫施工图_{z}.py' for z in ZONES)]:
        run(script, *flags)
    require(master == read(control.SOURCE), 'SOURCE_DRIFT', control.SOURCE)
    publish(rows, args.check)
    run(TECH / '天宫总控校验.py', '--objects', str(MERGED.relative_to(ROOT)))
    verify_xml()
    embeds = verify_links(w)
    if args.edge:
        verify_edge(embeds)
    print('PASS 天宫全境合拢完成，总控、六区、合并清册、图文均已复核。')


if __name__ == '__main__':
    try:
        main()
    except (Invalid, OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f'FAIL {error}')
