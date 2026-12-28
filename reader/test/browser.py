#!/usr/bin/env python3
"""Exercise the actual standalone file in an offline browser.
Uses Playwright and Chromium. Run with normal Python assertions enabled.
"""
import csv
import hashlib
from pathlib import Path
import tempfile
import os
import struct
import sys
from playwright.sync_api import sync_playwright

if not __debug__:
    sys.exit('Run without -O')
root=Path(__file__).resolve().parents[1]
html=(Path(sys.argv[1]) if len(sys.argv)>1 else root/'Check-theorem.html').resolve()
with (root/'test/expected.csv').open() as f:
    reference={(int(v),int(u)):h for v,u,h in list(csv.reader(f))[1:]}


def digest(raw,v):
    rows=csv.reader(raw.decode('ascii').splitlines())
    assert next(rows)==['round','x','y','z']
    h=hashlib.sha256()
    n=0
    pack=struct.Struct('<HHH').pack
    for line in rows:
        r,x,y,z=map(int,line)
        assert r==n//(v//3)
        h.update(pack(x,y,z))
        n+=1
    assert n==v*(v-1)//6
    return h.hexdigest()


def browser_test(browser):
    context=browser.new_context(offline=True,accept_downloads=True,viewport={'width':1200,'height':930})
    page=context.new_page()
    page.set_default_timeout(50000)
    errors=[]
    network=[]
    page.on('pageerror',lambda exc:errors.append(str(exc)[:155]))
    page.on('console',lambda msg:errors.append(msg.text[:185]) if msg.type=='error' else None)
    page.on('request',lambda r:network.append(r.url[:145]) if r.url.startswith(('http:','https:')) else None)
    def item(name):return page.locator('#'+name)
    def text(name):return item(name).inner_text()
    def last():
        page.locator('#audit:enabled').wait_for(state='attached')
    def check(v,u):
        last()
        assert item('result').is_visible(), text('problem')
        assert str(v)+' points' in text('scope') and str(u)+' marked' in text('scope'),text('scope')
        assert text('roundCount')==format(v//2,',')
        assert text('blockCount')==format(v*(v-1)//6,',')
        assert text('pairCount')==format(v*(v-1)//2,',')
        assert text('insideCount')==format(u*(u-1)//6,',')
        assert 1<=page.locator('.triple').count()<=12
    def select(v,u):
        item('example').select_option(str(v)+','+str(u))
        check(v,u)
    def orders(v,u):
        item('v').fill(str(v))
        item('u').fill(str(u))
        assert not item('result').is_visible()
    def build(v,u):
        orders(v,u)
        item('generate').click()
        check(v,u)
    def getcsv(v,u):
        with page.expect_download() as grab:
            item('download').click()
        d=grab.value
        assert d.suggested_filename==f'KTS-{v}-{u}.csv'
        data=d.path().read_bytes()
        d.delete()
        last()
        assert digest(data,v)==reference[v,u]
        return data
    def user_csv(raw):
        item('upload').set_input_files({'name':'test.csv','mimeType':'text/csv','buffer':raw})
        last()
    def fit(width):
        page.set_viewport_size({'width':width,'height':800})
        js="""() => {
          const elements = Array.from(document.querySelectorAll('body *:not(script):not(style):not(input):not(select)'));
          return elements.filter(e=>e.offsetWidth>0 && e.scrollWidth>e.clientWidth+3 && e.tagName.toLowerCase()!=='svg')
             .map(e=>[e.id,e.tagName,String(e.className),e.scrollWidth,e.clientWidth]).slice(0,4)
        }"""
        assert page.evaluate('document.documentElement.scrollWidth')<=width,width
        issues=page.evaluate(js)
        assert not issues,(width,issues)
    page.goto(html.as_uri())
    page.locator('#result').wait_for()
    check(27,7)
    assert len(page.workers)==1
    assert text('three').split()==['0','1','4']
    print('PASS  default 27 / 7, local worker')
    example=getcsv(27,7)
    widths=(320,370,390,412,417,418,460,550,570,571,676,740,760,761,820,910,930,931,1050,1280,1510)
    for width in widths:fit(width)
    print('PASS  21 viewport widths, default schedule')
    for a,b in [(0,18),(26,16),(2,6),(26,25)]:
        item('a').fill(str(a));item('b').fill(str(b))
        item('find').locator('button').click()
        last()
        assert {a,b}<=set(map(int,text('three').split()))
        assert page.locator('.triple.chosen').count()==1
        assert page.locator('.triple.chosen').inner_text().split()==text('three').split()
    item('a').fill('26');item('b').fill('26');item('b').press('Enter')
    assert item('pairError').is_visible() and item('match').is_hidden()
    item('r').fill('12');item('r').press('Enter');last()
    assert text('roundLabel')=='Round 12' and item('next').is_disabled()
    item('previous').click();last()
    assert text('roundLabel')=='Round 11'
    item('r').fill('13');item('r').press('Enter')
    assert item('roundError').is_visible()
    item('r').fill('0');item('r').press('Enter');last()
    assert text('roundLabel')=='Round 0' and item('previous').is_disabled()
    print('PASS  pair lookup, invalid input, round boundaries, keyboard')
    cases=[(27,7),(33,7),(39,7),(501,249),(645,321),(1077,537),(33,13),(681,93),(681,141)]
    page.emulate_media(color_scheme='dark')
    for v,u in cases:
        select(v,u)
        if v==1077:
            item('proof').locator('summary').click()
            assert 'private groups' in text('route')
            item('more').click(); assert '13–24' in text('pageCount')
            item('back').click(); assert '1–12' in text('pageCount')
            for width in widths:fit(width)
        data=getcsv(v,u)
        user_csv(data)
        check(v,u)
        assert text('scope').startswith('Imported CSV')
        assert item('proof').is_hidden()
    print('PASS  9 exported CSVs match Python digests, 9 reimports, dark theme and paging')
    select(27,7)
    bad=example.decode().splitlines()
    def swap(x):return '0' if x=='7' else '7' if x=='0' else x
    swapped=[bad[0]]
    for s in bad[1:]:
        r,*tail=s.split(',')
        swapped.append(','.join([r]+[swap(x)for x in tail]))
    user_csv(('\n'.join(swapped)+'\n').encode())
    assert item('result').is_hidden() and 'two marks' in text('problem')
    user_csv(b'round,x,y,z\n0,1,1,1\n')
    assert item('result').is_hidden() and 'Expected 117' in text('problem')
    user_csv(example)
    check(27,7)
    print('PASS  relabeling that breaks closure rejected, incomplete schedule rejected')
    for v,u in [(33,19),(39,11),(3,3),(12,1),('1.5',7),(33,'1e1'),(-3,1),('1'*257,3),('a',1),(3,0),(0,1)]:
        orders(v,u)
        assert item('generate').is_disabled() and item('import').is_disabled()
    huge=6*10**254+3
    orders(huge,1)
    assert item('generate').is_disabled() and 'Possible' in text('decision') and 'limit' in text('decision')
    for width in [320,740,1200]:fit(width)
    print('PASS  impossible and malformed inputs rejected, exact 255-digit order result')
    build(3,1)
    assert item('previous').is_disabled() and item('next').is_disabled()
    assert 'Only 0 is marked.' in text('markNote')
    select(5961,931)
    item('a').fill('5959');item('b').fill('5960');item('b').press('Enter');last()
    assert {5959,5960}<=set(map(int,text('three').split()))
    for width in widths:fit(width)
    build(6003,3001)
    print('PASS  singleton, four-digit pair search, 6,003-point browser maximum')
    item('audit').click()
    item('report').wait_for()
    assert '114,730' in text('report') and '12,687,981' in text('report'),text('report')
    assert '190' in text('report') and '140' in text('report')
    print('PASS  full numerical input check from the browser')
    item('audit').click();item('stopAudit').click();last()
    assert 'cancelled' in text('problem')
    build(27,7)
    assert not errors,errors
    assert not network,network
    print('PASS  cancellation and recovery, no external HTTP requests or script errors')
    context.close()

    context=browser.new_context(offline=True,viewport={'width':320,'height':680},is_mobile=True,has_touch=True)
    page=context.new_page()
    page.add_init_script('Object.defineProperty(window,"Worker",{value:undefined});')
    page.goto(html.as_uri())
    page.locator('#result').wait_for();check(27,7);fit(320)
    select(1077,537);fit(320)
    select(33,7)
    assert getcsv(33,7).startswith(b'round,x,y,z')
    context.close()
    print('PASS  local fallback, touch viewport, CSV, offline')

with sync_playwright() as pw:
    cfg={'headless':True}
    if os.environ.get('CHROMIUM_PATH'):
        cfg['executable_path']=os.environ['CHROMIUM_PATH']
    browser=pw.chromium.launch(**cfg)
    print('Chromium', browser.version)
    try:browser_test(browser)
    finally:browser.close()
print('PASS  standalone checker')
