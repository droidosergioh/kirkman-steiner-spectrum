#!/usr/bin/env python3
"""Verify the orbit counts and both resolutions from the printed page, independently."""

from collections import Counter
import itertools as it
import re
import subprocess as sp
from pathlib import Path


def check(ok, where):
    if not ok:
        raise ValueError(where)


def verify(m, table, lines):
    v=3*m+3
    labels='SFHL'
    check(''.join(table)==labels,'order of templates')
    points=set(table['S'][0])
    check(len(points)==7 and len(table['S'])==1,'S')
    rows=table['F']+table['H']+table['L']
    offsets=[]
    for a,b,c in rows:
        check(0<=a<b<c<v,'triple order')
        for x,y in it.combinations((a,b,c),2):
            if y>=3*m:continue
            i,j=x//m,y//m
            d=(y-x)%m
            offsets.append((i,j,min(d,m-d) if i==j else d))
    want=[(i,i,d) for i in range(3) for d in range(1,m//2+1)]
    want+=[(i,j,d) for i,j in it.combinations(range(3),2) for d in range(m)]
    check(Counter(offsets)==Counter(want),'offset or distance')
    def shifted(seq,h):
        for line in seq:
            yield tuple(sorted(x if x>=3*m else x-x%m+(x+h)%m for x in line))
    first=[(3*m,3*m+1,3*m+2)]+[t for h in range(m) for t in shifted(table['F'],h)]
    half=list(set(table['H']).union(shifted(table['H'],m//2)))
    allrounds=[first]+[list(shifted(half,h)) for h in range(m//2)]+[
        list(shifted(table['L'],h)) for h in range(m)]
    for cl in allrounds:
        check(sorted(x for triple in cl for x in triple)==list(range(v)),'round')
    allblocks=list(it.chain.from_iterable(allrounds))
    counter=Counter(edge for l in allblocks for edge in it.combinations(l,2))
    check(counter==Counter(it.combinations(range(v),2)),'point pairs')
    check(sorted(lines)==sorted(line for line in allblocks if set(line)<=points),'lines in S')
    check(len(lines)==7 and all(len(set(line)&points)!=2 for line in allblocks),'Fano closure')
    print(f'PASS  order {v} | {len(offsets)} moving pair orbits | {len(allblocks)} triples | '
          f'{len(counter)} pairs | 7 printed lines')


def main():
    doc=Path(__file__).with_name('symmetry.pdf')
    text=sp.check_output(['pdftotext','-layout',doc,'-']).decode()
    check(text.count('\f')==4,'page count')
    tables=[]
    printed={}
    for s in text.split('\f')[3].splitlines():
        if not re.fullmatch(r'\s*(?:[SFHL]|33|39)?\s*(?:\([0-9,]+\)\s*)+',s):continue
        row=[tuple(map(int,t.split(','))) for t in re.findall(r'\(([0-9,]+)\)',s)]
        heading=s.strip().split()[0]
        if heading in ('33','39'):
            printed[int(heading)]=row
        else:
            if heading=='S':
                tables.append({})
            if heading in {'S','F','H','L'}:
                current=heading
                tables[-1][current]=[]
            tables[-1][current]+=row
    check(len(tables)==2 and len(printed)==2,'data incomplete')
    for m,t in zip((10,12),tables):
        verify(m,t,printed[3*m+3])


if __name__=='__main__':
    main()
