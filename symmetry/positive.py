#!/usr/bin/env python3
"""Develop the two examples in the symmetry note and verify them from first principles."""

from collections import Counter
import csv
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import sys

# M is the number of columns per row. Labels M*i+j denote column j of row i.
# Points 3*M through 3*M+2 are fixed. Every triple is listed in one base class.
# The seven points in each displayed plane were found separately.
START = {
    10: [
        [0,10,11,12,20,21,24],
        [(0,11,24)],
        [(0,5,30),(10,15,31),(21,26,32),(2,3,6),(12,20,24),(13,14,23),(4,11,27)],
        [(10,25,30),(8,17,32),(3,22,31),(12,23,26),(7,9,24),(1,27,29),
         (0,20,21),(6,11,28),(5,13,19),(4,14,16),(2,15,18)],
    ],
    12: [
        [0,12,13,24,25,26,29],
        [(0,14,33)],
        [(0,6,36),(12,18,37),(24,30,38),(2,3,7),(5,29,31),(15,27,28),
         (4,20,26),(16,19,23)],
        [(12,27,36),(0,22,38),(9,29,37),(20,25,34),(19,30,35),(11,17,26),
         (3,28,32),(1,21,31),(10,13,33),(5,8,24),(2,14,15),(4,6,23),(7,16,18)],
    ],
}


def need(ok, what):
    if not ok:
        raise ValueError(what)


def shift(m, x, h):
    return x if x>=3*m else m*(x//m)+(x+h)%m


def translated(m, cls, h):
    return frozenset(tuple(sorted(shift(m,x,h) for x in line)) for line in cls)


def construct(m):
    pts, fixed, short, long = START[m]
    F = {tuple(range(3*m,3*m+3))}
    for i in range(m):
        F.update(translated(m,fixed,i))
    H = translated(m,short,0) | translated(m,short,m//2)
    return ([frozenset(F)] + [translated(m,H,i) for i in range(m//2)] +
            [translated(m,long,i) for i in range(m)])


def inspect(m,classes):
    v=3*m+3
    points=set(range(v))
    need(len(classes)==(v-1)//2, 'class count')
    plane=frozenset(START[m][0])
    third={}
    for cl in classes:
        need(len(cl)==v//3 and {x for line in cl for x in line}==points,'partition')
        for line in cl:
            need(len(line)==len(set(line))==3,'bad triple')
            need(len(plane.intersection(line))!=2,'plane not closed')
            for x,y,z in permutations(line):
                need((x,y) not in third,'pair used twice')
                third[x,y]=z
    need(len(third)==2*comb(v,2),'missing pairs')
    need({translated(m,cl,1) for cl in classes}==set(classes),'action on classes')
    lengths=Counter(next(i for i in range(1,m+1) if translated(m,cl,i)==cl) for cl in classes)
    need(lengths==Counter({1:1,m//2:m//2,m:m}), 'orbit pattern')
    # All triangles not on a line are tested. In a Fano plane each such
    # triangle generates it, and there are exactly 35-7 such triangles.
    witnesses=Counter()
    for x,y,z in combinations(range(v),3):
        c=third[x,y]
        if c==z:continue
        X=frozenset((x,y,z,c,third[x,z],third[y,z],third[z,c]))
        if len(X)==7 and all(third[a,b] in X for a,b in combinations(X,2)):
            witnesses[X]+=1
    need(plane in witnesses and set(witnesses.values())=={28},'plane count')
    print('v',v,'| rounds',len(classes),'| triples',len(third)//6,'| pairs',len(third)//2,
          '| Fano planes',len(witnesses))
    print('  Class orbit lengths',*sorted(lengths),'| marked points',*sorted(plane))
    print('  Marked lines',sorted(line for cl in classes for line in cl if set(line)<=plane))


if __name__=='__main__':
    dest = Path(sys.argv[1]) if len(sys.argv)>1 else None
    if dest:dest.mkdir(exist_ok=False,parents=True)
    for m in START:
        L=construct(m)
        inspect(m,L)
        if dest:
            v=3*m+3
            # Relabel to make the distinguished subsystem 0,...,6 for external checking.
            points=sorted(START[m][0])+sorted(set(range(v))-set(START[m][0]))
            with (dest/f'Symmetric-{v}.csv').open('x',newline='') as f:
                out=csv.writer(f,lineterminator='\n')
                out.writerow(['round','x','y','z'])
                for i,cl in enumerate(L):
                    for line in sorted(cl):
                        out.writerow([i]+sorted(points.index(x) for x in line))
    print('PASS  both symmetric Kirkman systems contain the indicated Fano planes')
