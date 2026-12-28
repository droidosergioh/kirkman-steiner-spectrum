#!/usr/bin/env python3
"""Read the extended examples and hash the construction as LE sequences of u16."""
import csv
import hashlib
from pathlib import Path
import struct
import sys
import time

paper=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(paper/'code'))
from build import build

def main():
    start=time.monotonic()
    count=0
    pairs=0
    def output(r,fp):
        nonlocal count,pairs
        v,u=int(r["v"]),int(r["u"])
        t=[]
        P=build(v,u,trace=t)
        if " ".join(map(str,t[0][2:])) != r["rule"] or len(t) != int(r["subproblems"]):
            raise ValueError(f'wrong trace at {v},{u}')
        h=hashlib.sha256()
        pack=struct.Struct('<'+str(v)+'H').pack
        for row in P:
            h.update(pack(*(x for tri in row for x in tri)))
        fp.write(f'{v},{u},{h.hexdigest()}\n')
        count+=1
        pairs+=v*(v-1)//2
        if count%100==0 or v>5000:print(count,v,u,int(time.monotonic()-start),flush=True)
    with (paper/'indices/extended.csv').open() as indexes,Path(sys.argv[2]).open('w',encoding='ascii') as fp:
        fp.write('v,u,sha256\n')
        for r in csv.DictReader(indexes):output(r,fp)
    if count!=993 or pairs!=80785842:raise ValueError((count,pairs))
    print('PASS',count,pairs,flush=True)
if __name__ == '__main__':main()
