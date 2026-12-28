#!/usr/bin/env python3
"""Make a compact, dependency-free set of numerical inputs from the proof archive."""
import argparse
import base64
import csv
import json
import lzma
from pathlib import Path
import sys


def require(ok, label):
    if not ok:
        raise ValueError(label)


def packed(v, rows):
    """Bit-pack without arithmetic libraries. Each row has distinct point labels.

    For a label x write its position in the remaining list using the bit length
    of (length - 1). Move the tail into that position and delete the tail.
    The available list starts anew in each encoded row. Fixed rows of cyclic
    schedules need only their representatives, in the certificate's order.
    """
    out = bytearray()
    b = used = 0
    z = list(range(v))
    for row in rows:
        at = z.copy()
        remaining = z.copy()
        for x in row:
            left = len(remaining)
            i = at[x]
            require(0 <= i < left and remaining[i] == x, "invalid or repeated label")
            b |= i << used
            used += (left - 1).bit_length()
            while used >= 8:
                out.append(b & 255)
                b >>= 8
                used -= 8
            y = remaining[-1]
            remaining[i] = y
            at[y] = i
            remaining.pop()
    if used:
        out.append(b)
    return base64.b64encode(out).decode('ascii')


def make(paper):
    sys.path.insert(0, str(paper / 'code'))
    from build import maximum, recursive, fano, panels, holes
    from ranges import PATS, proofs
    from arrays import orders, grid
    library = {}
    counts = dict(systems=0, representatives=0, frames=0, holes=0, bases=0)
    full = lzma.decompress((paper / 'data/seeds.txt.xz').read_bytes()).decode('ascii')
    lines = iter(full.splitlines())
    for line in lines:
        tag, *nums = line.split()
        require(tag == 'K', "bad cyclic header")
        v, u, p, f, t = map(int, nums)
        rows = []
        num = (v-f) // (2*p)
        for j in range(num + f//2):
            col, *points = next(lines).split()
            require(col == ('C' if j < num else 'F'), "bad row tag")
            xs = list(map(int, points))
            require(len(xs)%3 == 0 and (j >= num or len(xs) == v), "bad row length")
            counts['representatives'] += len(xs)//3
            rows.append(xs)
        key = f'd{v}_{u}'
        require(key not in library, 'ambiguous order')
        library[key] = ['d',[v],[u],packed(v, rows),p,f,t]
        counts['systems'] += 1

    def add(key, kind, sizes, marks, rows):
        require(key not in library, "duplicate label")
        counts[dict(f='frames', h='holes', b='bases')[kind]] += 1
        data = packed(sum(sizes), ([x for t in row for x in t] for row in rows))
        library[key] = [kind, sizes, marks, data]

    for name,(sizes,marks,p) in panels.items():
        widths = [6*w for w in sizes if w]
        add(name,'f',widths,marks[:len(widths)],p)
    for name,(w,a,c,t,p) in holes.items():
        add(name,'h',[6*w,c],[a,t],p)
    for g in (1,3):
        for k in range(1 if g == 1 else 2,22):
            n = 6//g*k+1
            add(f'f{g}_{n}','f',[2*g]*n,[g]*n,recursive.build(n,g=g))
    add('special21','b',[21],[9],maximum.maximum(21)[1])
    for m in range(2,22):
        add(f'fano{m}','b',[6*m+3],[7],fano.build(m))
    require(counts == dict(systems=563,representatives=1030694,frames=106,holes=15,bases=21),
            "incorrect certificate counts")
    require(len(library)==705, "library length")
    plans = [[k,d,[[a,b,*r] for a,b,r in intervals]] for (k,d),intervals in proofs().items()]
    require(len(plans)==308 and sum(len(r) for _,_,r in plans)==3104, "plan sizes")
    # For q=9 the older uniform construction uses 1+w rather than 2w.
    # It is evaluated separately in the JavaScript constructor.
    grids = {q:grid(q) for q in orders}
    print(counts)
    return dict(lib=library, intervals=plans, masks=PATS, grids=grids)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paper', type=Path, help='Root of the unzipped proof archive')
    parser.add_argument('out', type=Path, nargs='?', default=Path('bank.json'))
    args = parser.parse_args()
    data=make(args.paper.resolve())
    args.out.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='ascii')
    print(args.out.name,args.out.stat().st_size,'bytes')


if __name__ == '__main__':
    main()
