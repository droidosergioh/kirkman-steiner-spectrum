#!/usr/bin/env python3
"""Exhaustive comparison with the order-27 symmetry in Colbourn and Ling.

For a permutation with cycle structure 1^3 8^3, can the invariant triples of
an STS(27) contain an STS(7)? No resolution conditions are imposed.
Python 3.10+ standard library. The point and triple ordering is unimportant.
"""

from collections import Counter
from itertools import combinations
from math import comb


def need(ok, what):
    if not ok:
        raise ValueError(what)


def planes():
    """Enumerate all labelled Steiner triple systems on seven points."""
    lines=list(combinations(range(7),3))
    pairs=list(combinations(range(7),2))
    hits=[sum(1<<pairs.index(p) for p in combinations(t,2)) for t in lines]
    def visit(free, chosen):
        if not free:
            yield tuple(sorted(chosen))
        else:
            first=free&-free
            for i,mask in enumerate(hits):
                if mask&first and mask&free==mask:
                    yield from visit(free^mask,chosen+(i,))
    lists=list(visit((1<<len(pairs))-1,()))
    need(len(lists)==len(set(lists))==30,'labelled planes')
    return lists


def cycle(x,k):
    return x if x>=24 else (x//8)*8+(x+k)%8


def candidates():
    """Every possible orbit of a triple, retaining just those with no repeated pair."""
    seen=set()
    pairs={p:1<<i for i,p in enumerate(combinations(range(27),2))}
    index={}
    masks=[]
    count=0
    for triple in combinations(range(27),3):
        if triple in seen:
            continue
        count+=1
        orbit={tuple(sorted(cycle(x,k) for x in triple)) for k in range(8)}
        seen.update(orbit)
        occupied=0
        for line in orbit:
            for pair in combinations(line,2):
                occupied|=pairs[pair]
        if occupied.bit_count()!=3*len(orbit):
            continue
        for t in orbit:
            index[t]=len(masks)
        masks.append(occupied)
    need(len(seen)==comb(27,3),'triple orbits')
    print(count,'orbits of triples |',len(masks),'internally admissible')
    return index,masks


def run():
    sets=planes()
    index, masks=candidates()
    # Restrict the available rows to orbits using none of the occupied pairs.
    owners=[0]*comb(27,2)
    for i,mask in enumerate(masks):
        while mask:
            p=mask&-mask
            owners[p.bit_length()-1]|=1<<i
            mask-=p
    conflicts=[]
    for mask in masks:
        ban=0
        while mask:
            p=mask&-mask
            ban|=owners[p.bit_length()-1]
            mask-=p
        conflicts.append(ban)
    allrows=(1<<len(masks))-1
    allpairs=(1<<comb(27,2))-1
    nodes=0
    def completes(free,choices):
        nonlocal nodes
        nodes+=1
        if not free:
            return True
        fewest=len(masks)+1
        todo=free
        while todo:
            p=todo&-todo
            use=owners[p.bit_length()-1]&choices
            n=use.bit_count()
            if n==0:
                return False
            if n<fewest:
                fewest=n
                best=use
            todo-=p
        while best:
            bit=best&-best
            i=bit.bit_length()-1
            if completes(free^masks[i],choices&~conflicts[i]):
                return True
            best-=bit
        return False

    # A built-in positive test confirms that at least one full invariant STS
    # exists when we drop the demand that it have a seven-point subsystem.
    need(completes(allpairs,allrows),'positive control')
    print('PASS  invariant STS exists without the seven-point constraint')
    nodes=0
    counts=Counter()
    solved=set()
    planes_checked=subsets=0
    for U in combinations(range(27),7):
        subsets+=1
        entries=[index.get(t,-1) for t in combinations(U,3)]
        for plane in sets:
            planes_checked+=1
            used=hits=0
            for i in plane:
                row=entries[i]
                if row<0:
                    break
                bit=1<<row
                if used&bit:
                    continue
                if hits&masks[row]:
                    break
                used|=bit
                hits|=masks[row]
            else:
                counts[used.bit_count()]+=1
                if used in solved:
                    continue
                solved.add(used)
                choices=allrows
                r=used
                while r:
                    bit=r&-r
                    row=bit.bit_length()-1
                    choices&=~conflicts[row]
                    r-=bit
                if completes(allpairs^hits,choices):
                    raise ValueError(('found an extension',U,plane))
    need(subsets==comb(27,7) and planes_checked==30*subsets,'incomplete enumeration')
    print(subsets,'seven-sets |',planes_checked,'labelled planes examined')
    print('Compatible planes by number of forced orbits',sorted(counts.items()))
    print(len(solved),'distinct requirements |',nodes,'exact-cover nodes')
    print('PASS  no STS(27) with a 1^3 8^3 automorphism has an STS(7) subsystem')


if __name__=='__main__':
    run()
