#!/usr/bin/env python3
"""Check the supplied subsystem examples and distinguish them from an earlier family.

The group test is on the underlying Steiner system, forgetting the resolution.
It also counts the subgroup of the automorphism group preserving the resolution.
This program needs only Python 3.10+ and the three small schedules beside it.
"""

import csv
import itertools as it
import math
from pathlib import Path


def need(ok, what):
    if not ok:
        raise ValueError(what)


def schedule(v):
    pts = set(range(v))
    r = (v - 1) // 2
    table = [[i if i == j else -1 for i in range(v)] for j in range(v)]
    blocks = [[] for _ in range(r)]
    with Path(__file__).with_name(f'KTS-{v}-7.csv').open() as f:
        for i, x, y, z in csv.reader(it.islice(f, 1, None)):
            c = int(i)
            line = tuple(map(int, (x, y, z)))
            need(0 <= c < r and len(set(line)) == 3 and set(line) <= pts, 'bad block')
            blocks[c].append(line)
            for a, b, d in it.permutations(line):
                need(table[a][b] == -1, 'pair appears twice')
                table[a][b] = d
    need(all(-1 not in row for row in table), 'missing pair')
    for partition in blocks:
        need(len(partition) == v // 3 and {p for line in partition for p in line} == pts, 'partition')
    return table, blocks


def closure(T, points):
    # Return the generated points in order, and a recipe for all new points.
    seen = set(points)
    pairs = []
    order = list(points)
    for i, x in enumerate(order):
        for j in range(i):
            z = T[x][order[j]]
            if z not in seen:
                order.append(z)
                pairs.append((i, j))
                seen.add(z)
    return order, pairs


def planes(T):
    # Any triangle not on a line generates all seven points of a Fano plane.
    # A closed seven-set contains exactly 35 - 7 such triangles.
    counts = {}
    for a, b, c in it.combinations(range(len(T)), 3):
        x, y, z = T[a][b], T[b][c], T[c][a]
        if x == c:
            continue
        S = frozenset((a, b, c, x, y, z, T[x][c]))
        if len(S) == 7 and all(T[u][w] in S for u, w in it.combinations(S, 2)):
            counts[S] = counts.get(S, 0) + 1
    need(all(m == 28 for m in counts.values()), 'wrong count of generating triangles')
    need(frozenset(range(7)) in counts, 'missing intended plane')
    return counts


def group(T, blocks):
    v = len(T)
    p = tuple(range(v))
    seed = next(t for t in it.combinations(p, 3) if len(closure(T, t)[0]) == v)
    order, pairs = closure(T, seed)
    classes = {frozenset(frozenset(line) for line in cl) for cl in blocks}
    cycles = {}
    stay = 0
    tried = 0
    for triple in it.permutations(p, 3):
        tried += 1
        images = list(triple)
        present = set(triple)
        for i, j in pairs:
            t = T[images[i]][images[j]]
            if t in present:
                break
            images.append(t)
            present.add(t)
        if len(images) != v:
            continue
        sigma = [0] * v
        for x, y in zip(order, images):
            sigma[x] = y
        if not all(T[sigma[i]][sigma[j]] == sigma[T[i][j]] for i, j in it.combinations(p, 2)):
            continue
        shape = []
        left = set(p)
        while left:
            x = next(iter(left))
            n = 0
            while x in left:
                left.remove(x)
                x = sigma[x]
                n += 1
            shape.append(n)
        key = tuple(sorted(shape))
        cycles[key] = cycles.get(key, 0) + 1
        stay += all(
            frozenset(frozenset(sigma[x] for x in line) for line in cl) in classes
            for cl in blocks
        )
    need(tried == v * (v-1) * (v-2), 'incomplete search')
    need(cycles.get((1,)*v) == 1, 'missing identity')
    count = sum(cycles.values())
    need(stay > 0 and count % stay == 0, 'bad resolution count')
    print('  Generators', seed, '| injective images', tried)
    print('  Automorphisms of underlying triples', count, '| preserving the resolution', stay)
    for key, n in sorted(cycles.items()):
        s = ' '.join(f'{a}^{key.count(a)}' for a in sorted(set(key)))
        print('  Cycle structure',s,'| count',n)
    size = (v-3)//3
    target = (1,1,1,size,size,size)
    print('  Automorphisms with cycle structure 1^3 '+str(size)+'^3',cycles.get(target,0))
    return cycles.get(target, 0)


if __name__ == '__main__':
    for n in (27,33,39):
        table, lines = schedule(n)
        print('v =', n,'| pairs',math.comb(n,2),'| Fano subsystems',len(planes(table)))
        group(table, lines)
