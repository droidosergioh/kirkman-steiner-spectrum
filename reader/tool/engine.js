/* Offline companion to The Steiner subsystem spectrum of Kirkman triple systems.
   JavaScript check of the numerical data and of concrete schedules.
   The proof for unbounded orders is in Lean. No network or third-party code. */
'use strict';

function Demand(ok, reason) {
  if (!ok) throw new Error(reason);
}

const range = (n, f = i => i) => Array.from({length:n}, (_, i) => f(i));
const sum = a => a.reduce((x, y) => x + y, 0);
const halves = v => Math.floor(v / 2);
const blank = (r, n = 0) => range(r, () => new Uint16Array(n));

/* This checker accepts explicit lists of point labels, in consecutive triples.
   It does not use any of the construction rules or the theorem's congruences.
   k = b (full resolution), d (direct resolution), f (frame), h (one hole). */
function inspect(P, W, A, k = 'b') {
  const full = k === 'd' || k === 'b';
  const frame = k === 'f', hole = k === 'h';
  const n = sum(W), u = sum(A), R = halves(n);
  Demand(Number.isInteger(n) && n > 0 && n < 65536 && P.length === R, 'Incorrect number of rounds.');
  Demand(W.length === A.length && ((full && W.length === 1 && u >= 1 && u < n)
      || (hole && W.length === 2 && W[0] % 2 === 0)
      || (frame && W.length >= 4 && W.every(w => w % 2 === 0))), 'Invalid group sizes.');
  const mark = new Uint8Array(n);
  const grp = new Uint16Array(n);
  const starts = [];
  let at = 0;
  for (let j = 0; j < W.length; ++j) {
    Demand(Number.isInteger(W[j]) && W[j] > 0 && Number.isInteger(A[j])
      && A[j] >= 0 && A[j] <= W[j], 'Invalid group or mark count.');
    starts.push(at);
    mark.fill(1, at, at + A[j]);
    grp.fill(j, at, at + W[j]);
    at += W[j];
  }
  const stamps = new Uint16Array(n);
  const total = n * (n - 1) / 2;
  const seen = new Uint8Array(Math.ceil(total / 8));
  let triples = 0, inside = 0;
  function pair(x, y, round) {
    const index = x < y ? y * (y - 1) / 2 + x : x * (x - 1) / 2 + y;
    const mask = 1 << (index & 7), pos = index >>> 3;
    if (seen[pos] & mask) throw Error('Repeated pair ' + x + ', ' + y + ' in round ' + round + '.');
    seen[pos] |= mask;
  }
  for (let j = 0; j < R; ++j) {
    const row = P[j];
    const g = grp[2 * j], missing = frame || (hole && g === 1);
    const stop = missing ? W[g] : 0;
    if (row.length !== n - stop || row.length % 3)
      throw Error('Round ' + j + ' has an incorrect number of triples.');
    for (let i = 0; i < row.length; ++i) {
      const x = row[i];
      if (!Number.isInteger(x) || x < 0 || x >= n || (missing && grp[x] === g))
        throw Error('Unexpected point ' + x + ' in round ' + j + '.');
      if (stamps[x] === j + 1) throw Error('Point ' + x + ' occurs twice in round ' + j + '.');
      stamps[x] = j + 1;
    }
    for (let i = 0; i < row.length; i += 3) {
      const x = row[i], y = row[i + 1], z = row[i + 2];
      const m = mark[x] + mark[y] + mark[z];
      if (m === 2) throw Error('Exactly two marks in ('+[x,y,z].join(', ')+') in round '+j+'.');
      pair(x,y,j); pair(x,z,j); pair(y,z,j);
      ++triples;
      if (m === 3) ++inside;
    }
  }
  /* Revisit every pair independently. Check the exact omissions appropriate
     to this type. This catches both missing pairs and forbidden incidences. */
  let index = 0, pairs = 0, inner = 0;
  for (let y = 1; y < n; ++y) {
    for (let x = 0; x < y; ++x, ++index) {
      const expected = full || (frame ? grp[x] !== grp[y] : grp[x] === 0);
      if (Boolean(seen[index >>> 3] & (1 << (index & 7))) !== expected)
        throw Error('Incorrect pair coverage for ' + x + ', ' + y + '.');
      if (expected) { ++pairs; inner += mark[x] & mark[y]; }
    }
  }
  Demand(3 * triples === pairs && 3 * inside === inner, 'Incorrect incidence totals.');
  return {v:n, u, rounds:R, triples, pairs, inside, inner};
}

/* The bank stores permutations with swap-and-delete ranks. A cyclic system
   stores one class for each free orbit, then representatives in fixed classes. */
function decodeRecord(record) {
  const [kind, W, A, bytes, p = 1, f, t] = record;
  const v = sum(W), u = sum(A), bin = atob(bytes);
  const available = new Uint16Array(v);
  let cursor = 0, buf = 0, left = 0, extent = v, read = 0;
  function reset() {
    extent = v;
    for (let x = 0; x < v; ++x) available[x] = x;
  }
  function take() {
    const width = 32 - Math.clz32(extent - 1);
    while (left < width) {
      if (cursor >= bin.length) throw Error('Truncated representative.');
      buf |= bin.charCodeAt(cursor++) << left;
      left += 8;
    }
    const digit = buf & ((1 << width) - 1);
    buf >>>= width; left -= width;
    if (digit >= extent || extent < 1) throw Error('Representative rank out of range.');
    const x = available[digit];
    available[digit] = available[--extent];
    ++read;
    return x;
  }
  function row(n) {
    reset();
    const out = new Uint16Array(n);
    for (let i = 0; i < n; i++) out[i] = take();
    return out;
  }
  const P = [];
  if (kind === 'd') {
    const n = v - f, a = u - t;
    Demand(p % 2 === 1 && f % 6 === 3 && a % p === 0 && n % (2*p) === 0
      && 0 <= t && t <= f && a >= 0 && a <= n && (p > 1 || n === 0), 'Cyclic parameters.');
    const move = new Uint16Array(v);
    for (let x = 0; x < v; ++x) {
      const r = x < u ? x : x - u;
      move[x] = r >= (x < u ? a : n-a) ? x : x - r % p + ((r + 1) % p);
    }
    for (let j = 0; j < n/2; j += p) {
      P.push(row(v));
      for (let i = 1; i < p; ++i) P.push(P[P.length-1].map(x => move[x]));
    }
    for (let j = 0; j < halves(f); ++j) {
      const R = new Uint16Array(v);
      reset();
      for (let i = 0; i < v;) {
        const x = take(), y = take(), z = take();
        const has = value => value === x || value === y || value === z;
        const len = has(move[x]) && has(move[y]) && has(move[z]) ? 1 : p;
        if (i + 3*len > v) throw Error('Orbit overflows its class.');
        let r = x, s = y, b = z;
        for (let j = 0; j < len; ++j) {
          R[i++] = r; R[i++] = s; R[i++] = b;
          r = move[r]; s = move[s]; b = move[b];
        }
      }
      P.push(R);
    }
  } else {
    for (let i = 0; i < W.length; ++i) {
      const omit = kind === 'f' || (kind === 'h' && i === 1);
      for (let j = 0; j < halves(W[i]); ++j) P.push(row(omit ? v - W[i] : v));
    }
  }
  Demand(cursor === bin.length && buf === 0 && left < 8 && read % 3 === 0, 'Unused certificate bits.');
  return {P, reps:read / 3};
}


/* Utilities for the construction. All label maps are over explicit finite sets. */
function pushMap(dst, pos, src, names) {
  if (pos + src.length > dst.length) throw Error('A class exceeds its allocated size.');
  for (let j = 0; j < src.length; ++j) dst[pos++] = names[src[j]];
  return pos;
}
function mapped(P, names) {
  return P.map(row => {
    const out = new Uint16Array(row.length);
    pushMap(out, 0, row, names);
    return out;
  });
}
function stableLast(n, indices) {
  const end = new Uint8Array(n), names = new Uint16Array(n);
  for (const x of indices) end[x] = 1;
  let a = 0, b = n - indices.length;
  for (let i = 0; i < n; ++i) names[i] = end[i] ? b++ : a++;
  Demand(b === n, 'Repeated point in common set.');
  return names;
}
function firstBlock(P, test) {
  for (let j = 0; j < P.length; ++j) {
    const row = P[j];
    for (let i = 0; i < row.length; i += 3)
      if (test(row[i],row[i+1],row[i+2])) return [j, i];
  }
  throw Error('Missing block for a partial filling.');
}
function removeBlock(P, j, i) {
  const Q = P.slice();
  const row = Q.splice(j,1)[0], rest = new Uint16Array(row.length - 3);
  rest.set(row.subarray(0,i)); rest.set(row.subarray(i+3), i);
  Q.push(rest);
  return Q;
}

function createKirkman(data) {
  const {lib, intervals, masks, grids} = data;
  const plans = new Map(intervals.map(([k, d, rows]) => [2*k+d, rows]));
  const small = new Map();
  function stored(key) {
    const record = lib[key];
    if (!record) throw Error('Missing certificate '+key+'.');
    if (record[0] === 'd') return decodeRecord(record).P;
    if (!small.has(key)) small.set(key, decodeRecord(record).P);
    return small.get(key);
  }

  /* Two grid conventions coincide except in the final column at order nine. */
  function grid(q, x, y, uniform = false) {
    if (uniform && q === 9) {
      const a = x % 3, b = x / 3 | 0, c = y % 3, d = y / 3 | 0;
      const z = (r,s) => (a + r*c - s*d + 6) % 3 + 3*((b + r*d + s*c) % 3);
      return [x, y, z(1,0), z(2,0), z(0,1), z(1,1)];
    }
    if (grids[q]) return grids[q][q*x+y];
    if (q < 5 || q % 2 === 0 || q % 3 === 0) throw Error('Unknown grid '+q+'.');
    return [x,y,(x+y)%q,(x+2*y)%q,(x+3*y)%q,(x+4*y)%q];
  }
  function split(k) {
    Demand(k >= 22, 'Invalid base recursion.');
    let q;
    if (k <= 66) q = [5,7,9,11].find(i => 4*i+2 <= k && k <= 6*i);
    else {
      q = Math.floor((k-2)/4);
      while (q % 2 === 0 || q % 3 === 0) --q;
    }
    const rem = k - 4*q;
    const r = rem <= q ? rem : rem === q+1 ? q-1 : q;
    return [q,q,q,q,r,rem-r];
  }
  function master(widths, visit) {
    const q = widths[0], starts = [], row = [];
    let at = 0;
    for (const w of widths) { starts.push(at); at += w; }
    for (let x = 0; x < q; ++x) {
      for (let y = 0; y < q; ++y) {
        const z = grid(q,x,y,true);
        row.length = 0;
        for (let j = 0; j < widths.length; ++j)
          if (z[j] < widths[j]) row.push(starts[j]+z[j]);
        visit(row);
      }
    }
  }

  /* F_g(n), g in {1,3}. The master has groups of twelve before splitting. */
  function uniform(n, g, memo) {
    if (n === 1) return blank(g);
    const key = 'f'+g+'_'+n;
    if (lib[key]) return stored(key);
    if (memo.has(key)) return memo.get(key);
    const h = 6/g, k = (n-1)/h, widths = split(k);
    const size = 2*g*(n-1), P = blank(g*n, size);
    const used = new Uint16Array(P.length), label = new Uint16Array(72);
    master(widths, row => {
      const tile = stored('u2n'+row.length);
      for (let i = 0; i < row.length; ++i)
        for (let t = 0; t < 12; ++t) {
          const j = t % 6;
          label[12*i+t] = 2*g*(h*row[i]+Math.floor(j/g)) + (t >= 6 ? g : 0) + j%g;
        }
      for (let a = 0; a < tile.length; ++a) {
        const j = 6*row[Math.floor(a/6)] + a%6;
        used[j] = pushMap(P[j],used[j],tile[a],label);
      }
    });
    let off = 0;
    for (const w of widths) {
      if (!w) continue;
      const next = h*w+1;
      const tile = uniform(next,g,memo);
      const group = i => i === next-1 ? n-1 : off+i;
      const names = range(2*g*next, x => 2*g*group(Math.floor(x/(2*g))) + x%(2*g));
      for (let a = 0; a < tile.length; ++a) {
        const j = g*group(Math.floor(a/g)) + a%g;
        used[j] = pushMap(P[j], used[j], tile[a], names);
      }
      off += h*w;
    }
    Demand(used.every(x => x === size), 'Incomplete uniform frame.');
    memo.set(key,P);
    return P;
  }

  function complete(n, memo) {
    const F = uniform(n,3,memo), v = 6*n+3;
    const P = blank(halves(v),v);
    for (let r = 0; r < F.length; ++r) {
      const s = 6*Math.floor(r/3), j = r%3, R = P[r];
      R.set(F[r]);
      let i = F[r].length;
      for (let k = 0; k < 3; ++k) {
        R[i++] = s+(j+k)%3; R[i++] = s+3+(j+3-k)%3; R[i++] = 6*n+k;
      }
    }
    for (let i = 0; i < v; ++i) P[F.length][i] = i;
    return P;
  }
  function maximum(v, memo) {
    if (v === 21) return stored('special21');
    if (v%12 === 3) {
      const n = halves(v), F = uniform(n,1,memo), P = blank(n,v);
      const label = range(2*n,x => n*(x%2)+halves(x));
      for (let i = 0; i < n; ++i) {
        pushMap(P[i],0,F[i],label);
        P[i].set([i,n+i,2*n],v-3);
      }
      return P;
    }
    const n = (v-3)/6;
    const label = range(v,x => x >= 6*n ? x :
      3*n*(x%6 >= 3 ? 1:0) + 3*Math.floor(x/6)+x%3);
    return mapped(complete(n,memo),label);
  }
  function tiny(v,t,memo) {
    if (v === 3) return [new Uint16Array([0,1,2])];
    const P = maximum(v,memo);
    if (t === 1) return P;
    const T = new Set(P[0].subarray(0,3));
    let a = 0, b = 3;
    return mapped(P, range(v, x => T.has(x) ? a++ : b++));
  }
  function core9(q,memo) {
    const n = 2*q+1, h = 12*q;
    const P = complete(n,memo);
    const label = range(h+9,x => x >= h ? x :
      (x%6 >= 3 ? 6*q : 0) + 3*Math.floor(x/6) + x%3);
    return P.map(row => {
      const R = new Uint16Array(row.length);
      let j = 0;
      for (let i = 0; i < row.length; i += 3)
        if (row[i] < h || row[i+1] < h || row[i+2] < h) {
          R[j++] = label[row[i]]; R[j++] = label[row[i+1]]; R[j++] = label[row[i+2]];
        }
      return R.subarray(0, j);
    });
  }

  /* The Fano bases have a marked common triple 1,2,3. Beyond the bases
     the first private group supplies the other four marked points. */
  function fano(n, memo) {
    const key = 'fano'+n;
    if (lib[key]) return stored(key);
    if (memo.has(key)) return memo.get(key);
    const v = 6*n+3, widths = split(n), P = blank(halves(v),v);
    const used = new Uint16Array(P.length), labels = new Uint16Array(36);
    P[3*n].set([6*n,6*n+1,6*n+2]); used[3*n] = 3;
    master(widths, row => {
      const tile = stored('u1n'+row.length);
      for (let i = 0; i < row.length; ++i)
        for (let c = 0; c < 6; ++c) labels[6*i+c] = 6*row[i]+c;
      for (let a = 0; a < tile.length; ++a) {
        const j = 3*row[Math.floor(a/3)] + a%3;
        used[j] = pushMap(P[j],used[j],tile[a],labels);
      }
    });
    let off = 0;
    for (const w of widths) {
      if (!w) continue;
      Demand(w >= 2 && w < n, 'Invalid Fano step.');
      const Q = fano(w,memo);
      const [r,b] = firstBlock(Q,(x,y,z) => x>=1 && x<=3 && y>=1 && y<=3 && z>=1 && z<=3);
      const T = removeBlock(Q,r,b);
      const names = range(6*w+3, x => x===0 ? 6*off : (x<=3 ? 6*n+x-1 : 6*off+x-3));
      for (let i = 0; i <= 3*w; ++i) {
        const j = i === 3*w ? 3*n : 3*off+i;
        used[j] = pushMap(P[j],used[j],T[i],names);
      }
      off += w;
    }
    Demand(used.every(x => x === v), 'Incomplete seven-point construction.');
    const answer = mapped(P,range(v,x => x === 0 ? 0 : (x >= 6*n ? x-6*n+1 : x+3)));
    memo.set(key,answer);
    return answer;
  }

  /* Select a proved interval. Finite intervals are in the same left-to-right
     order as the certificate. For the other cases use the large-order rules. */
  function nextGrid(j) {
    while (j % 2 === 0 || j % 3 === 0) ++j;
    return j;
  }
  function select(m,k,d) {
    if (k === 0) return ['tiny'];
    if (m >= 6*k+63) return ['end',nextGrid(Math.floor(2*m/15)+1)];
    if (k < 155) {
      const spans = plans.get(2*k+d);
      const selected = spans.find(s => s[0] <= m && m <= s[1]);
      Demand(selected, 'No certificate interval for these orders.');
      return selected.slice(2);
    }
    const q = nextGrid(Math.floor(k/4)-3);
    if (m <= 13*q+d) return ['six',q];
    if (m <= 16*q) return ['four3',q];
    if (m <= 4*k+66) return ['tri3',nextGrid(Math.max(Math.ceil(k/4), Math.ceil(m/16)))];
    return ['tri4',nextGrid(Math.max(Math.ceil(k/4),Math.ceil(m/21)))];
  }

  function spread(n,s,a,b) {
    Demand(a <= b && n >= 0 && n*a <= s && s <= n*b, 'Cannot distribute weight.');
    return range(n, i => a+Math.max(0, Math.min(b-a, s-a*n-i*(b-a))));
  }
  function skippingOne(n,s) {
    const k = Math.ceil(s/5);
    Demand(k <= n, 'Weight too large.');
    return spread(k,s,2,5).concat(Array(n-k).fill(0));
  }
  function pure(d,n,s) {
    if (d === 2) return spread(n,s,1,3);
    if (d === 3) return spread(n,s,0,4);
    if (d === 4) return skippingOne(n,s);
    throw Error('Unsupported pure column.');
  }
  /* A cell is the integer 2*weight + active. One unit represents six points. */
  function fixed(q,d,k) {
    Demand(0 <= k && k <= q, 'Column mark count.');
    return range(q,i => 2*d+(i<k ? 1:0));
  }
  const inactive = xs => xs.map(w => 2*w);
  function column(d,q,r,s,j = 0) {
    Demand(0 <= r && r <= q, 'Invalid column.');
    if (d === 5) return Array(r).fill(11).concat(
      inactive(spread(j,s-5*r,4,5)),Array(q-r-j).fill(0));
    const high = d === 2 ? 3 : 4;
    let x = Math.min(high*r,s);
    if (d === 4 && s-x === 1) --x;
    const A = spread(r,x,2,high);
    const B = d === 4 ? skippingOne(q-r,s-x) : spread(q-r,s-x,0,high);
    return A.map(w => 2*w+1).concat(inactive(B));
  }
  function allocation(m,k,d,rule) {
    const [tag,a,b,e] = rule;
    const q = tag === 'mark' ? parseInt(a,10) : a;
    let c=3, last=4, scale=1, C;
    const leading = (width,h,r=h) => range(width,() => fixed(q,h,r));
    if (tag === 'mark') {
      const M = masks[a];
      C = M.slice(0,4).map(y => range(q,i => 2*b+((y>>i)&1)));
      const flags = range(q,i => ((M[4]>>i)&1));
      const r = sum(flags), weights = pure(b,q-r,m-4*b*q-b*r);
      let j = 0;
      C.push(flags.map(z => z ? 2*b+1 : 2*weights[j++]));
    } else if (tag === 'tail') {
      c = 9;
      C = leading(4,2,q); C.push(column(2,q,0,m-8*q-1));
    } else if (tag === 'end') {
      c = m <= 7*q+1 ? 9 : 3*q;
      last = 5;
      C = leading(5,1,0); C.push(inactive(spread(q,m-5*q-(c-3)/6,0,2)));
    } else if (tag === 'inter') {
      const r = k-4*q;
      C = leading(4,3,q);
      C.push(fixed(r+b,3,r).concat(Array(q-r-b).fill(0)));
      C.push(range(q,i => i < e ? 4:0));
    } else if (tag === 'six' && k > 5*q) {
      c = 6*d+3; last=5;
      C = leading(5,2,q); C.push(column(2,q,k-5*q,m-10*q-d));
    } else if (tag === 'six' && m > 11*q+d) {
      c = 6*d+3;
      C = leading(4,2,q);
      C.push(fixed(q,2,k-4*q),inactive(spread(q,m-10*q-d,1,3)));
    } else {
      let h = tag === 'six' ? 2 : Number(tag.slice(-1)), y;
      if (h === 6) { scale=3; h=2; c=6*e+3; y=b; }
      else { if (h===2) c=6*d+3; y=m-4*h*q-(c-3)/6; }
      if (tag.startsWith('tri')) {
        last=3;
        C = leading(3,h,q);
        C.push(fixed(q,h,k-3*q),inactive(pure(h,q,y)));
      } else {
        C = leading(4,h,q);
        C.push(column(h,q,k-4*q,y,h===5 ? b:0));
      }
    }
    const W = C.map(col => scale*sum(col.map(halves)));
    const A = C.map(col => sum(col.map(x => x & 1)));
    if (tag === 'tail' || tag === 'end') { A.fill(0); A[last] = k; }
    Demand(sum(W)+(c-3)/6 === m && sum(A) === k && C.every(col => col.length === q),
           'The column totals do not match the requested orders.');
    return {q, C, scale, W, A, c, last};
  }

  /* A row key records point weights and marks, up to a permutation.
     If no two groups can both supply a mark, ordinary incidence suffices. */
  const exact = new Map(), erased = new Map(), recipes = new Map();
  function normalize(cells, bare) {
    return cells.filter(x => x > 0).map(x => bare ? x&~1 : x)
      .sort((a,b) => a-b).join('/');
  }
  for (const [key,record] of Object.entries(lib)) {
    if (record[0] !== 'f' || key.startsWith('core') || key.startsWith('f')) continue;
    const shape = record[1].map((w,i) => w/3+record[2][i]/6);
    exact.set(normalize(shape,false), [key,shape]);
    erased.set(normalize(shape,true), [key,shape]);
  }
  function recipe(spec) {
    let code = 1;
    for (const w of spec) code = 16*code+w;
    if (recipes.has(code)) return recipes.get(code);
    const bare = sum(spec.map(x => x&1)) <= 1;
    const item = (bare ? erased:exact).get(normalize(spec,bare));
    if (!item) throw Error('A row frame is missing for '+spec.join(', ')+'.');
    const [key, shape] = item;
    let used = 0;
    const order = shape.map(w => {
      const i = spec.findIndex((e,j) => !(used & (1<<j)) && (bare ? halves(w)===halves(e) : w===e));
      Demand(i >= 0,'Cannot allocate a row group.');
      used |= 1<<i;
      return i;
    });
    const answer = {key,order,tile:stored(key)};
    recipes.set(code, answer);
    return answer;
  }
  function frame(q,C) {
    let off = 0;
    const sizes = [];
    const cells = C.map(col => {
      const n = 6*sum(col.map(halves));
      sizes.push(n);
      let low = off, high = off+6*sum(col.map(w=>w&1));
      const arr = col.map(w => {
        const points = new Uint16Array(6*halves(w)), marks = 6*(w&1);
        for (let i=0; i<points.length; ++i) points[i] = i<marks ? low++ : high++;
        return points;
      });
      off += n;
      return arr;
    });
    const F = [];
    for (const n of sizes) F.push(...blank(n/2,off-n));
    const used = new Uint16Array(F.length);
    const label = new Uint16Array(256), spec = Array(C.length);
    for (let x = 0; x < q; ++x) for (let y = 0; y < q; ++y) {
      const t = grid(q,x,y);
      for (let j = 0; j < C.length; ++j) spec[j] = C[j][t[j]];
      const {order,tile} = recipe(spec);
      let base = 0;
      for (const j of order) {
        const cell = cells[j][t[j]];
        label.set(cell,base); base += cell.length;
      }
      Demand(base === 2*tile.length,'Incompatible row size.');
      for (let j = 0; j < tile.length; ++j) {
        const r = label[2*j]>>>1;
        used[r] = pushMap(F[r],used[r],tile[j],label);
      }
    }
    Demand(used.every((x,j)=>x === F[j].length),'Grid leaves an incomplete round.');
    return F;
  }

  /* Triple inflation preserves the original marks in layer zero. */
  function inflate(F,W) {
    const base = new Uint16Array(6*sum(W)), stride = new Uint16Array(base.length);
    let at = 0;
    for (const w of W) {
      for (let i = 0; i < 6*w; ++i) {
        base[at+i] = 3*at+i; stride[at+i] = 6*w;
      }
      at += 6*w;
    }
    const Q = [];
    for (const row of F) for (let j = 0; j < 3; ++j) {
      const R = new Uint16Array(3*row.length);
      let a = 0;
      for (let pos = 0; pos < row.length; pos += 3) {
        const x = row[pos], y = row[pos+1], z = row[pos+2];
        for (let i = 0; i < 3; ++i) {
          R[a++] = base[x]+stride[x]*i;
          R[a++] = base[y]+stride[y]*((i+j)%3);
          R[a++] = base[z]+stride[z]*((i+2*j)%3);
        }
      }
      Q.push(R);
    }
    return Q;
  }
  function merge(W,A,F,c,groups,t=0,full=false) {
    const n = 6*sum(W), marks = 6*sum(A);
    const label = new Uint16Array(n), common = new Uint16Array(c);
    let low = 0, high = marks+(full ? t:0), off = 0;
    for (let j = 0; j < W.length; ++j)
      for (let i = 0; i < 6*W[j]; ++i) label[off++] = i < 6*A[j] ? low++ : high++;
    for (let i = 0; i < c; ++i) common[i] = full && i < t ? marks+i : n+i;
    Demand(F.length === n/2, 'Incorrect number of partial rounds.');
    const P = range(halves(n+c), i => new Uint16Array((i < n/2 || full) ? n+c : n));
    const used = new Uint16Array(P.length);
    for (let j = 0; j < F.length; ++j) used[j] = pushMap(P[j],0,F[j],label);
    off = 0;
    for (let j = 0; j < W.length; ++j) {
      const w = 6*W[j], G = groups[j], map = new Uint16Array(w+c);
      map.set(label.subarray(off,off+w)); map.set(common,w);
      Demand(G.length === halves(w+c), 'Filling has the wrong number of rounds.');
      for (let i = 0; i < G.length; ++i) {
        const r = i < w/2 ? off/2+i : n/2+i-w/2;
        used[r] = pushMap(P[r],used[r],G[i],map);
      }
      off += w;
    }
    Demand(used.every((w,i)=>w === P[i].length), 'Filling left an incomplete round.');
    return P;
  }
  function product(P,full) {
    const v = P[0].length, C = blank(v,3*v);
    for (let i = 0; i < v; ++i) {
      const R = C[i];
      for (let x = 0; x < v; ++x) {
        R[3*x]=x; R[3*x+1]=v+(x+i)%v; R[3*x+2]=2*v+(x+2*i)%v;
      }
    }
    const copies = full ? 3 : 2;
    for (const R of P) {
      const row = new Uint16Array(copies*v);
      for (let i = 0; i < copies; ++i)
        for (let x = 0; x < v; ++x) row[i*v+x] = R[x]+i*v;
      C.push(row);
    }
    return C;
  }

  function pure9(n,memo) {
    const key = 'pure'+n;
    if (memo.has(key)) return memo.get(key);
    let P;
    if (!n) P = blank(4);
    else if (n%2 === 0) P = core9(n/2,memo);
    else if (n < 23) P = stored('nine'+n);
    else {
      let q;
      if (n <= 54) q = n <= 30 ? 5 : n <= 42 ? 7 : 9;
      else {
        const a = Math.floor((n-3)/4);
        q = a%6 === 0 ? a-1 : a%6 === 5 ? a : a-a%6+1;
      }
      const s = n <= 5*q ? 0 : Math.max(3,n-5*q), r = n-4*q-s;
      const W = [q,q,q,q,r,s];
      const C = W.map(w => range(q,i => i<w ? 2:0));
      P = merge(W,Array(6).fill(0),frame(q,C),9,W.map(w => pure9(w,memo)));
    }
    memo.set(key,P);
    return P;
  }
  function core15(q,t) {
    const F = inflate(stored('core'+q),Array(q).fill(2));
    return merge(Array(q).fill(6),Array(q).fill(1),F,15,
                 Array(q).fill(stored('diamond'+t)));
  }
  function construct(v,u) {
    Demand(Number.isInteger(v) && Number.isInteger(u) && v%6===3
        && u>0 && (u%6===1 || u%6===3) && v>=2*u+1 && v<65536,
        'Unsupported schedule parameters.');
    const d = u%6 === 3 ? 1:0, t = 1+2*d;
    const memo = new Map(), trace = [];
    function part(w,a,c,tag) {
      const key = 'p'+[w,a,c].join('_');
      if (memo.has(key)) return memo.get(key);
      let G;
      if (!w) G = blank(halves(c));
      else if (c === 3) {
        const P = solve(w,a), y = 6*a+t;
        const [r,b] = firstBlock(P,(l,i,j) => (l<y)+(i<y)+(j<y)===t);
        const H = P[r].subarray(b,b+3);
        G = mapped(removeBlock(P,r,b),stableLast(6*w+3,H));
      } else if (c === 9) G = a ? core9(a,memo) : pure9(w,memo);
      else if (tag === 'end') G = product(tiny(c,1,memo),false);
      else if (c === 15) G = a ? core15(a,t) : stored('white'+(w/3));
      else throw Error('Unsupported hole.');
      memo.set(key,G);
      return G;
    }
    function solve(m,k) {
      const key = 's'+m+'_'+k;
      if (memo.has(key)) return memo.get(key);
      const x = 6*m+3, y = 6*k+t;
      const rule = select(m,k,d);
      const tag = rule[0];
      const info = {v:x,u:y,rule};
      trace.push(info);
      let P;
      if (tag === 'tiny') P = tiny(x,t,memo);
      else if (tag === 'direct') P = stored('d'+x+'_'+y);
      else if (tag === 'max') P = maximum(x,memo);
      else if (tag === 'fano') P = fano(m,memo);
      else if (tag === 'trip') P = product(solve(rule[1],k),true);
      else {
        const {q,C,scale,W,A,c,last} = allocation(m,k,d,rule);
        Object.assign(info,{q,W,A,c,last,scale});
        const G = W.map((w,j) => {
          const a = A[j];
          if (j !== last) return part(w,a,c,tag);
          const z = solve(w+(c-3)/6,a);
          const share = range(t,i=>6*a+i).concat(range(c-t,i=>6*w+t+i));
          return mapped(z,stableLast(6*w+c,share));
        });
        let F = frame(q,C);
        if (scale === 3) F = inflate(F,W.map(w => w/3));
        P = merge(W,A,F,c,G,t,true);
      }
      memo.set(key,P);
      return P;
    }
    const P = solve(Math.floor(v/6),Math.floor(u/6));
    memo.clear();
    return {P, trace};
  }

  return {construct, select, allocation, recipe, grid, plans};
}


/* Check numerical inputs one object at a time. This does not substitute for the
   induction or for the proof that the assembly and filling operations work. */
function auditInputs(data, engine, update = () => {}) {
  const {lib, intervals, grids} = data;
  const report = {lists:0,direct:0,tri:0,pairs:0,reps:0,frames:0,holes:0,bases:0,
                  grids:0,projections:0,windows:0,choices:0,profiles:0};
  const provided = new Set();
  for (const [key,r] of Object.entries(lib)) {
    const {P, reps} = decodeRecord(r);
    let summary;
    try { summary = inspect(P,r[1],r[2],r[0]); }
    catch (e) { throw Error('Certificate '+key+' failed. '+e.message); }
    ++report.lists;
    report.tri += summary.triples;
    report.pairs += summary.pairs;
    if (r[0] === 'd') {
      ++report.direct;
      report.reps += reps;
      Demand(key === 'd'+summary.v+'_'+summary.u,'Direct index mismatch.');
      provided.add(key);
    } else if (r[0] === 'f') ++report.frames;
    else if (r[0] === 'h') ++report.holes;
    else ++report.bases;
    if (report.lists % 25 === 0) update('Checking finite inputs',report.lists,705);
  }
  Demand(report.lists===705 && report.direct===563 && report.tri===4229327
    && report.pairs===12687981 && report.reps===1030694 && report.frames===106
    && report.holes===15 && report.bases===21, 'Input totals differ from the paper.');
  for (const [qText,T] of Object.entries(grids)) {
    const q = Number(qText);
    const cols = [4,20].includes(q) ? 5 : 6;
    Demand(T.length === q*q && T.every(row => row.length === cols
        && row.every(x => Number.isInteger(x) && x >= 0 && x < q)), 'Grid shape.');
    for (let a = 0; a < cols; ++a) for (let b = 0; b < a; ++b) {
      const flags = new Uint8Array(q*q);
      for (const row of T) {
        const pos = q*row[a]+row[b];
        if (flags[pos]) throw Error('Repeated grid projection.');
        flags[pos]=1;
      }
      ++report.projections;
    }
    ++report.grids;
  }
  Demand(report.grids===10 && report.projections===140, 'Grid count.');
  const checked = new Set(), checkedMasks = new Set(), windows = new Set();
  function profile(cells) {
    let code = 1;
    for (const e of cells) code = 16*code+e;
    if (checked.has(code)) return;
    const {order,key} = engine.recipe(cells), record = lib[key];
    Demand(order.length === cells.filter(z=>z>0).length && new Set(order).size === order.length,
        'Invalid row permutation.');
    const atMostOne = sum(cells.map(e=>e&1)) <= 1;
    for (let i=0; i<order.length; ++i) {
      const cell = cells[order[i]];
      Demand(record[1][i]===6*halves(cell) && (atMostOne || record[2][i]===6*(cell&1)),
             'Row request fails to match its certificate.');
    }
    checked.add(code);
  }
  function allShapes(spec, i, scratch) {
    if (i === spec.length) { profile(scratch); return; }
    for (const val of spec[i]) { scratch[i]=val; allShapes(spec,i+1,scratch); }
  }
  function one(k,m,d,finite) {
    const rule = engine.select(m,k,d);
    const [tag,a] = rule;
    if (finite) ++report.choices;
    if (tag === 'direct') {
      Demand(provided.delete('d'+(6*m+3)+'_'+(6*k+1+2*d)), 'Missing or repeated direct order.');
      return;
    }
    if (tag === 'max') { Demand(m===2*k+d,'Wrong maximum order.'); return; }
    if (tag === 'fano') { Demand(k===1 && d===0,'Wrong Fano order.'); return; }
    if (tag === 'trip') { Demand(m===3*a+1 && a>=2*k+d && a<m,'Tripling step.'); return; }
    const {q,C,W,A,c,last} = engine.allocation(m,k,d,rule);
    Demand((grids[q] ? grids[q][0].length >= C.length : q>=5 && q%2 && q%3)
        && last < W.length && c%6===3, 'Grid parameters.');
    const z=(c-3)/6;
    for (let j=0; j<W.length; ++j) {
      const w=W[j], a=A[j];
      Demand(w+z<m && a>=0 && a<=w && Number.isInteger(w), 'Induction order.');
      if (j===last || c===3)
        Demand(w+z>=2*a+d || w+a+z===0, 'Induction bound.');
      else if (c===9)
        Demand((!a && (!w || w>=3)) || (d===1 && a>=2 && w===2*a), 'Nine-point filling.');
      else if (tag === 'end')
        Demand(!a && w===q && c===3*q, 'Product filling.');
      else Demand(c===15 && (a ? w===6*a && lib['core'+a] : lib['white'+(w/3)]),
                  'Fifteen-point filling.');
    }
    if (tag==='mark') {
      const key = [a,rule[2],m].join('/');
      if (!checkedMasks.has(key)) {
        for (const row of grids[q]) profile(C.map((column,i)=>column[row[i]]));
        checkedMasks.add(key);
      }
    } else {
      allShapes(C.map(col=>Array.from(new Set(col))),0,[]);
    }
  }
  for (const [k,d,ranges] of intervals) {
    Demand(k>=1 && k<=154 && (d===0 || d===1) && !windows.has(2*k+d), 'Interval index.');
    windows.add(2*k+d);
    let at = 2*k+d;
    for (const [lo,hi] of ranges) {
      Demand(lo<=at && at<=hi, 'Gap in the interval list.');
      at=hi+1;
    }
    Demand(at>6*k+62,'The last interval stops early.');
    for (let m=2*k+d; m<=6*k+62; ++m) one(k,m,d,true);
    ++report.windows;
    if (report.windows % 4 === 0)
      update('Checking finite parameter pairs',report.choices,114730);
  }
  Demand(provided.size===0 && report.choices===114730 && report.windows===308, 'Finite coverage mismatch.');
  /* These extra parameter tests match those in code/testbuild.py. */
  for (let k=1; k<355; ++k) for (const d of [0,1]) {
    const q=Math.floor(k/4);
    const trials=[6*k+63,6*k+64,7*k+65,14*k+11];
    if (k>=155) trials.push(2*k+d,13*q+d,16*q,4*k+66,4*k+67,6*k+62);
    for (const m of new Set(trials)) one(k,m,d,false);
  }
  report.profiles=checked.size;
  Demand(report.profiles===190,'Unexpected number of row profiles.');
  return report;
}

if (typeof module !== 'undefined' && module.exports)
  module.exports = {createKirkman,inspect,auditInputs,decodeRecord};

