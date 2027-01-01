"""Independent integer replay for the sheared Q7 witness (`q7_scale300.json`).

Run with Python 3.10+ and no dependencies. Supply q7_scale300.json as the
optional first argument. The default file is next to this script.
No optimizer, imported LP builder or machine-specific data is needed.

The Q7 seed family and ordering follow the T1-A sheared program. Regenerate
each submodule by explicit enumeration in (Z/4)^5. No stored row indices.
A capital letter is one positive coefficient, a lowercase letter negative.
Spaces separate generators of a reading, e.g. 'AB C D' means (A+B,C,D).
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled. Remove -O.")

ZERO = frozenset({0})
ALL = frozenset(range(1024))
LETTERS = "ABCDT"
PLACES = (256, 64, 16, 4, 1)


def add(x, y):
    # Base-four digits are independent two-bit additions. Retain the carry
    # from each low bit into its high bit, discarding the carry between digits.
    return (x ^ y) ^ (((x & y) & 0x155) << 1)


def vec(s):
    return sum(((s.count(c) - s.count(c.lower())) % 4) * v
               for c, v in zip(LETTERS, PLACES, strict=True))


def extend(space, x):
    if x in space:
        return space
    twice = add(x, x)
    if twice not in space:
        space = space.union(add(v, twice) for v in space)
    return space.union(add(v, x) for v in space)


# Only U and U+V are section readings. V is not required to be a section.
PAIRS = ("A B", "A C", "D B", "D C", "AT Bt", "AT C", "D Bt")
RULES = sorted({vec(r) for p in PAIRS for u, v in [p.split()] for r in (u, u + v)})


@cache
def close(space):
    while True:
        for r in RULES:
            if add(r, r) in space and r not in space:
                space = extend(space, r)
                break
        else:
            return space


def flat(rows):
    s = ZERO
    for x in rows:
        s = extend(s, x)
    return close(s)


def words(s):
    return flat(map(vec, s.split()))


@cache
def basis(s):
    # Lexicographically least element with each possible leading nonzero
    # position, in pivot order. In this order the Howell rows are unique.
    b = tuple(min(u for u in s if v <= u < 4*v)
              for v in PLACES if any(v <= u < 4*v for u in s))
    span = ZERO
    for r in b:
        span = extend(span, r)
    assert span == s
    return b


def order(s):
    return len(basis(s)), basis(s)


@cache
def images(s):
    rows = tuple(tuple((x // v) % 4 for v in PLACES) for x in basis(s))
    step = flat(256*a + 64*b + 16*c + 4*d + (a-b-t) % 4 for a,b,c,d,t in rows)
    if any(r[4] for r in rows):
        return (step,)
    return (step, flat(256*a + 64*c + 16*b + 4*d for a,b,c,d,t in rows),
            flat(256*d + 64*b + 16*c + 4*a for a,b,c,d,t in rows))


def saturate(family):
    seen = set(family)
    todo = list(seen)
    while todo:
        for t in images(todo.pop()):
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return seen


def build():
    seeds = {words(" ".join(g)) for n in range(1,5) for g in combinations("ABCD",n)}
    seeds.update(words(s) for s in (
        "AT Bt C D", "AB C D", "B CD", "BD C", "C Dt", "B Dt", "B C Dt",
        "B C D T", "A B CT D", "B CT D", "A C T", "A C D T", "B D T",
        "A CT", "A CT D", "Ct D", "B Ct", "AT Ct", "AT B Ct", "A CD", "AC D", "CT D"))
    for r in product((0, 1, 3), repeat=5):
        if 1 <= sum(bool(i) for i in r) <= 3:
            seeds.add(flat([sum(x*v for x,v in zip(r, PLACES))]))
    two = {flat([sum(2*x*v for x,v in zip(r, PLACES))])
           for r in product((0, 1), repeat=5) if any(r)}
    core = sorted(saturate(seeds | two) - {ZERO, ALL}, key=order)
    assert len(core) == 164, len(core)
    family = {ZERO, ALL, *core}
    joins, meets = {}, {}
    mono = {(s, ALL) for s in core}
    for x,y in combinations(core, 2):
        z = x
        for r in basis(y):
            z = extend(z, r)
        u, v = close(z), close(x & y)
        joins[x,y], meets[x,y] = u,v
        family.update((u,v))
        mono.update(((x,u),(y,u)))
        if v != ZERO:
            mono.update(((v,x),(v,y)))
    family = sorted(saturate(family), key=order)
    assert len(family) == 2037
    return family, core, two, joins, meets, mono


def replay(values, system):
    family, core, two, joins, meets, mono = system
    assert len(values) == len(family) and all(type(v) is int and 0 <= v <= 3000 for v in values)
    h = dict(zip(family, values, strict=True))
    a, b, ab, bc, abc, abcd, ab_c_d = map(words, ("A", "B", "A B", "B C", "A B C", "A B C D", "AB C D"))
    assert h[ZERO] == 0 and (h[a], h[b], h[ab]) == (300, 320, 560), "Q7 target"
    assert 15*(3*h[ab] - 2*h[b]) == 52*300
    assert 2*h[ab] == h[abc] + h[a], "CI1"
    assert 2*h[abc] == h[abcd] + h[bc], "CI2"
    assert 2*h[abcd] == h[ALL] + h[ab_c_d], "CI3"
    indices = {s:i for i,s in enumerate(family)}
    equalities = set()
    for x in family:
        for k,y in enumerate(images(x)):
            if y != x:
                assert h[x] == h[y], ("symmetry", k, indices[x], indices[y])
                equalities.add((k, *sorted((indices[x],indices[y]))))
    assert len(equalities) + 4 == 1049
    caps = two | {a, words("AB")}
    assert all(h[x] <= 300 for x in caps)
    assert all(h[x] <= h[y] for x,y in mono)
    sub = 0
    for (x,y),u in joins.items():
        v = meets[x,y]
        assert h[u] + h[v] <= h[x] + h[y], "submodularity"
        sub += u != x and u != y
    nrows = len(caps) + sum(x != y for x,y in mono) + sub
    assert nrows == 20718, nrows
    raw = [h[words(" ".join(g))] for n in range(1,5) for g in combinations("ABCD",n)]
    assert raw == [20*x for x in (15,16,16,15,28,28,28,32,28,28,41,39,39,41,50)]
    print("Q7 LP passed. 2037 flats, 1049 equalities, 20718 inequalities, 15 raw coordinates, cubic 52/15.")

    # The 165 readings here are the 164 nontrivial seeds after symmetry
    # closure plus the empty reading. Joins need not themselves be core.
    readings = [ZERO] + core
    ix = {x:i for i,x in enumerate(readings)}
    R = range(len(readings))
    f = [h[x] for x in readings]
    p = [[0]*len(R) for _ in R]
    for i in R:
        for j in R:
            x,y = readings[min(i,j)], readings[max(i,j)]
            z = y if x == y or x == ZERO else joins[x,y]
            c = h[z]
            p[i][j] = f[i] + f[j] - c
            assert 0 <= p[i][j] <= min(f[i], f[j])
            err = c - f[i]
            assert (p[i][j] - f[j])*(f[j] + err) + 2*f[j]*err >= 0
            if f[i] == f[j]:
                assert (2*c - f[i] - f[j])*c <= 4*f[j]*err
    count = 0
    for i in R:
        for j in R:
            for k in R:
                assert p[i][j] + p[i][k] <= f[i] + p[j][k]
    for i,j in combinations(R, 2):
        x,y = readings[i],readings[j]
        z = y if i == 0 else joins[x,y]
        if z in ix:
            t = ix[z]
            assert all(p[t][k] >= max(p[i][k], p[j][k]) for k in R)
            if p[i][j] == 0:
                count += 1
                assert all(p[t][k] >= p[i][k] + p[j][k] for k in R)
        # Six choices of distinguished pair per quartet. Once the two
        # cross sums total at most the base, p[k][l] >= 0 certifies the
        # entire remaining sorted suffix, without testing it one by one.
        base = f[i] + f[j] + p[i][j]
        weights = sorted(((p[i][k]+p[j][k], k) for k in R if k!=i and k!=j), reverse=True)
        for offset, (v,k) in enumerate(weights):
            if 2*v <= base:
                break
            for m in range(offset+1, len(weights)):
                w,l = weights[m]
                if v+w <= base:
                    break
                assert v+w <= base + p[k][l], ("split",i,j,k,l)
    assert count == 280
    print(len(R)**3, "ordered triangles,", comb(len(R),4), "quartets (all six orientations),",
          count, "independent joins, and pairwise prediction bounds passed.")


def binary_readings():
    # Independent of Q7. Generate the sublattice of (Z/8)^2 and give a
    # 7-bit linear model of the 28 readings. No exponent-8 group law.
    def join(u,v):
        return frozenset(((a+c) % 8, (b+d) % 8) for a,b in u for c,d in v)
    fam = {frozenset({(0,0)})}
    for a,b in [(1,0),(0,1),(1,1),(1,2),(1,-1)]:
        for m in (1,2,4):
            fam.add(frozenset((a*i % 8,b*i % 8) for i in range(0,8,m)))
    while True:
        n = len(fam)
        for u,v in combinations(tuple(fam),2):
            fam.update((join(u,v), u&v))
        if len(fam) == n:
            break
    L = sorted(fam,key=lambda u:(len(u),sorted(u)))
    assert len(L)==28
    masks = {1:[1],2:[2],3:[3],4:[1,4,8],6:[2,4,16],7:[3,24],8:[2,5,16],
             9:[3,25],10:[1,4,8,32],14:[2,4,16,64],15:[3,24,32,64],
             16:[2,5,16,72],17:[1,2,4,8,16,32,64]}
    expected = (0,1,1,1,3,2,3,2,3,2,4,4,4,3,4,4,4,7,5,5,5,5,5,7,6,6,7,7)
    model = {}
    for u,h in zip(L, expected, strict=True):
        rows = [x for i in masks if L[i] <= u for x in masks[i]]
        span = {0}
        for x in rows:
            span |= {v^x for v in span}
        freq = Counter(tuple((x&t).bit_count()%2 for x in rows) for t in range(128))
        assert len(freq) == len(span) == 1 << h and len(set(freq.values())) == 1
        model[u] = span
    for u,v in product(L,repeat=2):
        assert model[join(u,v)] == {x^y for x in model[u] for y in model[v]}
    print("Binary model passed. 28 readings on 128 outcomes, 784 ordered joins.")


def reject(token):
    raise ValueError(token)


def main(path):
    cert = json.loads(path.read_text(encoding="utf-8"), parse_float=reject, parse_constant=reject)
    assert type(cert['scale']) is int and cert['scale'] == 300
    values = cert['values']
    assert type(values) is list
    system = build()
    replay(values, system)
    binary_readings()
    for field in ("all zero", "B", "A B C D T", "B T"):
        candidate = values.copy()
        if field == "all zero":
            candidate = [0] * len(values)
        else:
            candidate[system[0].index(words(field))] += 1
        try:
            replay(candidate, system)
        except AssertionError as error:
            print("Rejected mutation:",field, str(error))
        else:
            raise AssertionError("Accepted mutation: " + field)


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("q7_scale300.json"))
