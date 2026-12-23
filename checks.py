"""Finite sanity checks. The exhaustive claim concerns only the stated integer grid."""
from itertools import product
from math import isqrt

def check(d):
    sets = range(len(d))
    assert all(v >= 0 and (i.bit_count() > 1 or v == 0) for i,v in enumerate(d))
    for a,b,c in product(sets, repeat=3):
        if b and d[a|c] > d[a|b] + d[b|c]:
            return False
    for a,b in product(sets, repeat=2):
        if a & b == a:
            assert d[a] <= d[b]
        if a & b:
            assert d[a|b] <= d[a] + d[b]
    return True

def submod(d):
    return all(not a&b or d[a|b]+d[a&b] <= d[a]+d[b]
               for a,b in product(range(len(d)),repeat=2))

def between(d, n):
    for s in range(1,1<<n):
        for x,y,z in product([1<<i for i in range(n)], repeat=3):
            if s&x and s&y and d[x|z]+d[z|y] == d[x|y]:
                assert d[s|z] == d[s]

valid = 0
for a,b,c,t in product(range(5),repeat=4):
    d = [0,0,0,a,0,b,c,t]
    if check(d):
        valid += 1
        assert max(a,b,c) <= t <= min(a+b,a+c,b+c)
        between(d,3)
print('3 sites, 625 candidates, D1 relaxed and D2 valid:',valid)

# X=(0,0), Y=(6,0), Z=(3,0), W=(3,4). All distances integral.
points = [(0,0),(6,0),(3,0),(3,4)]
def distance(p,q):
    n = sum((a-b)**2 for a,b in zip(p,q))
    assert isqrt(n)**2 == n
    return isqrt(n)
def diameter(s):
    pts = [p for i,p in enumerate(points) if s & (1<<i)]
    return max((distance(p,q) for p,q in product(pts,repeat=2)),default=0)
d = [diameter(i) for i in range(16)]
d[15] = 7
print('four-site candidate:', d)
assert check(d) and not submod(d)
assert d[7]+d[11] < d[15]+d[3]
assert d[11] == 6 and d[15] == 7
print('Counterexample verified. Z is the midpoint of XY, but adding it to XYW raises 6 to 7.')
# Positive control: collinear integer positions with diameter diversity.
line = [0,2,3,6]
d = [max((abs(x-y) for i,x in enumerate(line) for j,y in enumerate(line)
          if s&(1<<i) and s&(1<<j)), default=0) for s in range(16)]
assert check(d) and submod(d)
between(d,4)
print('Collinear positive control passed.')
