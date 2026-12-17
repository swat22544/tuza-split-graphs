"""Self-contained small checks. Python 3.10+, no optional dependencies.
The checks do not enter any formal proof. Run without -O.
"""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise SystemExit("please enable assertions")


def masks(n):
    V = range(1 << n)
    P = [1 << i | 1 << j for i, j in combinations(range(n), 2)]
    E = range(1 << len(P))
    allpairs = [sum(1 << j for j, e in enumerate(P) if s & e == e) for s in V]
    return V, P, E, allpairs


def local(n):
    V, P, E, A = masks(n)
    full = len(V)-1
    # Exact matching number of every edge mask by deleting one used vertex.
    m = [0]*len(E)
    for g in range(1, len(E)):
        u = P[(g & -g).bit_length()-1]
        v = u & -u
        m[g] = max([m[g & A[full ^ v]]] +
                   [1+m[g & A[full ^ e]] for j,e in enumerate(P)
                    if v & e and g >> j & 1])
    cuts = [(len(E)-1) ^ A[s] ^ A[full ^ s] for s in V]
    # Triangle packing DP, allowing any residual edges to go unused.
    triples = [A[v] for v in V if v.bit_count()==3]
    pack = [0]*len(E)
    for g in E:
        pack[g] = max((1+pack[g^t] for t in triples if g&t==t),default=0)
    def sample(d,c):
        if d<=1:
            return F(d)
        return min(F(j+1,2)+c*F(d*(d-1),2*j) for j in range(1,d))
    coefficients = {F(1,3)}
    if n>=3:
        coefficients.add(F(n*pack[-1],3*comb(n,3)))
    weights = {}
    for c in sorted(coefficients):
        f = [sample(d,c) for d in range(n+1)]
        assert all(f[d]*(d-1)<=f[d-1]*d for d in range(2,n+1))
        weights[c] = [d*f[d] for d in range(n+1)]
    tight = 0
    for g,p in enumerate(m):
        edges = g.bit_count()
        degrees = [sum(1 for j,e in enumerate(P) if g>>j&1 and e>>i&1) for i in range(n)]
        T = sum(g&t==t for t in triples)
        S = sum(d*d for d in degrees)
        assert T<=n*pack[g]
        a = n*max((g&c).bit_count() for c in cuts)
        beta = edges-a//(n or 1)
        # The maximum of p*S-6*p^2*T on [0,1] is at 1 or S/(12T).
        assert a>=S-6*T
        if 0<S<12*T:
            assert 24*T*a>=S*S
        for c,w in weights.items():
            assert 3*c*T<=n*pack[g]
            assert a+6*c*T>=sum(w[d] for d in degrees)
        if (S*S>=3*n*n*edges*edges or 16*edges**2>=3*n**4
            or n>=3 and 3*S*S>=(3*n-1)**2*edges**2):
            assert beta<=2*pack[g]
        missing = sum(1 << j for j,e in enumerate(P) if m[g & A[full ^ e]] < p)
        delete = n - max(s.bit_count() for s in V if not A[s] & missing)
        deficit = len(V)*p - sum(m[g & a] for a in cuts)
        assert deficit >= 0
        assert (delete-p) * len(V)**2 <= 441 * deficit**2
        tight += int(delete == p and deficit == 0)
    print(f'local n={n} graphs={len(E)} deficit_zero_tight={tight}')
    return len(E)


def split(n):
    V,P,E,A = masks(n)
    q = len(P)
    exterior = [[] for _ in V]
    ids = [i for i in V if i.bit_count()==3]
    good = []
    for g in E:
        endpoints = 0
        for j,e in enumerate(P):
            if g >> j & 1:
                endpoints |= e
        if endpoints.bit_count()==2*g.bit_count():
            for i in V:
                if g & A[i] == g:
                    exterior[i].append(g)
        if any(A[i] & g == A[i] for i in ids):
            continue
        # Retain exactly g among the clique edges. Spokes cover g[X_i].
        vertex_cover = [i.bit_count() for i in V]
        for i in V:
            if not A[i] & g:
                vertex_cover[i] = 0
            else:
                vertex_cover[i] = 1+min(vertex_cover[i ^ (1<<j)]
                                          for j in range(n) if i >> j & 1)
        good.append((q-g.bit_count(),vertex_cover))
    @lru_cache(None)
    def extend(hosts, used):
        if not hosts:
            return used.bit_count()
        return max(extend(hosts[1:],used | g) for g in exterior[hosts[0]] if not used & g)
    cases = 0
    for length in range(4):
        for X in combinations_with_replacement(V,length):
            cases += 1
            h = extend(X,0)
            tau = min(k+sum(vc[i] for i in X) for k,vc in good)
            twice = q+3*h-2*tau
            assert twice >= 0 and twice**6 * 108**5 >= 64*h**5
            m = q-h
            if n>=5:
                k = max((n*(n-3)+3)//4,h+(n*(n-4)+11)//12)
                assert tau <= 2*k
            if n>=2:
                assert any(tau+t <= 2*h+(n-1)*m//(2*n)
                           and 4*tau+n <= 2*q+4*h+(t-1)**2+1 for t in range(h+1))
            if n == 4 and X == (7,):
                assert (h,tau)==(1,3)
    print(f'split n={n} labelled_clique_unordered_hosts={cases}')
    return cases


def small_orders():
    checks = []
    for n in range(2,28):
        values = []
        for h in range((4*n*n+n)//64+1):
            m = comb(n,2)-h
            r = max(0,-((n*n*m-4*m*m)//(3*n*n)))
            X = (n-1)*m//(2*n)-2*r
            if X>=1:
                values.append(2*(m-4*r)+max(1,(X-2)**2)-2*h-n-3)
        checks.append(max(values,default=None))
    assert checks==[None]*4+[-2,-3,-2,-7,-6,-11,-10,-11,-14,-12,-15,-11,-23,-28,-15,-31,-34,-19,-26,-31,-23,-43]
    print('Theorem B maxima',checks)


def instance(u):
    a,s = 4096*u**3,u*u
    n = 8*a
    q = n*(n-1)//2
    h,m = 4*a*a-4*a+9*a*s,28*a*a-9*a*s
    assert q==h+m and 16*m*m>=3*n**4
    S = 6*a*(7*a-2*s)**2 + 2*a*(7*a-3*s)**2
    r = (S-n*m+3*n-1)//(3*n)
    assert r==(28*a*a-30*a*s+7*s*s+3)//4
    d = m-4*r
    x,b = (n-1)*m//(2*n)-2*r,4*m-2*q-8*r-4
    z = 7*(16*h+8*n-n*n)-96
    assert z > 0 and 108**5*z**6 < 96**6*h**5
    g = 7*n*m-4*S-6*n
    assert g > 0 and 108**5*g**6 < (6*n)**6*h**5
    assert d>=18*a*s and d<=21*a*s and d**6*108**5 < 64*h**5
    assert x >= 7*a*s and b+x*(x-1)>=0 and 4*(h+r)<n*(n-3)
    assert b + max(1,(x-2)**2) + 1 >= n
    assert 12*a*a<=2*r and 4*S+3*n < 7*n*m
    if u==1:
        print(f'eight blocks u=1 n={n} h={h} r={r} twice_gap={d} x={x} b={b}')


if __name__ == "__main__":
    small_orders()
    total=sum(local(n) for n in range(7))
    hosts=sum(split(n) for n in range(6))
    for u in range(1,1001):
        instance(u)
    print(f'PASS local={total} split={hosts} eight_block_parameters=1000')
