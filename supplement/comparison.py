"""Reproduce the threshold table and comparisons in the research notes.
Python 3.10+, standard library. All comparisons use integers.
"""
from math import comb, isqrt
if not __debug__:
    raise SystemExit('enable assertions')


def ceil_sqrt_ratio(a,b):
    root = isqrt(a//b)
    return root+(root*root*b<a)


def limits(n):
    q = comb(n,2)
    A = q-ceil_sqrt_ratio(3*n**4,16)
    C = q-ceil_sqrt_ratio(n*n*(3*n-1)**2,48)
    return (n,(n*n-8*n)//16,A,(4*n*n+n)//64,C)


def old_bounds(n,m):
    # Use the most balanced integral degree sequence, then round twice.
    q = comb(n,2)
    a,b = divmod(2*m,n)
    S = n*a*a+b*(2*a+1)
    T = max(0,(S-n*m+2)//3)
    kn = n*((n-1)//2)//3 - (n%6==5)
    triangle_sets = comb(n,3)
    packing = (kn*T+triangle_sets-1)//triangle_sets
    balanced = (q-n*n//4)*m//q
    return 2*packing,balanced


if __name__ == '__main__':
    table = [limits(n) for n in (32,64,90,128,256,512,1152)]
    assert table==[(32,48,52,64,57),(64,224,242,257,251),(90,461,497,507,510),
                   (128,960,1033,1026,1051),(256,3968,4262,4100,4299),
                   (512,16128,17304,16392,17378),(1152,82368,88323,82962,88489)]
    print('n note A B C')
    for row in table:
        print(*row)
    for idx,name in enumerate('ABC',2):
        # Find the first inconclusive parameter for each test separately.
        count = 0
        for n in range(3,181):
            q = comb(n,2)
            for m in range(q-limits(n)[idx],q+1):
                twice,cut = old_bounds(n,m)
                if twice<cut:
                    break
                count += 1
            else:
                continue
            break
        else:
            raise AssertionError('no inconclusive pair found')
        print(name,'earlier pairs passed',count,'first inconclusive n m lower upper',n,m,twice,cut)
        if name=='A':
            assert (n,m,twice,cut)==(90,3508,1732,1734)
    # Arithmetic only. The strong residual implication of [11] is external.
    for n in range(1003,1154):
        t = 1153-n
        assert 3*ceil_sqrt_ratio(3*n**4,16)+4*(t*t//4)>2*comb(1153,2)
    print('PASS padding inequalities for n=1003..1153')
