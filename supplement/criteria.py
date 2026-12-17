"""Evaluate the paper's integer tests. Arguments are certified graph data.

This calculator does not certify that supplied exterior maxima, degree sums or
packing sizes occur on a graph. Use Python 3.10+. No third-party packages.
"""
from argparse import ArgumentParser
from json import dumps


def upper_power(q, h):
    """Return floor((q+3*h)/2 - (h/108)^(5/6)), using integers only."""
    # Find the least integer at least 2*(h/108)^(5/6).
    low, high = 0, 2*h
    while low < high:
        mid = (low+high)//2
        if 108**5*mid**6 >= 64*h**5:
            high = mid
        else:
            low = mid+1
    return (q+3*h-low)//2


def tests(n, h, k=None, S=None):
    q = n*(n-1)//2
    if n < 2 or not 0 <= h <= q:
        raise ValueError("Expected n >= 2 and 0 <= h <= binom(n,2)")
    m = q-h
    z = 7*(16*h+8*n-n*n)-96
    res = dict(n=n, q=q, h=h, m=m,
               previous_density=(16*h+8*n <= n*n),
               formal_density_A=16*m*m>=3*n**4,
               formal_density_B=64*h<=4*n*n+n,
               written_density_C=n>=3 and 48*m*m>=n*n*(3*n-1)**2,
               written_density_10=(z <= 0 or 108**5*z**6 <= 96**6*h**5),
               written_cover_bound_1=upper_power(q,h))
    if k is not None:
        if k < h or 3*(k-h) > m:
            raise ValueError("Supply h <= k and 3*(k-h) <= m")
        r = k-h
        x = max(0, (n-1)*m//(2*n)-2*r)
        b = 4*m-2*q-8*r-4
        res.update(k=k, r=r, x=x, b=b,
                   clique_bound=q <= 2*k,
                   previous_test=x==0 or b+x*(x-1)<0,
                   formal_peak_9=x==0 or b+max(1,(x-2)**2)+1 < n,
                   formal_five_2=n>=5 and 12*r>=n*(n-4) and 4*k>=n*(n-3),
                   written_budget_1=res["written_cover_bound_1"]<=2*k)
    if S is not None:
        if n*S < 4*m*m or S > 2*m*(n-1) or S%2:
            raise ValueError("Residual squared-degree sum fails a necessary test")
        v = 7*n*m-4*S-6*n
        res.update(S=S, formal_score_A=S*S>=3*n*n*m*m,
                   written_score_C=n>=3 and 3*S*S>=(3*n-1)**2*m*m,
                   previous_squared_degree=4*S+3*n >= 7*n*m,
                   written_degree_corollary_7=v < 0 or 108**5*v**6 < (6*n)**6*h**5)
    return res


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("n",type=int,help="order of the specified clique")
    p.add_argument("h",type=int,help="certified maximum exterior packing size")
    p.add_argument("--k",type=int,help="size of a supplied full packing, at least h")
    p.add_argument("--S",type=int,help="sum of squares of residual degrees")
    print(dumps(tests(**vars(p.parse_args())),indent=2))
