"""Second arithmetic route. Read the printed table and count roots exactly."""
from collections import defaultdict
from itertools import permutations, product
from pathlib import Path
from math import comb
import re
from sympy import Matrix, Poly, Rational as Q, Symbol, eye, expand

def table(lower):
    tex = Path(__file__).with_name('PC1936.tex').read_text()
    values = {}
    f = Symbol("f")
    for row in re.findall(r'^(\d+(?:&\d*){8})\\\\$',tex,re.M):
        fields = row.split('&')
        for i in ([0,3] if lower else [6]):
            if fields[i]:
                n,x,y = map(int,fields[i:i+3])
                values[n] = (x+(y-x)*f)/10**6
    assert len(values)==(19 if lower else 6)
    return values

def check(lower):
    beta = table(lower)
    f = Symbol("f")
    x = Symbol("x")
    K = (115+x)/100
    z = (1-x)*(10-Q(26,25)*f) + x*(Q(1991,200)-Q(27,25)*f)
    scale = (24+x)/25

    if lower:
        a,k = 13,(4,4,3)
        Y,t,s = z,z,Q(2537,169)
        mu = f
    else:
        a,k = 5,(2,2,2)
        Y = z*(1-x+x*Q(2003,1997)**2)
        t,s = 1/(K*Y),Q(25,162)
        mu = 1-f
    lattice = [(j+l,i+l,i+j) for i,j,l in product(range(-7,8),repeat=3)]
    modes = sorted((sum((a*x+y)**2 for x,y in zip(g,k)),g) for g in lattice)
    selected = modes[65:122] if lower else modes[37:71]
    assert set(n for n,g in selected)==set(beta)
    projectors = {}
    total = 0
    for m,g in selected:
        p = Matrix([a*x+y for x,y in zip(g,k)])
        projectors[g] = eye(3)-p*p.T/m
        d = Q(m,a*a) if lower else Q(a*a,m)
        threshold = (s-K*t)*(d-t)/(t*(s-d))
        drift = (Y*threshold).cancel()-Y*(K-1)*mu
        diag = (K-1)-scale*beta[m]*drift
        total += 2*diag**2
    total = expand(total)
    coeffs = defaultdict(int)
    for i,g in selected:
        for j,h in selected:
            if g==h:
                continue
            diff = tuple(x-y for x,y in zip(g,h))
            factor = (projectors[g]*projectors[h]).trace()
            coeffs[diff] += factor*beta[i]*beta[j]
    # Average over the actual 48 signed permutations, even when some
    # of them give the same difference. No orbit size formula is used.
    classes = {tuple(sorted(map(abs,key))) for key in coeffs}
    for diff in classes:
        term = sum(coeffs[tuple(x*y for x,y in zip(p,sign))]
                   for p in permutations(diff) for sign in product([-1,1],repeat=3))/48
        gap = Poly(6*(K-1)**2-total-(scale*Y*(K-1))**2*f*(1-f)*term, x, f)
        assert gap.degree(x)<=12 and gap.degree(f)<=6
        for j in range(13):
            p = Poly(sum(Q(comb(j,h),comb(12,h))*v*f**m
                        for (h,m),v in gap.terms() if h<=j), f)
            assert p.eval(0)>0 and p.eval(1)>0
            assert p.count_roots(0,1)==0
    print("Lower" if lower else "Upper", 13*len(classes),
          "positive Bernstein coefficient polynomials by real-root counting")

if __name__=="__main__":
    check(True)
    check(False)
