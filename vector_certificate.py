"""Exact BCC two-edge certificate, using only the Python 3 standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

# Columns are the squared Cartesian wavevector numerator, then 10^6 beta
# at fill 0 and fill 1. Between the endpoints beta is affine.
LOWER = [
    (1757,648341,506385), (1809,264066,294402), (1835,209019,199956),
    (1861,182153,154588), (1913,132492,98608), (1939,113020,80969),
    (1965,95134,67131), (2043,63521,42309), (2069,54400,36492),
    (2121,41851,27729), (2147,37793,24300), (2225,25983,16256),
    (2277,19603,12174), (2329,14350,8840), (2355,12085,7403),
    (2381,9950,6079), (2433,6142,3737), (2459,4439,2697),
    (2485,2863,1733),
]
UPPER = [
    (182,8344,15904), (192,14290,26217), (202,24112,43956),
    (212,38507,67305), (222,63725,103862), (242,231097,254873),
]

def bernstein_matrix(degree):
    # Substitute y=t/(1+t) in the Lagrange basis for y=i/degree.
    # Multiply by (1+t)^degree, divide coefficient j by binomial(degree,j).
    rows = []
    for i in range(degree+1):
        p = [F(1)]
        for j in range(degree+1):
            if j==i:
                continue
            p = [((degree-j)*u-j*v)/(i-j) for u,v in zip([F(0)]+p,p+[F(0)])]
        rows.append([u/comb(degree,m) for m,u in enumerate(p)])
    return list(zip(*rows))

def check(lower):
    if lower:
        k, a, cutoff, table = (4,4,3),13,2537,LOWER
    else:
        k, a, cutoff, table = (2,2,2),5,162,UPPER
    s = F(cutoff,a*a)
    modes = []
    skipped = 0
    for g in product(range(-4,5),repeat=3):
        if sum(g)%2:
            continue
        p = tuple(a*x+y for x,y in zip(g,k))
        d = sum(x*x for x in p)
        if lower:
            skipped += d < 1757
            keep = 1757 <= d < cutoff
        else:
            skipped += d <= cutoff
            keep = cutoff < d <= 242
        if keep:
            modes.append((g,p,d))
    counts = Counter(d for g,p,d in modes)
    assert sorted(counts)==[d for d,_,_ in table]
    assert all(min(left,right)>0 for _,left,right in table)
    if lower:
        assert skipped==65 and len(modes)==57
        required = 136-2*skipped
    else:
        assert skipped==37 and len(modes)==34
        required = 2*(skipped+len(modes))-136
    assert required==6

    # Coefficients of the orbit average for each ordered pair of modes.
    orbits = defaultdict(lambda: defaultdict(F))
    for g,p,d in modes:
        for h,q,e in modes:
            if g==h:
                continue
            orbit = tuple(sorted(abs(x-y) for x,y in zip(g,h)))
            size = 6*2**(3-orbit.count(0))
            for multiplicity in Counter(orbit).values():
                size //= factorial(multiplicity)
            cosine_squared = F(sum(x*y for x,y in zip(p,q))**2,d*e)
            orbits[orbit][min(d,e),max(d,e)] += (1+cosine_squared)/size

    matrix = bernstein_matrix(6)
    t_matrix = bernstein_matrix(12)
    curves = defaultdict(list)
    for j in range(13):
        t = F(j,12)
        K = (115+t)/100
        ratio = 1+t*(F(2003,1997)**2-1)
        scores = {}
        for step in range(25):
            f = F(step,24)
            z = 10-F(9,200)*t-(26+t)/25*f
            Z = z if lower else z*ratio
            assert (Z*K < s and Z < F(1757,169)) if lower else (s < Z and Z*K > F(242,25))
            diagonal = 0
            beta = {}
            for m,left,right in table:
                d = F(m,a*a)
                beta[m] = ((1-f)*left+f*right)*(24+t)/(25*10**6)
                if lower:
                    A = (s-Z*K)*(d-Z)/((K-1)*(s-d))-Z*f
                else:
                    A = (Z-s)*(K*Z-d)/((K-1)*(d-s))-Z*(1-f)
                diagonal += 2*counts[m]*(1-beta[m]*A)**2
            for orbit,terms in orbits.items():
                off = sum(t*beta[m]*beta[n] for (m,n),t in terms.items())
                scores[orbit,step] = (diagonal+Z**2*f*(1-f)*off)/required

        for orbit in orbits:
            for block in range(4):
                values = [scores[orbit,6*block+i] for i in range(7)]
                for i,row in enumerate(matrix):
                    score = sum(a*b for a,b in zip(row,values))
                    curves[orbit,block,i].append((1-score)*(K-1)**2/F(16,100)**2)
    minimum = F(1)
    for name,values in curves.items():
        for row in t_matrix:
            bound = sum(a*b for a,b in zip(row,values))
            assert bound>0, (name,bound)
            minimum = min(minimum,bound)
    print("Lower" if lower else "Upper",len(orbits),"orbits,",
          len(curves)*13, "Bernstein coefficients, minimum rounded down",
          (minimum*10**8)//1, "/ 10^8")

if __name__=="__main__":
    check(True)
    check(False)
