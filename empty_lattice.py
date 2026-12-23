"""Exact free Maxwell edges at BCC bands 136 and 137. Python 3, standard library."""
from itertools import combinations, product

def det(a, b, c):
    return sum(a[i] * (b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))

def contains(triple_set, x):
    # Test origin in the interior of the tetrahedron translated by -x.
    v = [tuple(a-b for a,b in zip(p,x)) for p in triple_set]
    cofactors = [(-1)**i * det(*(v[:i]+v[i+1:])) for i in range(4)]
    return min(cofactors)>0 or max(cofactors)<0

def check():
    points = [g for g in product(range(-4,5),repeat=3) if sum(g)%2==0]
    # The two exact candidate extremizers. The other shells stay on the
    # same side within distance 1/512 in the max norm.
    candidates = [((4,4,3),13,1809), ((2,2,2),5,242)]
    for k,b,t in candidates:
        below, shell = 0, []
        for g in points:
            v = tuple(b*x+y for x,y in zip(g,k))
            d = sum(u*u for u in v)
            if d==t:
                shell.append(v)
            else:
                assert abs(d-t)*512**2 > 2*b*512*sum(map(abs,v))+3*b*b
                below += d<t
        if b==13:
            assert below==67 and len(shell)==4
            for axis, sign in product(range(3),(-1,1)):
                assert contains(shell, [sign*(i==axis) for i in range(3)])
        else:
            assert below==62 and len(shell)==9
            for seven in combinations(shell,7):
                assert any(contains(four,(0,0,0)) for four in combinations(seven,4))

    def visit(i,j,k,n,below,remaining):
        # Closed box with lower corner (i,j,k)/n and side 1/n.
        if k>j+1 or j>i+1 or k>i+1 or i+j>n:
            return 0
        near = [all(512*max(abs(b*x-n*u), abs(b*(x+1)-n*u))<=b*n
                    for x,u in zip((i,j,k),center)) for center,b,_ in candidates]
        low,high = 0,0
        unsettled = []
        for x,y,z in remaining:
            a,b,c = abs(2*(x*n+i)+1),abs(2*(y*n+j)+1),abs(2*(z*n+k)+1)
            center = a*a+b*b+c*c+3
            delta = 2*(a+b+c)
            if 25*(center+delta) < 242*4*n*n:
                below += 1
            elif 169*(center-delta) <= 1809*4*n*n:
                unsettled.append((x,y,z))
                low += 169*(center+delta) <= 1809*4*n*n
                high += 25*(center-delta) < 242*4*n*n
        if (near[0] or below+low>=68) and (near[1] or below+high<=68):
            return 1
        assert n<2**18, (i,j,k,n)
        return 1+sum(visit(2*i+r,2*j+s,2*k+t,2*n,below,unsettled)
                     for r,s,t in product(range(2),repeat=3))

    boxes = visit(0,0,0,1,0,points)
    print("Exact free edges 1809/169 and 242/25 verified in", boxes, "boxes")
    assert 2003**2*1809*25*25 < 1997**2*169*242*29

if __name__=="__main__":
    check()
