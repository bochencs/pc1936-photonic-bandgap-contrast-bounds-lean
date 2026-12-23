"""Exact upper sum for the square first-gap integral. Python 3, standard library."""
from fractions import Fraction as F
from math import factorial

def check():
    # Alternating arctangent sums and Machin's formula give a lower bound.
    pi_lower = 16*sum(F((-1)**j,(2*j+1)*5**(2*j+1)) for j in range(6))
    pi_lower -= 4*sum(F((-1)**j,(2*j+1)*239**(2*j+1)) for j in range(3))
    assert pi_lower > F(314159,100000)
    n = 2048
    scale = 10**10
    cosine = []
    for j in range(n):
        x = F(314159*j,200000*n)
        upper = sum((-1)**r*x**(2*r)/factorial(2*r) for r in range(7))
        cosine.append(-((-scale*upper)//1))
    assert cosine[-1]>0
    assert all(x>=y for x,y in zip(cosine,cosine[1:]))
    total = 0
    for x in cosine:
        for y in cosine:
            term = x*y+x*x-scale*scale
            if term<=0:
                break
            total += term
    bound = F(total,(n*scale)**2)
    assert bound < F(20981,100000)
    rho = F(2087,1000)
    assert (4*rho+6-2*rho**2)/(8*(rho**2-1)) > F(20981,100000)
    print("Square integral rounded up", -((-bound*10**8)//1), "/ 10^8")
    print("First shared square gap requires index ratio above 2087/1000")

if __name__=="__main__":
    check()
