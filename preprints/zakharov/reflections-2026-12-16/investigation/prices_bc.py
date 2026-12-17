"""The integer-only local check in MERGE.md. Inputs are written hypotheses."""
from math import comb


def options(k, d):
    for m in range(2, 10):
        for e in range(comb(k, 2) + 1):
            h = min(2*d if m == 9 else 4*d, 3*d if d >= 2 else 4*d)
            t = m
            cap = comb(k-d, 2)
            if e > comb(k-1, 2):
                t = min(t, [0,0,2,4,8,9][k-d]+d*(k-d))
                cap = min(cap, [0,0,1,2,4,4][k-d])
                if k-d == 4 and (m == 9 or e > 4 + k*(k-1)//2-6):
                    cap = min(cap, 3)
                    if d == 0:
                        t = min(t, 7)
            active = max(0, e-comb(k,2)+comb(d,2))
            for x in range(cap+1):
                for y in range(min(t-2*x, e-active-x)+1):
                    a = 2*x + y
                    if k == 5 and e >= 9 and a == 9:
                        continue
                    # A matching color pair requires a parallelogram in Q.
                    pair_cap = comb(m-a,2) + min(d,a//2)
                    # This expression is nonincreasing in a until a=m-1.
                    # For a=m-1 odd (m even), allow t=m as well.
                    pair_cap = max(pair_cap,min(d,m//2))
                    yield x, y, e-x-y, min(h,pair_cap), e, m


if __name__ == "__main__":
    for k in range(1,6):
        print('sites', k, 'budget', 6*k)
        for d in range(k+1):
            worst=max((6*x+3*y+z+h, (x,y,z,h,e,m))
                      for x,y,z,h,e,m in options(k,d))
            if worst[0] > 6*k:
                raise ArithmeticError((k,d,worst))
            print('active', d, 'worst', *worst)
