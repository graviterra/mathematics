"""Conservative palette prices for five independent private sites."""
from itertools import combinations
from collections import Counter


def partitions(n):
    if n==0:
        yield []
    else:
        for p in partitions(n-1):
            for c in range(max([0]+p)+2):
                yield p+[c]


def degree_bound(m,d):
    if m==5:
        return [12,8,6,6,4,0][d]
    r = m-d
    return max(b*d+b*(r-b)+(r-b)*(r-b-1) for b in range(r+1))


def bounds():
    for p in partitions(5):
        if 0 not in p:
            continue
        size = Counter(p)
        for d in range(6):
            active = Counter(p[:d])
            a = active[0]
            h = min(11 if a==1 else 10*a,11*a) + 4*(d-a)
            cross=sum(m*n for i,m in size.items() for j,n in size.items() if i<j)
            cap = min(12,cross+sum(degree_bound(m,active[i]) for i,m in size.items()))
            for e in range(11-cross):
                for t in range(cap+1):
                    b = max(0,t-5,2*t-15)
                    v = 5-e
                    if e >= 8:
                        v=max(v, 5-(5-d)*(4-d)//2-2*(e==8))
                    P=15*(5-e)+9*v
                    A=525-30*t+5*b-5*h
                    yield (d,e,p,t,h,b,P,A,6*A+11*P,A+2*P)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cases=list(bounds())
    print(len(cases), 'profiles')
    for d in range(6):
        subset = [r for r in cases if r[0]==d]
        regular = [r for r in subset if not (r[1]==10 and r[3]>=7 or r[1]==9 and r[3]>=9)]
        print(d, 'all', min(r[-2] for r in subset), min(r[-1] for r in subset),
              'regular',min(r[-2] for r in regular),min(r[-1] for r in regular))
        assert all(r[-2]>=-60 and r[-1]>=-30 for r in subset)
        assert all((r[-2]>=564 and r[-1]>=94) or
                (d==0 and r[1]==8 and r[3]>=11 and r[-2]>=468 and r[-1]>=66)
                for r in regular)


if __name__ == '__main__':
    main()
