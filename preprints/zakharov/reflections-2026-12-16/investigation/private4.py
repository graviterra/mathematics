from itertools import combinations

def bounds():
    edges = list(combinations(range(4), 2))
    for d in range(5):
        for mask in range(1, 16):
            interior = {i for i in range(4) if mask >> i & 1}
            h = sum(11 if i in interior else 4 for i in range(d))
            max_e = sum((i in interior) == (j in interior) for i,j in edges)
            max_t = 0
            for i,j in edges:
                n = int(j >= d or i not in interior) + int(i >= d or j not in interior)
                max_t += n if i >= d and j >= d else min(n,1)
            for e in range(max_e + 1):
                for coplanar in (False, True):
                    t = min(max_t, 4 if coplanar else 8)
                    if len(interior) == 4 and d == 2:
                        t = min(t,4)
                    if e == 6 and coplanar and d == 3:
                        t = min(t,1)
                    b = max(0,t-4,2*t-12)
                    v = 4-e
                    if e == 6 and not coplanar:
                        v = 4 - (4-d)*(3-d)//2
                    P = 15*(4-e)+9*v
                    A = 420-30*t+5*b-5*h
                    value6, valueinf = 6*A+11*P, A+2*P
                    yield (d,e,coplanar,mask,t,h,b,P,A,value6,valueinf)
def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cases=list(bounds())
    print(len(cases), 'profiles')
    for d in range(5):
        subset = [r for r in cases if r[0]==d]
        print('d',d, 'at M=6', min(r[-2] for r in subset), 'asymptotic', min(r[-1] for r in subset))
        assert all(r[-2]>=564 and r[-1]>=94 for r in subset)
if __name__ == '__main__':
    main()
