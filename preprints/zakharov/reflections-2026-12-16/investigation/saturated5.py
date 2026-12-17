"""Finite transport over a simplex of five private sites, at most one missing conflict."""
from collections import Counter
from itertools import combinations, product


def positive_negative_test(v, missing, strict):
    """v has positive total mass. Certify it belongs to its mass times the extension hull."""
    p = sum(max(x,0) for x in v)
    n = sum(max(-x,0) for x in v)
    if p < 2*n+strict:
        return False
    if missing is None:
        return True
    for i,j in (missing, missing[::-1]):
        if v[j] < 0 and p-max(v[i],0) < -2*v[j]+strict:
            return False
    return True


def forced(x, a, m, missing):
    """All returned y are interior in A if x belongs to A."""
    base,remainders = zip(*(divmod(a*z,m) for z in x))
    for chosen in combinations(range(5), 1-sum(base)):
        v = tuple(m*(i in chosen)-remainders[i] for i in range(5))
        if positive_negative_test(v,missing,1):
            yield tuple(base[i]+(i in chosen) for i in range(5))


def possible(missing, split=True):
    for head in product(range(6), repeat=4):
        if split and sum(head[:2])%3 != 2:
            continue
        r = head+((1-sum(head))%6,)
        k = 1+(sum(r)-1)//6
        w = next((tuple(6*(i in c)-r[i] for i in range(5))
                  for c in combinations(range(5),k)
                  if positive_negative_test(tuple(6*(i in c)-r[i] for i in range(5)),missing,1)),None)
        assert w is not None and sum(w)==5
        for j in range(5):
            x = tuple(6*(i==j)-w[i] for i in range(5))
            if not any(min(y)<0 for m in range(2,8) for a in range(1,m) for y in forced(x,a,m,missing)):
                yield x


def excluded(x,missing):
    result = set()
    for i,j in product(range(5), repeat=2):
        if (i<2)==(j<2):
            continue
        u = tuple(2*(k==i)-(k==j) for k in range(5))
        if x!=u and any(positive_negative_test(tuple(m*y-z for y,z in zip(u,x)),missing,0)
                        for m in range(2,9)):
            result.add((i,j))
    return result


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    signatures = ((3,(1,1,-1,-1,-1)), (3,(1,-1,-1,-1,-1)), (7,(1,1,2,2,4)), (7,(1,1,1,2,4)))
    unrestricted = list(possible(None,False))
    assert len(unrestricted)==325
    for p,f in signatures:
        values = {sum(a*b for a,b in zip(x,f)) for x in unrestricted}
        levels = sorted(v for v in values if v%p==0)
        assert len(levels)<=3 and all(z%p for z in f)
        print(f, p, levels)
    coords = {x[0] for x in unrestricted}
    assert min(coords)>=-3 and max(coords)<=5
    for p in (3,5):
        levels = sorted(v for v in coords if v%p==0)
        assert len(levels)<=3
        print("isolated",p,levels)
    f = (1,1,-1,-1,0)
    levels = sorted({sum(a*b for a,b in zip(x,f)) for x in unrestricted if x[4]%2==0 and sum(a*b for a,b in zip(x,f))%3==0})
    assert levels==[-3,3]
    print("isolated 2 and core 3",levels)
    for missing in (None, (0,1), (0,2), (2,3)):
        sites = set(possible(missing))
        layers = Counter(sum(x[:2]) for x in sites)
        assert set(layers) <= {-4,-1,2,5}
        outside = [x for x in sites if sum(x[:2])==-4]
        assert all(x[:2]==(-2,-2) for x in outside)
        high = [x for x in sites if sum(x[:2])==5]
        assert len(high)+len(outside)<=7
        if missing is None:
            assert len(high)+len(outside)<=3
        assert all(len(excluded(x,missing))>=1 for x in high)
        for x,y in combinations(high,2):
            if x[0]!=y[0]:
                wasted = excluded(x,missing) | excluded(y,missing)
                extra = int(missing==(0,2) and not (wasted & {(0,2),(2,0)}))
                assert len(wasted)+extra>=4
        print(missing, sorted(layers.items()),'outer sites',len(high)+len(outside))


if __name__=='__main__':
    main()
