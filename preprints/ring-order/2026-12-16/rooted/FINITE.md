# Finite test of the sufficient conditions

**These are reproducible integer computations outside Lean.** The general sufficient conditions are proved in Lean. This audit checks a cover of the classes by those conditions without searching pairs of candidate records.

| Prime | All classes | Minority ≥ 7 | No selector among these | Large symmetry | Rank test after symmetry | Explicit fit required |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 17 | 261 | 170 | 20 | 1 | 18 | 1 |
| 19 | 805 | 662 | 31 | 2 | 28 | 1 |
| 23 | 8,385 | 8,082 | 1 | 1 | 0 | 0 |
| 29 | 331,185 | 330,396 | 24,476 | 4 | 24,472 | 0 |
| 31 | 1,155,735 | 1,154,690 | 20,669 | 3 | 20,666 | 0 |
| Total | 1,496,371 | 1,494,000 | 45,197 | 11 | 45,184 | 2 |

The counts in the last three columns partition the fourth column in test order. An earlier match can satisfy later conditions too. The classes with at most six minority sites are handled by [the minority theorem](../lean/TetraStereo/Combinatorics/FourSparse.lean).

## Exact certificates

[The integer witnesses](fits.json) give marked positions, a rooted target, and triples [i,j,c] giving the polynomial Σ c zᵢ zⱼ. The sum of weighted scores uses every distinct rooted presentation once. The third example gives an additional check at length 29. Its marked positions are A + 12A with A = {0,1,3}. Its pair counts are invariant under multiplication by 12, whereas the word has no nonidentity centered multiplier.

| p | k | Rooted blocks N | Exact r | (p−1)r − (k−1)(p−k)(N−r) | Score |
| --- | ---: | ---: | ---: | ---: | ---: |
| 17 | 8 | 128 | 99 | −243 | 144 |
| 19 | 9 | 162 | 131 | −122 | 108 |
| 29 | 9 | 252 | 252 | 7,056 | 158 |

The 17- and 19-site examples fail even the optimized strict rank test. Their positive scores establish that the more general quadratic test is strictly stronger on these inputs. Numerical least squares helped select the integer coefficients. The check itself uses only the integers. For each of these three matrices the unordered pair columns on nonroot sites span the full quadratic restriction space. On a slice with k−1 ≥ 2 nonroot marks, summing the pairs through a site gives k−2 times its indicator, and summing all pairs gives a nonzero constant.

## Audit method

1. Choose the minority color. For a nonempty set, translate it to sum zero modulo p. This presentation is unique up to multiplication because k is invertible modulo p. Take the least mask among multipliers. Check the total independently by Burnside counting.
2. Read the additive pair counts in cyclic order of the nonzero directions modulo sign. For a divisor r of the number of directions, r times the sum of squared residue-class totals modulo r gives the energy of all characters whose orders divide r. Subtract the exact lower-order energies. A zero energy at any nontrivial order detects a missing character because the counts are integers and primitive roots of the same order are conjugate. The spin and mark pair counts differ by rescaling and an additive constant. This uses [the prior selector criterion](../lean/TetraStereo/Combinatorics/FourLawQPrime.lean).
3. Count the multipliers preserving the centered word. The multiplicative group is cyclic, so that count is the maximum order. For a set X of k marks and stabilizer size s the number of rooted blocks is k(p−1)/s.
4. For a marked root a set Zₐ(d) = 1 if a+d belongs to X. Rows of the rooted pair matrix index a and an invertible step d. Columns index a nonzero shift j and a nonzero ratio t. The entries are Zₐ(dj) Zₐ(djt). Repeated presentations do not change rank. Fourier transformations in d and j split the matrix into blocks with entries Σᵤ χ(u) Zₐ(u) Zₐ(ut). Each tested rank modulo a prime congruent to one modulo p−1 lower-bounds the complex rank. A minor nonzero after reduction at a primitive root is nonzero before reduction. The complex ranks are equal for characters of the same order by conjugacy. The program therefore multiplies one lower bound by the number of characters of that order. It uses signed 32-bit arithmetic for these small modular blocks with explicit size checks. The rank of the original real integer matrix is its complex rank.
5. For the two remaining classes check equivalence to the supplied examples and verify each weighted score. Compute the three example ranks again by exact integer matrix elimination.

## Run the check

From the archive root use Python 3 with NumPy 2.3.5 and SymPy 1.14.0. Keep assertions enabled. The [recorded output](finite.log) reports the residual masks, field moduli and chosen primitive roots. The finite code is for these five lengths only.

```bash
awk '/^```python$/{p=1;next} /^```$/{p=0} p' FINITE.md | OPENBLAS_NUM_THREADS=1 python3 -B -
```

```python
import numpy as np, collections, json
from math import gcd
def centered(p):
 # only p <= 31
 m=p//2;mask=(1<<m)-1
 def lut(start,stop,d):
  z=np.zeros(1<<(stop-start),np.uint32)
  for i in range(stop-start):
   b=1<<i;z[b:2*b]=z[:b]+np.uint32(1<<(((i+start)*d)%p))
  return z
 maps=[(lut(0,m,d),lut(m,p,d)) for d in range(2,p)]
 def sums(start,stop):
  z=np.zeros(1<<(stop-start),np.int32)
  for i in range(stop-start):
   b=1<<i;z[b:2*b]=z[:b]+(i+start)
  return z%p
 x=sums(0,m);y=sums(m,p)
 out=[];size=0
 for t in range(p):
  a=np.flatnonzero(x==t).astype(np.uint32)
  b=np.flatnonzero(y==(-t)%p).astype(np.uint32)
  S=(a[:,None] | (b<<m)[None,:]).ravel()
  S=S[np.bitwise_count(S)<=m]
  size+=len(S)
  for L,R in maps:
   S=S[S<=(L[S&mask]|R[S>>m])]
  out.append(S)
 assert size==1+(2**m*2**(p-m-1)-1)//p
 V=np.concatenate(out)
 # independent class count
 cycles=0
 for d in range(1,p):
  for a in range(p):
   seen=set();n=0
   for i in range(p):
    if i not in seen:n+=1
    while i not in seen:
     seen.add(i)
     i=(a+i*d)%p
   cycles+=1<<n
 assert len(V)*2*p*(p-1)==cycles
 return V

def info(p):
    v=centered(p)
    S=v[np.bitwise_count(v)>=7]
    n=p-1
    g=next(a for a in range(2,p) if len({pow(a,i,p) for i in range(p-1)})==n)
    m=n//2
    mask=(1<<p)-1
    C=np.array([np.bitwise_count(S & ((S>>a)|((S<<(p-a))&mask)))for a in [pow(g,i,p)for i in range(m)]],dtype=np.int64)
    live={}
    ok=np.ones(len(S),bool)
    for r in range(1,m+1):
        if m%r:continue
        e=r*np.sum(C.reshape(m//r,r,len(S)).sum(0)**2,axis=0)
        for d,z in live.items():
            if r%d==0:e-=z
        assert np.all(e>=0)
        live[r]=e
        if r>1:ok &= e>0
    print(p,len(v),len(S),len(S[~ok]),flush=True)
    return S[~ok]

def classify(p):
    S=info(p)
    n=p-1; m=n//2
    l=next(b*n+1 for b in range(200,400) if all((b*n+1)%q for q in range(2,1+int((b*n+1)**.5))))
    g=next(a for a in range(2,p) if len({pow(a,i,p) for i in range(n)})==n)
    t=next(j for j in range(2,l) if pow(j,n,l)==1 and len({pow(j,i,l) for i in range(n)})==n)
    inv=np.array([0]+[pow(i,-1,l) for i in range(1,l)],np.int32)
    assert l**2 < 2**31 and n*l<2**31
    D=np.array([pow(g,i,p)for i in range(n)])
    inds=(np.arange(n)[:,None]+np.arange(n))%n
    J=[j for j in range(1,n+1) if n%j==0]
    W=np.array([[pow(t,j*i,l) for i in range(n)] for j in J],np.int32).T
    counts=np.array([sum(gcd(i,n)==j for i in range(n))for j in J])
    assert sum(counts)==n
    N=np.arange(p)
    def rank(A):
        rows=np.arange(len(A))
        count=np.zeros(len(A),np.int32)
        for a in range(A.shape[1]):
            idx=(A[:,a,:]!=0).argmax(1)
            w=A[rows,a,idx]
            count+=w!=0
            B=A[:,a+1:,:]
            c=inv[w,None]*A[:,a,:]%l
            B-=B[rows,:,idx,None]*c[:,None,:]
            B%=l
        return count
    stats=collections.Counter()
    bad=[]
    for k in range(7,m+1):
        subset=S[np.bitwise_count(S)==k]
        for i in range(0,len(subset),128):
            v=subset[i:i+128]
            M=(v[:,None]>>N)&1
            roots=np.nonzero(M)[1].reshape(len(v),k)
            Z=M[np.arange(len(v))[:,None,None],(roots[:,:,None]+D)%p].astype(np.int32)
            A=Z[:,:,inds]*Z[:,:,None,:]
            A=(A@W)%l
            r=rank(A.transpose(0,3,1,2).reshape(-1,k,n).copy()).reshape(len(v),len(J))@counts
            stab=(M[:,(D[:,None]*N)%p]==M[:,None,:]).all(2).sum(1)
            b=k*n//stab
            assert np.all(r<=b)
            for item,s,rank0,N0 in zip(v,stab,r,b):
                if s**5>(p-s)**3:stats['large']+=1
                elif n*rank0>(k-1)*(p-k)*(N0-rank0):stats['tight']+=1
                else:
                    bad.append((int(item),int(s),int(rank0),int(N0)))
                    stats['left']+=1
    print(p,l,t,stats,bad[:4],flush=True)
    return bad

expected={17:[(3772,1,99,128)],19:[(19367,1,131,162)],23:[],29:[],31:[]}
fits=json.load(open('fits.json'))
for p,remaining in expected.items():
    assert classify(p)==remaining
    for mask,s,r,b in remaining:
        X=next(set(row['marked']) for row in fits if row['prime']==p)
        assert any(sum(1<<((a+d*i)%p) for i in X)==mask for a in range(p) for d in range(1,p))

from itertools import combinations
from json import load
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
for case in load(open("fits.json")):
    n,marks = case["prime"],set(case["marked"])
    b = set(case["target"])
    rows = set()
    for u in range(1,n):
        for v in range(n):
            y=frozenset((v+u*i)%n for i in marks)
            if 0 in y:
                rows.add(y)
    assert len(rows)==case["rooted_views"] and b in rows
    assert all(0<i<j<n for i,j,c in case["terms"])
    samples=[]
    for y in rows:
        val = sum(c for i,j,c in case["terms"] if {i,j} <= y)
        if y==b: assert val==case["peak"]
        samples.append((len(b-y),val))
    score=sum((1-d)*v*v for d,v in samples)
    assert score==case["score"] and score>0
    assert sum(v*v for d,v in samples)==case["mass"]
    pairs=list(combinations(range(1,n),2))
    A=DomainMatrix.from_list([[int(i in y and j in y) for i,j in pairs]for y in rows], ZZ)
    r=A.rank()
    k,N=len(marks),len(rows)
    H=[d for d in range(1,n) if any({(a+d*i)%n for i in marks}==marks for a in range(n))]
    C=[len(marks & {(i+j)%n for i in marks}) for j in range(n)]
    D=[d for d in range(1,n) if all(C[j*d%n]==C[j] for j in range(n))]
    P=DomainMatrix.from_list([[C[i*j%n] for i in range(1,1+n//2)] for j in range(1,1+n//2)],ZZ)
    print('p',n,'k',k,'N',N,'rank',r,'deficit',N-r,'rank slack',(n-1)*r-(k-1)*(n-k)*(N-r),'score',score,'word multipliers',H,'pair multipliers',D,'pair rank',P.rank(),flush=True)

print('All finite checks passed')
```
