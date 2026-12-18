# Exact finite checks

These are external calculations, separate from the Lean proofs. The script needs Python 3, NumPy and SymPy. Run it from this directory with assertions enabled.

    sed -n '/^```python$/,/^```$/p' EXAMPLES.md | sed '1d;$d' | OPENBLAS_NUM_THREADS=1 python3 -B -

```python
from itertools import combinations
from fractions import Fraction
from sympy import ZZ, Poly, symbols
from sympy.polys.matrices import DomainMatrix as DM

def matrix(rows):
    return DM.from_list(rows,ZZ)

def views(p,A):
    G={frozenset((u*a+c)%p for a in A) for u in range(1,p) for c in range(p)}
    assert len(G)==p*(p-1)
    return sorted(G,key=sorted)

def incidence(Z,start,p):
    pairs=list(combinations(range(start,p),2))
    return matrix([[int(i in z and j in z) for i,j in pairs] for z in Z])

def profile(p,A,control):
    G=views(p,A)
    Z=[x for x in G if 0 in x]
    m=p//2
    g={17:3,19:2}[p]
    assert len({pow(g,i,p) for i in range(p-1)})==p-1
    R=[len(A&{(a+pow(g,i,p))%p for a in A}) for i in range(m)]
    X=symbols('X')
    polynomial=Poly(sum(c*X**i for i,c in enumerate(R)),X,domain=ZZ)
    blind=polynomial.gcd(Poly(X**m-1,X,domain=ZZ)).as_expr()
    assert blind=={17:X**2+1,19:X**2+X+1}[p]
    W=incidence(Z,1,p)
    _,_,ind=W.rref_den()
    r=len(ind)
    d=len(incidence(G,0,p).rref_den()[2])
    assert (d,r)=={(17,False):(118,99),(19,False):(151,131),
                  (17,True):(134,118),(19,True):(169,151)}[p,control]
    # Exactly p-1 dimensions always disappear here from functions
    # (1-x_0)x_i. Check independence on presentations without the root.
    without=matrix([[int(i in z) for i in range(1,p)] for z in G if 0 not in z])
    assert len(without.rref_den()[2])==p-1
    # The only translation-invariant information of degree two is
    # spanned by the shifted rows of pair counts.
    assert len(matrix([R[i:]+R[:i] for i in range(m)]).rref_den()[2])==m-2
    assert ((p-1)*r>(len(A)-1)*(p-len(A))*(len(Z)-r))==control
    print('profile',p,'control' if control else 'exception',R,blind,d,r,flush=True)
    if control:return
    B=W.extract(range(len(Z)),ind)
    Q,den=(B.transpose()*B).inv_den()
    P=(B*Q*B.transpose())
    M=[[int(u) for u in row] for row in P.to_list()]
    den=int(den)
    assert P*P==P.scalarmul(ZZ(den))
    assert P*W==W.scalarmul(ZZ(den))
    assert P==P.transpose() and den!=0
    k=len(A)
    N=len(Z)
    scores=[]; after=[]; lower=[]; newmass=0
    # Dilation of a root gives the other p-2 representatives.
    seeds=[frozenset((x-a)%p for x in A) for a in sorted(A)]
    assert len({frozenset(u*i%p for i in s) for s in seeds for u in range(1,p)})==N
    for b in seeds:
        idx=Z.index(b)
        w=[1-len(b-z) for z in Z]
        row=M[idx]
        grad=[sum(u*v*a for u,v,a in zip(row,col,w)) for col in M]
        num=[(k-2)*den*u+v for u,v in zip(row,grad)]
        old=Fraction(sum(x*x*a for x,a in zip(row,w)),den**2)
        new=Fraction(sum(x*x*a for x,a in zip(num,w)),(k-2)**2*den**4)
        lo=old+Fraction(sum(x*x for x in grad),(k-2)*den**4)
        assert new>=lo>0
        scores.append(old); after.append(new); lower.append(lo)
        newmass+=Fraction(sum(x*x for x in num),(k-2)**2*den**4)
    assert sum(v<=0 for v in scores)=={17:2,19:0}[p]
    assert newmass*(p-1)>r
    print('corrected',p,'old min',float(min(scores)),'bound min',float(min(lower)),
          'new min',float(min(after)),'R1',float(newmass*(p-1)),flush=True)

for p,A,C in [(17,{2,3,4,5,7,9,10,11},{0,1,2,3,4,6,8,12}),
              (19,{0,1,2,5,7,8,9,11,14},{0,1,2,3,4,5,7,11,13})]:
    assert sum(1<<i for i in A)=={17:3772,19:19367}[p]
    profile(p,A,False)
    profile(p,C,True)

# A fixed-color obstruction. The final assertions check integers only.
p=19
A=set(range(p))-{0,1,2,5,8}
Z=[x for x in views(p,A) if 0 in x]
seeds=[frozenset((x-a)%p for x in A) for a in sorted(A)]
assert len(Z)==252
assert {frozenset(u*i%p for i in s) for s in seeds for u in range(1,p)}==set(Z)
W=incidence(Z,1,p)
rows=W.to_list()
assert len(W.rref_den()[2])==153
for a,b in zip(sorted(A),seeds):
    j=Z.index(b)
    w=[max(0,len(b-z)-1) for z in Z]
    H=W.transpose()*matrix([[q*u for u in row] for q,row in zip(w,rows)])
    v=matrix([[u] for u in rows[j]])
    c,D=H.solve_den(v)
    h=[int(row[0]) for row in (W*c).to_list()]
    D=int(D)
    # No trust in the solver. Verify reproduction on the constant, every
    # single and every pair, including the marked root and repetitions.
    weights=[z*u for z,u in zip(w,h)]
    assert sum(weights)==D and D!=0
    for i in range(p):
        for l in range(i,p):
            assert sum(q for q,z in zip(weights,Z) if i in z and l in z)==D*int(i in b and l in b)
    budget=sum(z*u*u for z,u in zip(w,h))
    assert 0<budget<D*D
    print('dual root',a,'cost',float(Fraction(budget,D*D)),flush=True)

# A proof by rational enclosures that the combined return need not
# grow on its first step. NumPy proposes integers. The final checks
# use only exact integers.
import numpy as np
p=29
A={0,1,2,3,4,5,6,8}
def enclose(B):
    Z=[z for z in views(p,B) if 0 in z]
    M=np.array(incidence(Z,1,p).to_list(),dtype=np.int64)
    r=min(M.shape)
    den=10**9
    Y=np.rint(np.linalg.pinv(M)*den).astype(np.int64)
    assert max(map(abs,map(int,Y.flat)))*M.shape[1]<2**62
    V=M@Y
    delta=r*den**2-2*den*sum(map(int,V.diagonal()))+sum(int(u)**2 for u in V.flat)
    assert 0<=delta and delta*10**8<den**2
    return Z,V,r,den
z0,_,r0,_=enclose(A)
Z,V,r,den=enclose(set(range(p))-A)
assert (r0,len(z0),r,len(Z))==(224,224,378,588)
q=sum((p+1-len(b-z))**2*int(V[i,j])**2
      for i,b in enumerate(Z) for j,z in enumerate(Z))
# The Frobenius norm of the unprojected weighted matrix changes by
# at most (30/29)*10^-4. The displayed rational upper bound leaves
# more slack than the resulting difference of squared norms.
assert q * 100 < 7250**2 * den**2
assert 100*(q+r0*(p+1)**2*den**2)<(100*(r+r0)-20)*den**2*p**2
print('29-site first-step upper estimate before rounding allowance',
      float(Fraction(q+r0*(p+1)**2*den**2,den**2*p**2)),flush=True)

assert 224*30**30>602*29**30
print('All checks passed.')

```
