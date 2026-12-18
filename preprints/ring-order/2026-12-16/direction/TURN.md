# A 29-site ring with its minimum at step one

The ring marks 0, 1, 2, 3, 4, 5, 6 and 8 modulo 29. At each step the two colors contribute separately. The calculation below proves these enclosures with rational arithmetic.

| Step | Joint return |
|---:|---:|
| 0 | 602 |
| 1 | (599.0, 599.2) |
| 2 | (599.6, 599.9) |
| 3 | (603.3, 603.9) |

The gain increases monotonically by the [convexity theorem](../lean/TetraStereo/Combinatorics/FourLawWConvex.lean). Therefore the minimum is unique, growth begins on the transition from one to two, and the first return above the initial value is at step three. The [Lean implication](../lean/TetraStereo/Combinatorics/FourLawXResults.lean) has the two ranks and four interval endpoints as hypotheses. The following calculation checks these inputs separately. The earlier proof established the weaker upper limit of fifteen steps for exceeding the initial value.

## Why the finite check works

For one color, list the distinct affine presentations with a mark at zero. M is the matrix of all unordered pairs of distinct sites away from zero, with a 1 when both are marked. Each row has the same number k−1 of marks away from the fixed site. Summing over the pairs through a given site gives its indicator multiplied by k−2. A second sum gives a nonzero constant. In these two cases k is 8 or 21. Thus the column space is precisely the space of restrictions of degree-at-most-two tests.

Let P be its orthogonal projector and r the smaller matrix dimension. Use NumPy only to propose integer coefficients. Form V as M times the candidate matrix divided by a fixed denominator. All columns of V are in the range of P. Consequently

    r − 2 tr(V) + ‖V‖²_F = (r − rank M) + ‖P − V‖²_F.

The script verifies the left hand side is less than 9 times 10⁻¹² using exact integers. The rank deficit must vanish. The projector error is less than 3 times 10⁻⁶. This establishes ranks 224 and 378. The smaller color has full row rank, so the [exact return theorem](../lean/TetraStereo/Combinatorics/FourLawXCeiling.lean) gives its contribution as 224 (30/29)^(2j).

For the other color the exact matrix iteration starts at P. At each tick multiply each entry indexed by (b,z) by (30−|b∖z|)/29, then right multiply by P. Denote entrywise weighting by W. Its Frobenius operator bound is 30/29. The squared Frobenius norm at step j equals the one-color return by the [mass identity](../lean/TetraStereo/Combinatorics/FourLawWTotal.lean).

Use an integer grid with denominator D and approximate projector Q. Rounding contributes at most N/(2D) to the Frobenius norm at each step for an N by N matrix. Write ε for the bound on ‖P−Q‖_F including this rounding, and E for the current error between exact and computed states X and R. Then

    W(X) P − W(R) Q = W(X−R) P + W(R) (P−Q).

The projection is contractive, the script verifies ‖R‖_F < 20, and the next error including rounding is bounded by (30/29)(E+20ε)+N/(2D). The squared norm has error at most E(40+E) using the updated E. The code checks conservative upper bounds on every fixed-width integer matrix product. Remaining certificate arithmetic uses Python integers and fractions. Reproducing this proof only requires a candidate that passes the inequalities.

## Reproduce

Use Python 3 with NumPy and assertions enabled. The saved output is in [turn.log](turn.log).

    sed -n '/^```python$/,/^```$/p' TURN.md | sed '1d;$d' | OPENBLAS_NUM_THREADS=1 python3 -B -

```python
from itertools import combinations
from fractions import Fraction
import numpy as np
if not __debug__:
    raise RuntimeError("Enable assertions for this check.")
p=29
A={0,1,2,3,4,5,6,8}
def enclose(B):
    G={frozenset((u*a+c)%p for a in B) for u in range(1,p) for c in range(p)}
    Z=[z for z in sorted(G,key=sorted) if 0 in z]
    pairs=list(combinations(range(1,p),2))
    M=np.array([[int(i in z and j in z) for i,j in pairs] for z in Z],dtype=np.int64)
    r=min(M.shape)
    den=10**9
    Y=np.rint(np.linalg.pinv(M)*den).astype(np.int64)
    assert max(map(abs,map(int,Y.flat)))*M.shape[1]<2**62
    V=M@Y
    delta=r*den**2-2*den*sum(map(int,V.diagonal()))+sum(int(u)**2 for u in V.flat)
    assert 0<=delta and delta*10**12 < 9*den**2
    return Z,V,r,den
z0,_,r0,_=enclose(A)
Z,V,r,den=enclose(set(range(p))-A)
assert (r0,len(z0),r,len(Z))==(224,224,378,588)
W=np.array([[30-len(b-z) for z in Z] for b in Z],dtype=np.int64)
D=10**7
N=len(Z)
def largest(X):
    return max(abs(int(u)) for u in X.flat)
assert largest(V)+50 < 2**63
P=(V+50)//100
R=P.copy()
eps=Fraction(3,10**6)+Fraction(N,2*D)
err=eps
for j,(lo,hi) in enumerate([(5990,5992),(5996,5999),(6033,6039)],1):
    norm2=Fraction(sum(int(u)**2 for u in R.flat),D**2)
    assert norm2 < 20**2
    assert 1<=W.min() and W.max()<=30
    assert 30*largest(R)*max(1,largest(P))*N+29*D < 2**63
    T=(W*R)@P
    R=(T+29*D//2)//(29*D)
    err=Fraction(30,29)*(err+20*eps)+Fraction(N,2*D)
    norm2=Fraction(sum(int(u)**2 for u in R.flat),D**2)
    assert norm2 < 20**2
    mid=norm2+224*Fraction(30,29)**(2*j)
    rad=err*(40+err)
    assert Fraction(lo,10)<mid-rad and mid+rad<Fraction(hi,10)
    print(f"{lo}/10 < J({j}) < {hi}/10")
print('29-site reversal certified.')
```
