# How close can rational stages get?

For three binary coordinates $X,Y,Z$ write $D=X+Y$, $E=X+Z$, $F=Y+Z$ and $G=X+Y+Z$, using binary addition for labels. In the approximation problem, the sums of scores on two distinct points of a binary line should agree asymptotically regardless of which pair is used. The frame and matrix independence conditions must remain exact.

## A quantitative obstruction for separated scores

Translate a common lower endpoint to zero. Suppose each score lies in $[0,a]\cup[h,\infty)$ and choose $h\le k$ with $\Delta=2h-k-2a>0$. Let $u,v$ be the masses of $[0,a]$ and $[h,k]$ under a common law with product frame counts. Suppose every required pair-sum discrepancy has mean square at most $d$. Then

$$
u^2v\,\Delta^2\le 27d.
$$

This [theorem](lean/TetraStereo/Combinatorics/RationalBand.lean#L587) is independent of ambient dimension. It permits arbitrarily fine spacings within the two bands and unrestricted scores above $k$. If $a=0$ and $k=h$, it controls the first two atoms. If the masses or separation tend to zero, the bound can tend to zero as well.

The Lean version needs only two common frame splittings and two counts. In the $D,E,G$ frame the fraction below $h$ on all three axes is $u^3$. The fraction below $h$ on the first two axes and at most $k$ on the last is $u^2(u+v)$. The other frame is $X,Y,Z$. The nine comparisons are DXY, EXZ, FYZ, GDZ, GEY, GFX, FDE, YEG and ZDG, with ABC comparing AC to BC. The thresholds include $h$, $(2h+k)/2$ and the strict cut above $k$.

## A rational return that almost preserves every cut

In $N$ dimensions put $v(s)=(1,s,\ldots,s^{N-1})$. Span the first $k$ samples in a residue class modulo $m>0$ to get a cut. Translation by one is an invertible rational operator $T$ sending $v(s)$ to $v(s+1)$. Distinct residue classes have the smallest possible intersection dimensions by Vandermonde interpolation. Yet

* the return $T^m$ loses exactly one dimension from the intersection with the original residue-zero cut for $0<k<N$,
* the rank of $T^m-I$ is at least $N-1$.

[Return on cuts](lean/TetraStereo/Combinatorics/RationalJet.lean#L221) · [Return on vectors](lean/TetraStereo/Combinatorics/RationalJet.lean#L231)

This gives a rational two-direction mechanism. The following two tests concern specific polynomial models for extending such behavior. Neither asserts that all rational constructions have those forms.

### Weighted reversals

Evaluate polynomials of degree below $2k$ on $0,\ldots,N-1$ with nonzero rational coordinate weights to obtain $W$. For $U$ use polynomials of degree below $k$ multiplied by

$$
\prod_{i=0}^{k-1}(X-k-i-1/2)
$$

with the same weights. A reversal $R$ may independently rescale every reversed coordinate by any nonzero rational. For $N\ge 4k+1$, [Lean proves](lean/TetraStereo/Combinatorics/WeightedReversal.lean#L244)

$$
\operatorname{codim}_U(U\cap RU)+\operatorname{codim}_W(W\cap RW)\ge k.
$$

### Three directions on a triangular grid

Index a shell of total score $N$ by $i,j\ge0$ with third coordinate $N-i-j\ge0$. Pad the rest of the square by zero. A cut at $a$ in the third coordinate requires $a+i+j\le N$ at every nonzero entry. For the other two cuts try a row and a column interpolation rule. Write

$$
B_b(s)=\prod_{r=0}^{b-1}(t+s+r),\qquad t\in\mathbb Q,\quad t+n\ne0\quad(n\ge0).
$$

At row cut $b$, require $v_{ij}=B_b(i+j)f_j(i)$ throughout the square, with $\deg f_j\le N-b$. The column rule at $c$ is its transpose with $B_c$. A cutoff larger than $N$ gives zero. These rules are nested since each extra factor costs one degree.

For instance take $N=4$ and $(a,b,c)=(1,2,1)$. The row intersection with the first cut has dimension three, the column intersection with it has dimension six. Indeed each padded zero at a distinct argument removes one polynomial coefficient until the row vanishes. The coordinate model permits one common direction. The interpolation model permits none.

**Why the loss persists.** The coordinate comparison space has one dimension per corner cell $i\ge b,\ j\ge c,\ a+i+j\le N$. In the interpolation space the corner values determine the array. If all are zero, each row with $j\ge c$ has enough zeros to vanish. Every column then vanishes. This gives an [upper bound on every shell](lean/TetraStereo/Combinatorics/RationalGrid.lean#L294).

When $b=c+k$, $N=a+b+c+d$, $0\le d<k$ and $2d<c$, [the whole intersection vanishes](lean/TetraStereo/Combinatorics/RationalGrid.lean#L216). After dividing out $B_c$, the row and column degrees are at most $N-c$. The excess $k$ row factors force zeros at negative shifts $-(t+c+j+r)$ for $0\le r<k$. Interpolating across rows propagates those zeros beyond their original locations. Together with the ordinary grid zeros they exceed the row degree.

Fix an integer $r\ge1$, cutoffs $(9r,15r,9r)$ and $q=1-1/(18r)$. Assign each cell in shell $N$ weight $(1-q)^3q^N$, the weight from three independent geometric coordinates. For **every** finite sum over $0\le N<M$ with $M\ge36r$, the weighted sum of the corner counts minus the corresponding intersection dimensions is at least

$$
\frac{1}{93312}.
$$

This is the [unnormalized difference](lean/TetraStereo/Combinatorics/RationalGrid.lean#L407) with those fixed weights. On $35r\le N<36r$ each of $r$ shells loses at least $r^2$ dimensions and $q^N\ge1/16$. No other shell can compensate. The bound concerns this geometric mixture, not Gaussian scores in general.

**Can changing just the columns help?** On the boundary $N=a+b+1$ suppose only that the surviving two rows obey $v_{i1}=e_i v_{i0}$ for fixed nonzero rational multipliers $e_i$. A nonzero array forces

$$
e_0t(t+1+b)=e_1(t+1)(t+b).
$$

For fixed $N,t,e$ there is [at most one positive value of $b$](lean/TetraStereo/Combinatorics/RationalGrid.lean#L519) for which such an array exists. This excludes that entire class of column replacements when two boundary cuts are needed. Coupling different columns or using higher-dimensional fibers goes beyond this test.

## The unresolved target

A successful sequence must avoid the separated-band obstruction, satisfy the [exact independence criterion](INDEPENDENCE.md) at every finite stage, and control every required score sum. See the [signed approximation criterion](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/nested-geometry/CRITERION.md) for the full hypotheses. The tests here neither construct such a sequence nor exclude one.
