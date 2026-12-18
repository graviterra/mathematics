# A line must have many extension layers

The [uniform obstruction](GAP.md) excludes a zero-defect sequence. The following estimate also quantifies the cost of using a bounded number of layers.
Work in the finite signed model with exact matrix independence. Assume a common one-score law $\mu$, and let $\epsilon$ be its Kolmogorov distance from the standard normal law $\gamma$. Write $D$ for an upper bound on the squared distances of totals in the same polarity. Fix **any** binary line and let $E$ be the algebra preserving every cut of its three positive flags. Suppose
$$
0=B_0\subset B_1\subset\cdots\subset B_L=V
$$
is a filtration by $E$-stable subspaces with semisimple successive quotients. Then
$$
D^{1/4}+\epsilon\ \ge\ \frac{\exp(-L^2/\pi)}{16\pi L}.
$$
This gives a rate for the [qualitative layer obstruction](../four-directions/BOUNDARIES.md). It allows different tensor coordinates in each division. This layer estimate alone does not exclude unbounded depth.

## Flow through a layer

Choose two distinct outside points $j,k$ and set $p=j+k$ on the fixed line. Denote the corresponding positive scores by $Y,Z,X$, respectively. Write $H=Y+Z$, $H_j=X+Y$, $H_k=X+Z$. Their pairwise squared distances are at most $D$ by adding a common outside spectator for the plane spanned by $j,k$. Every one of $X,Y,Z$ has law $\mu$, and each pair splits independently.

Use $U(t)$ for a flag cut at score at least $t$. All dimensions are divided by $\dim V$. Let $\nu_i$ be the score measure of $X$ induced on $B_i/B_{i-1}$, of total mass the relative dimension of that layer. Thus $\sum_i\nu_i=\mu$. Bin projections for each outsider, taken with the negative flag of the fixed line, lie in $E$. Moreover every $E$-stable subspace has the full proportional mass in each outside bin. Indeed, in the [tensor factorization for that division](../four-directions/RESEARCH.md#1-a-separate-tensor-decomposition-for-each-division), $E$ contains the identity on the plane tensored with the full endomorphism algebra of the outside factor. Its invariant subspaces are products with the entire outside factor. This applies separately to each outsider, including on intersections with the $X$ cuts.

In each semisimple layer split the chain of induced $X$ cuts by simple summands. Each outside projection preserves each summand, and $X$ has a single score $x$ there. On that summand the induced $H_j,H_k$ are the two outside scores shifted by the same $x$. To see descent, write each sum cut as a direct sum over outside bins of the corresponding shifted $X$ cuts in those bins. The bin projections preserve every $X$ cut and every $B_i$, so the formula survives restriction and projection. The same reasoning applies with a further lower bound on the outside score. Passing to the associated graded cannot increase squared distance. Indeed, intersections of the induced cuts contain the associated graded of the original intersections, and the two marginal laws stay fixed. Expanding the product of the scores by their positive increments gives the claim. Consequently, after a simultaneous splitting of the two induced outside flags within each summand, the layer-weighted mean of $(y-z)^2$ is at most $D$.

Fix $d>0$ and vary $h$ over the real line. Take $s=(h+d)/2$. In a pair of independent samples $x,y$ define the events
$$
A_h=\{h\le x+y<h+d,\ y\ge s\},\qquad
C_h=\{h\le x+y<h+d,\ y<s\}.
$$
Write $F_i=\sum_{r\le i}\nu_r$. The key is the **one-layer shift**
$$
(F_i\otimes\mu)(A_h) \le (F_{i-1}\otimes\mu)(C_h)+ e_i(h),
\qquad e_i\ge0,\qquad \int_{\mathbb R}e_i(h)\,dh\le 10\sqrt D.
$$

Here are the dimensions proving this. Put $A=B_i\cap Y(s)$, $C=B_i\cap Z(s)$ and $B=B_{i-1}$. In the following paragraph write the plain flag letters $H,H_j,H_k$ for cuts at $h$ and $N,N_j,N_k$ for cuts of the same flags at $h+d$. Define $m(U,W)=\dim U-\dim(U\cap W)$. The images of $A,C$ modulo $N$ have zero intersection since both scores at least $s$ imply their sum at least $h+d$ in a common splitting.

Apply the subspace inequality [LayerFlow.window](lean/TetraStereo/Combinatorics/LayerFlow.lean). The left side $m(C\cap H_k,N_k)$ equals the mass of $A_h$ on steps through $i$ by proportionality in the outside bins. The first term on the right, $m(B\cap H_j, (B\cap A\cap H_j)+N_j)$, is the mass of $C_h$ on earlier steps. The next term
$$
m(C\cap H_k,(A\cap H_j)+B)
$$
is the missing rank after projection onto the current layer. On each simple summand it compares $z\ge s,\ x+z\ge h$ against $y\ge s,\ x+y\ge h$. For fixed $x,y,z$ its contribution integrated in $h$ is at most $2|y-z|+|y-z|$. Thus the integral is at most $3\sqrt D$. The seven remaining terms compare a cut of a pair total to another at the same threshold, either $h$ or $h+d$. Each integrates to at most $\sqrt D$ by a common splitting of those two totals and Cauchy–Schwarz. This proves the shift.

## Gaussian comparison

Let $T>0$, $M=e^{T^2}$, $K(h)=e^{h^2/4}\mathbf1_{|h|\le2T}$ and $Q(v)=d^{-1}\int_{v-d}^v K(h)\,dh$. Both kernels are bounded by $M$ and have total variation at most $4M$. Integrate the shift against $K(h)/d$. Within the sliding window the condition $y\ge s$ implies $y>x$, and agrees with it outside $|x-y|\le d$. The exceptional mass under $\mu\otimes\mu$ is at most $d+2\epsilon$ by the normal density bound. Thus each shift costs at most
$$
M(10\sqrt D/d+2d+4\epsilon)
$$
after replacing both events by $Q(x+y)$ times the strict comparisons $y>x$ and $x>y$, respectively.

Sum over all $i$ and exchange $x,y$ on the right. A point on layer $r$ is counted $L+1-r$ times on the left and $L-r$ times on the right. With
$$
b_\mu(Q)=\iint Q(x+y)\mathbf1_{y>x}\,d\mu(x)d\mu(y),\qquad
f_{\mu,Q}(x)=\int Q(x+y)\operatorname{sgn}(y-x)\,d\mu(y),
$$
this gives
$$
b_\mu(Q)\le (L-1)\int (f_{\mu,Q})_+\,d\mu+LM(10\sqrt D/d+2d+4\epsilon).
$$
Indeed the remaining signed term is $\sum_r(r-1)\int f_{\mu,Q}\,d\nu_r$.

Replacing $\mu$ by $\gamma$ costs at most $5M\epsilon$ for $b$ and $12M\epsilon$ for the positive-part integral. For the first, use symmetry to remove the diagonal, of mass at most $2\epsilon$, and compare the two factors one at a time using variation $4M$. For the second the integrand defining $f$ has variation at most $6M$ in either variable separately, and averaging and taking positive parts preserve that bound. These estimates use the one-variable inequality bounding expectation differences by total variation times Kolmogorov distance, valid also for point values at jumps by decomposing a function of bounded variation into two monotone functions. Under the Gaussian law replacing $Q$ by $K$ costs at most $Md$ in each quantity, since $\int|Q-K|\le 2Md$ by averaging translates and the density of the sum is at most $1/(2\sqrt\pi)$.

Finally, $x=t-u$, $y=t+u$ changes the Gaussian product multiplied by $K(x+y)$ to $\pi^{-1}e^{-u^2}\mathbf1_{|t|\le T}\,dt\,du$. Therefore $b_\gamma(K)=T/\sqrt\pi$ and
$$
\int (f_{\gamma,K})_+\,d\gamma\le\frac1\pi.
$$
For the latter take any measurable $0\le g\le1$ and integrate $g f_{\gamma,K}$. For fixed $u>0$ the integral of $g(t-u)-g(t+u)$ over $[-T,T]$ is at most $2u$ by cancellation of the overlapping intervals. Integrate against $e^{-u^2}/\pi$ and take $g=\mathbf1_{f_{\gamma,K}>0}$.

Combining the bounds gives
$$
T/\sqrt\pi\le (L-1)/\pi +LM(10\sqrt D/d+4d+16\epsilon).
$$
Set $d=D^{1/4}$ for $D>0$ and take $d\downarrow0$ otherwise. Then take $T=L/\sqrt\pi$ to obtain the claimed inequality.
