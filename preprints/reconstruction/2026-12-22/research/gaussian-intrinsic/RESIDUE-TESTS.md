# Two companion matrices determine every test of one arithmetic scalar

**Graviterra · Gaussian flags and quantitative reconstruction · Written proof**

Let $D$ be the completed old seven-reading diagram on a space $V$ of rank one. Let $B\subset\mathbb Q_2$ be its [old coefficient field](DEPTH.md), and take an arithmetic scalar $a$ in the [full center](ARITHMETIC.md) or anywhere in the [chain ring](CHAIN-LIFT.md) containing all the original shear variables. Write $r$ for subspace rank and $\ell$ for image rank. The residue of $a$ is $e$ in the coefficient field $E$ of that ring.

If $e$ is transcendental over $B$, each nonzero polynomial over $B$ in $a$ is a unit. All finite tests have [the generic rank](VARIABLE.md#3-the-single-operator-law). We give the other half of the classification, including arbitrary nilpotent errors.

Suppose $e$ has monic minimal polynomial $p\in B[t]$ of degree $d$. Put
$$
        \gamma=1-\ell(p(a))\in(0,1],\qquad
        q=\lfloor 1/\gamma\rfloor,\qquad
        \theta=(q+1)(1-q\gamma)\in[0,1).
$$
For a finite term $T$ using old labels and the graph of one named operator, let $r_j(T)$ be the following **old** rank test.

* Take $dj$ copies of each old predicate, so the unary carrier is $V^{dj}$.
* Substitute for the operator the matrix for multiplication by $t$ on $B[t]/(p^j)$. Its entries lie in $B$.
* Compute the rank of the resulting term, divided by $dj$.

**Theorem.** In every arity, for any finite term, including terms using arbitrary old completed parameters,
$$
        \boxed{r(T(a))=(1-\theta)r_q(T)+\theta r_{q+1}(T).}       \tag{1}
$$
Thus the complete ranked diagram generated over the old one by a single named graph is classified by either the generic case, or exactly $(p,\gamma)$. The best approximation by a total old map satisfies
$$
       \boxed{\min_{L\ \mathrm{old}}\ell(a-L)=1-\gamma/d.}      \tag{2}
$$
In the generic case this minimum is one. Formula (2) interpolates between the finite field degree bound when $p(a)=0$ and arbitrarily small agreement when $p(a)$ is a nonzero nilpotent of nearly full rank. For example $a=b+t_{1/2}$ with $b\in B$ has the two-copy test of a single length-two Jordan block at $b$. Its best old agreement has rank $1/2$.

## 1. Scaling on complemented labels

In the chain ring write $a=e+n$. Since $p'(e)\ne0$, the divided difference $p(a)/(a-e)$, interpreted polynomially, is a unit. Consequently $n$ is nilpotent of valuation $\gamma$. When $n\ne0$ it has the form $n=t_\gamma u$ with $u$ a unit preserving all old labels setwise and commuting with $E$.

For any arithmetic label $Y$ of finite arity and central $t_\alpha$,
$$
                     r(t_\alpha Y)\le (1-\alpha)r(Y).           \tag{3}
$$
Indeed the finite-stage cyclic summands of $Y$ have lengths $b\le N$. Their new lengths are $\max(0,b-\lfloor\alpha N\rfloor)\le (1-\lfloor\alpha N\rfloor/N)b$. Pass to normalized limits. If $Y$ has an arithmetic complement, equality holds by adding the corresponding bound on that complement, since the two images sum to the image of the whole space and that image has exactly the prescribed rank. In particular on any complemented arithmetic label $Y$ preserved setwise by $u$,
$$
                  r(n^iY)=\max(0,1-i\gamma)r(Y)                 \tag{4}
$$
for every $i\ge0$. This also holds for $n=0$ with $\gamma=1$.

## 2. Compressing old calculations at an algebraic root

On $d$ copies of each coordinate use the transpose $C$ of the matrix for multiplication by $t$ on $B[t]/(p)$ in the power basis. Then
$$
                H(v)=(v,ev,\ldots,e^{d-1}v),\qquad CH=He.
$$
The image of $H$ is the entire kernel of $C-eI$ by the shift rows of $C$. Every old predicate $Y$ on these copies stable under $C$ has a $C$-stable old complement. Indeed take any old projection $P$ onto $Y$ by [old complementability](COMPLEMENTS.md). In $B[x,y]/(p(x),p(y))$ use
$$
                \delta(x,y)=\frac{p(x)-p(y)}{x-y}\,p'(y)^{-1}.
$$
Here the quotient denotes a polynomial, and the derivative is invertible modulo $p$. Apply $\delta$ to the commuting operations of left and right multiplication by $C$ on $P$. The resulting map commutes with $C$ because $(x-y)\delta=0$. Its image lies in $Y$ and its restriction to $Y$ is the identity since $\delta(x,x)=1$ modulo $p$. Its kernel is the desired complement. The same argument gives relative complements inside a stable old label.

For such $Y$ put $Y_e=H^{-1}Y$. Then
$$
                             r(Y_e)=r(Y)/d.                      \tag{5}
$$
The [independent coefficient inequality](VARIABLE.md#1-independent-coefficient-lists) for $1,e,\ldots,e^{d-1}$ gives $d\,r(Y_e)\le r(Y)$. Apply it also to the stable complement. The corresponding two preimages sum directly to the whole space since the two old projections commute with $C$ and $e$, hence preserve $H(V^m)$ in arity $m$. Adding the two bounds proves equality.

Any old map between such labels intertwining $C$ restricts to their $e$ coordinates by $H$. These restrictions preserve compositions, direct sums and inverse isomorphisms. They commute with $n$ because the original maps are old and $n$ commutes with $e$. Every $Y_e$ has an arithmetic complement as above and is preserved setwise by the unit $u$ of Section 1 when needed. Thus (4) applies to all the compressed summands below.

## 3. Reduction of the pencil

It suffices to handle an old pencil $P_0+tP_1$ between old labels, with old maps $P_i$. Indeed the [projected-kernel description](SPECIALIZATION.md#3-every-finite-construction-reduces-to-two-pencils) writes each term rank as a difference of two such image ranks, and the same description works on every finite amplification.

Set $h=q+1$. Replace each old label and map by its $d$ copies and work in the formal variable $s$ modulo $s^h$. The pencil is now
$$
                     M(s)=P_0+(C+sI)P_1.
$$
All coefficient maps intertwine $C$. It admits invertible polynomial row and column changes modulo $s^h$ reducing it to a direct sum of zeros and blocks $s^i I$ on $C$-stable old summands $Y$, with $0\le i<h$.

Here are the details of this reduction. Split the kernel and image of $M(0)$ by the stable complements of Section 2. The block between the complementary domain and the image is an isomorphism at zero, so its polynomial lift is invertible by a finite geometric series modulo $s^h$. Normalize it to the identity and clear its row and column by triangular operations. The remaining block is divisible by $s$. Strip one formal $s$ and recurse modulo $s^{h-1}$. The changes at lower precision lift to invertible changes modulo $s^h$ because their constant terms are invertible. Errors of degree $h-1$ disappear on restoring the stripped $s$. This proves the assertion by induction, including rectangular domains.

After restricting to the $e$ coordinates, evaluate $s=n$, possible since $n^h=0$. This gives exactly the original pencil at $a$. By (4) and (5), a block $s^i I$ on $Y$ contributes
$$
                        \frac{r(Y)}d\max(0,1-i\gamma).
$$
Alternatively, before restricting to the $e$ coordinates, replace $s$ by a nilpotent Jordan block of length $j=q$ or $q+1$, repeating every old summand $j$ times. The normalized contribution becomes
$$
                        \frac{r(Y)}d\max(0,1-i/j).
$$
This calculates the companion test in the theorem. Indeed $C$ is similar over $B$ to multiplication by $e$ in $B(e)$, since its minimal polynomial has degree $d$. On $B(e)[s]/(s^j)$ multiplication by $e+s$ has minimal polynomial $p^j$, because $p(e+s)$ is $s$ times a unit. The image of $B[t]$ under $t\mapsto e+s$ therefore has dimension $dj$ and fills this algebra. The change of basis is over $B$ and preserves every repeated old label.

Finally $\gamma=(1-\theta)/q+\theta/(q+1)$. The functions $x\mapsto\max(0,1-ix)$ for nonnegative integral $i$ are affine on $[1/(q+1),1/q]$. Interpolating the displayed block contributions gives (1).

## 4. Classification and exact agreement

The nonzero polynomials $f\in B[t]$ for which $\ell(f(a))<1$ are exactly the nonzero multiples of $p$, and $1-\ell(p(a))$ recovers $\gamma$. In the generic case there are no such polynomials. All the tests are finite terms. Conversely (1) and the generic theorem determine ranks of all terms, including intersections. They therefore determine term distances, coincidences and the completed ranked diagram over $D$ with the added graph named.

For any old total operator $L$, the agreement rank is exactly
$$
 \boxed{r(\ker(a-L))=
     \frac{1-\theta}{dq}\,r(\ker p(L)^q)
   + \frac{\theta}{d(q+1)}\,r(\ker p(L)^{q+1}).}                 \tag{6}
$$
Indeed in the $j$th companion test take the transposed companion of $p^j$, which is similar to the companion over $B$. The shift rows force the input tuple in the kernel to be $v,Lv,\ldots,L^{dj-1}v$. The final row says precisely $p(L)^jv=0$. This gives (6) by (1).

Each kernel on the right has rank at most one. Both have rank one for a single old $L$ constructed by [dividing the old space](DIVISIBILITY.md) into $d$ isomorphic distinguished summands and applying the companion of $p$ in those coordinates. Hence the greatest agreement is $\gamma/d$, proving (2). For transcendental residue, apply the independent coefficient inequality to the list $1,a,\ldots,a^{s-1}$ and the old graph of the list $1,L,\ldots,L^{s-1}$. Agreement lies in its preimage since $a$ commutes with $L$, so agreement rank is at most $1/s$ for all $s$.
