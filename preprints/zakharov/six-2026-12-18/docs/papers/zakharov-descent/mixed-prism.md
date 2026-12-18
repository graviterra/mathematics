# Sums of nine-point prisms with independently varying heights

[Dimension-six descent](README.md) · [Fixed prism](https://github.com/graviterra/mathematics/blob/ced680f915d7ecca56cad20c0e8e52c4fd786757/preprints/zakharov/reflections-2026-12-16/plane/PRISM.md) · [Reverse transfer](../../../TetraStereo/Combinatorics/ZakharovSixReverse.lean)

**Written proof.** The fixed-prism argument supplies the slice encodings and the final determinant below. The new step is to vary the choice of slots in each slice. An elementary symmetric function then detects whether the gaps can vary in a putative counterexample. This proves a mixed covering theorem for a common frame. The theorem and its applications here have not been verified in Lean.

## The covering theorem

Let $p$ be any odd prime. In the affine three-space $x+y+z=2$ over $\mathbb F_p$ take $p-1$ sets $A_i$ of the following form.

| Position $(x,y,z)$ | Height $w$ |
|---|---|
| $(2,0,0),(0,2,0),(0,0,2)$ | $0$ |
| $(0,1,1)$ | $\pm h_{i,x}$ |
| $(1,0,1)$ | $\pm h_{i,y}$ |
| $(1,1,0)$ | $\pm h_{i,z}$ |

All $3(p-1)$ heights $h_{i,u}$ may be chosen independently in $\mathbb F_p^\times$. Then
$$
A_1+\cdots+A_{p-1}
=\{(x,y,z,w)\in\mathbb F_p^4\mid x+y+z=-2\}.
$$
Equivalently, in the independent coordinates $(x,y,w)$ one choice per set fills $\mathbb F_p^3$. Independent translations of the sets and a common invertible linear change of the three coordinates preserve this conclusion. The number of slots is sharp. With $m<p-1$ slots, obtaining both $x=y=-1$ would require nonnegative integer totals adding to at least $2p-2>2m$.

## Independent finite check

Run `python3 -B validation/check_zakharov_mixed_prism.py` from the project root. The [checker](../../../validation/check_zakharov_mixed_prism.py) computes modular sums in three coordinates. It identifies gap signs and ignores the order of the slots, since neither affects the sumset. For a prefix sumset $U$ with $|U|+9>p^3$, every translate of the negative of the next prism meets $U$. All continuations therefore cover the whole space and can be counted at once.

| Prime | Unordered lists of $p-1$ prisms | Targets covered by each |
|---|---:|---:|
| 3 | 1 | 27 of 27 |
| 5 | 330 | 125 of 125 |
| 7 | 906,192 | 343 of 343 |

The enumeration checks those three primes. The argument below handles arbitrary odd primes.

## A deletion lemma

For an indexed family of field elements write $e_j(R)$ for the elementary symmetric function of degree $j$ on the slots in $R$, with $e_0=1$. If a pool of nonzero elements has at least $r+1$ slots and $r+1<p$, then for each $0\le j\le r$ some $r$-subset $R$ has $e_j(R)\ne0$. Repeated values are allowed.

Indeed, restrict to any $r+1$ slots $U$. If all deletions give zero, summing them gives $(r+1-j)e_j(U)=0$. For $j>0$ the identity
$$
e_j(U)=e_j(U\setminus\{i\})+a_i e_{j-1}(U\setminus\{i\})
$$
for the nonzero entries $a_i$ then gives zero at degree $j-1$ on every deletion. Iteration contradicts $e_0=1$.

## Coefficients forced by a missing sum

Suppose $(x,y,z,\omega)$ with $x+y+z=-2$ is missing. Put
$$
a_i=h_{i,x}^2,\quad b_i=h_{i,y}^2,\quad c_i=h_{i,z}^2,\quad d_i=c_i-b_i .
$$
Let $t$ be the representative of $x$ in $[0,p-1]$ and put $r=p-1-t$. For **every** partition into $r$ slots $R$ and $t$ slots $T$, restrict the first coordinate to zero on $R$ and one on $T$. This gives the prescribed $x$, so it suffices to hit $(y,\omega)$. Subtract $1$ from the second coordinate on $R$ and $1/2$ on $T$.

Use $\mathbb F_p[Y,W]/(Y^p,W^p)$ and $\exp(V)=\sum_{j=0}^{p-1}V^j/j!$. A point $(u,v)$ with signed weight $s$ contributes $s\exp(uY)\exp(vW)$. Add within each slot and multiply across slots. The binomial formula in each variable shows that this encodes sums with the products of the weights. Multiply by
$$
H=\exp((r+t/2-y)Y)\exp(-\omega W)
$$
to move the desired sum to zero. If the product has no terms below total degree $2p-3$, the coefficient of $Y^{p-1}W^{p-1}$ must vanish. Indeed the weighted count at zero is obtained by summing $(1-u^{p-1})(1-v^{p-1})$ with the shifted weights. The constant and the two pure moments vanish by the degree bound. The last moment is $((p-1)!)^2$ times that coefficient, and absence forces the count to be zero.

For $h\ne0$ put
$$
C_h=\tfrac12(\exp(hW)+\exp(-hW)),\qquad
S_h=\tfrac1{2h}(\exp(hW)-\exp(-hW)).
$$
The following signed choices are supported on the centered slices. Use $D_i$ on $R$, and any of $E_i,L_i,N_i$ on $T$.
$$
\begin{aligned}
D_i&=\exp(Y)+\exp(-Y)-2C_{h_{i,x}},\\
E_i&=\exp(Y/2)S_{h_{i,z}}-\exp(-Y/2)S_{h_{i,y}},\\
L_i&=\exp(Y/2)C_{h_{i,z}}-\exp(-Y/2)C_{h_{i,y}},\\
N_i&=\exp(Y/2)S_{h_{i,z}} .
\end{aligned}
$$
The leading terms of $D_i,E_i,L_i,N_i$ are $Y^2-a_iW^2,YW,Y,W$, respectively. Write $e_j(R)$ for the functions of the $a_i$. The product of the leading terms on $R$ is
$$
\prod_{i\in R}(Y^2-a_iW^2)=\sum_{j=0}^r(-1)^j e_j(R)Y^{2r-2j}W^{2j}.
$$

If $t>0$ is even, take $E_i$ throughout $T$. Every term has total degree at least $2p-2$, so the top coefficient is $(-1)^{r/2}e_{r/2}(R)$. It cannot vanish for all $R$ by the deletion lemma. This includes $r=0$.

If $t$ is odd, write $r=2k+1$. Choose $j\in T$, use $N_j$ there and $E_i$ elsewhere on $T$. The unshifted product has no terms below degree $2p-3$ and is odd in $W$. Only $-\omega W$ from $H$ can contribute to the top coefficient. Thus
$$
-\omega(-1)^k e_k(R)=0
$$
for every $R$, so $\omega=0$ by the deletion lemma.

Apply these tests cyclically. Every coordinate representative is zero or odd. At least one is odd since $x+y+z=-2\ne0$, so the height is zero. If two representatives vanish, repeating the remaining corner gives the target. If just one vanishes, the two odd representatives must sum to $2p-2$, impossible since each is at most $p-2$. Consequently the three representatives $X,Y_0,Z_0$ are positive odd integers with
$$
X+Y_0+Z_0=p-2.
$$
Indeed the sum is odd and at most $3p-6$. This already excludes $p=3$.

We will repeatedly use the following completion. If a slot can supply the $y$-midpoint $(1,0,1)$ and a **different** slot can supply the $z$-midpoint $(1,1,0)$ with opposite heights, use them and fill the remaining slots with the three corners in counts
$$
(X+p-2)/2,\quad (Y_0-1)/2,\quad (Z_0-1)/2.
$$
These are nonnegative integers of sum $p-3$, giving totals $(X+p,Y_0,Z_0,0)$. The same holds after permuting axes. For $p=5$, assign the three midpoint types to three distinct slots. Two of their squared heights coincide because there are only two nonzero squares. Choose opposite signs and use the completion.

## Varying the distinguished slot

Assume now $p\ge7$. Take $L_j$ in a distinguished slot $j\in T$ and $E_i$ elsewhere on $T$. With $O(q)$ denoting terms of total degree at least $q$, expansion gives
$$
D_i=Y^2-a_iW^2+O(4),\qquad
E_i=YW+d_iW^3/6+O(4),\qquad
L_j=Y+d_jW^2/2+O(3).
$$
The minimum degrees of the factors sum to $2p-3$. The linear shift in $Y$ contributes $(r+t/2-y)(-1)^{k+1}e_{k+1}(R)$ at the top. Replacing one $E_i$ by its cubic term contributes $d_i(-1)^ke_k(R)/6$. Replacing $L_j$ by its quadratic term contributes $d_j(-1)^ke_k(R)/2$. These exhaust the ways to gain one degree, since $\omega=0$. Using $r+t/2-y=(z-y)/2$ in the field yields
$$
-3(z-y)e_{k+1}(R)+
\left(\sum_{i\in T}d_i+2d_j\right)e_k(R)=0. \tag{1}
$$

Whenever $t\ge3$, the differences $d_i$ are constant across all slots. Indeed, prescribe any two slots of $T$. The remaining pool has $r+t-2\ge r+1$ slots. By the deletion lemma choose $R$ there with $e_k(R)\ne0$. Subtract (1) for the two choices of distinguished slot.

Permute axes so $t=X$ is largest. Then $t\ge3$. If $y=z$, equation (1) gives $(t+2)d_i=0$ for the common difference, and $t\le p-4$. Thus $b_i=c_i$ for every $i$. Among $p-1$ slots two have equal $b_i$ because there are only $(p-1)/2$ nonzero squares. The two different midpoint types in those slots admit opposite heights, giving the completion. This handles all of $p=7$, whose only ordered profile up to permutation is $(3,1,1)$.

## Exchanging unequal entries

Suppose $y\ne z$. Then $3t\ge p$ because $Y_0,Z_0$ are odd, at most $t$, and one is at most $t-2$. Hence $t\ge k+1$ since $2k=p-2-t$. By (1) there is a fixed $\lambda$ with
$$
e_{k+1}(R)=\lambda e_k(R)\qquad (|R|=2k+1). \tag{2}
$$

We show all $a_i$ coincide. For a pair of unequal entries, compare subsets formed by adjoining either one to the same $2k$ other slots. Subtract (2) and cancel their difference. On the pool with the pair removed we now have $e_k=\lambda e_{k-1}$ on every $2k$-subset. Each disjoint unequal pair reduces the subset size and both indices by one. There is room for up to $k+1$ such exchanges since the original pool has $r+t$ slots and $t\ge k+1$. With $k+1$ pairs the result would be $e_0=\lambda e_{-1}$, impossible with $e_{-1}=0$.

Choose a largest matching of unequal pairs, of size $m\le k$. At least $t+1$ slots remain unmatched, and all have one value $a$ by maximality. Every matched pair contains $a$, since otherwise two unmatched slots could be paired separately with its two entries. Thus there are $r+t-m\ge r$ copies of $a$. Evaluating (2) on an all-$a$ subset gives $\lambda=a$ by the equality of the two central binomial coefficients for $2k+1$. After exchanging all $m$ pairs, the remaining pool is entirely $a$, so
$$
\lambda
=a\frac{\binom{2k+1-m}{k+1-m}}{\binom{2k+1-m}{k-m}}
=a\frac{k+1}{k+1-m}.
$$
All indices are below $p$ and $a\ne0$. Therefore $m=0$.

At least one of $Y_0,Z_0$ is at least three because they differ. Its distinguished-slot test shows that another of the three cyclic differences is constant. Together with constant $a_i$ and constant $c_i-b_i$ this gives fixed values $a,b,c$ for all three squared heights.

For completeness, (1) and its cyclic versions now give
$$
\begin{pmatrix}
c-b & 3a & -3a\\
-3b & a-c & 3b\\
3c & -3c & b-a
\end{pmatrix}
\begin{pmatrix}x+2\\y+2\\z+2\end{pmatrix}=0.
$$
Here $e_{k+1}(R)/e_k(R)=a$ in the first equation, with the analogous ratios in the others. The entries of the column sum to $4$. The determinant is $-8(a-b)(a-c)(b-c)$, so two squared heights coincide. The midpoint completion in two different slots again contradicts absence. This proves the covering theorem. $\square$

## Consequences in dimension six

Call a finite labelled array over $\mathbb F_p$ hollow if every zero sum of length $p$ with repetition uses only one label. Project a hollow array in dimension six onto three coordinates. Choose one common coordinate frame in the three-dimensional kernel. Let $B$ consist of projected sites whose fibers contain a translate of the displayed prism in this frame, with gaps allowed to depend on the site. The following conclusions require no hypothesis on the remaining fibers.

1. A fiber over $B$ contains exactly those nine labels. A further label can be offset with $p-1$ choices of the prism in the same fiber, violating hollowness.
2. A projected zero sum of length $p$ with at least $p-1$ occurrences from $B$ lifts to an actual zero sum. Fix one label in the remaining occurrence, choosing any occurrence to fix if all are from $B$. After a linear splitting of the projection, the covering theorem offsets its kernel coordinate using the other slots. Thus the projected list must be constant. In particular $B$ itself is hollow.
3. For any subset $C\subseteq B$, every occupied site $q$ with $-q\in(p-1)C$ belongs to $C$. Here $(p-1)C$ denotes sums allowing repetitions. Use the preceding lift with one occurrence of $q$.

Consequently two sites of $B$ exclude every further occupied site on their line. The $p$ possible counts from zero to $p-1$ of the second site fill the required affine line of sums. Four coplanar sites of $B$ exclude every further occupied site in that plane, by the [equal-summand planar theorem](https://github.com/graviterra/mathematics/blob/ced680f915d7ecca56cad20c0e8e52c4fd786757/preprints/zakharov/reflections-2026-12-16/plane/README.md#why-equal-summands-cover-every-point). Its no-three-collinear hypothesis follows from the line conclusion. If $B$ contains the eight vertices of an affine three-dimensional cube, its $p-1$ sums fill the projection space by choosing each bit independently in each slot. The entire array then has exactly $72$ labels. A projected prism in $B$ likewise exhausts the array at $81$ labels by the covering theorem itself.

For an admissible array over a [prime limit field](../../../TetraStereo/Combinatorics/ZakharovSixReverse.lean#L16), these geometric exclusions follow by [reverse transfer](../../../TetraStereo/Combinatorics/ZakharovSixReverse.lean#L81). Lift coordinates and the finitely many parameters witnessing the stated frames and incidences to representative sequences. Every required equality holds on a set in the presenting ultrafilter, as does each nonvanishing condition by the kernel criterion and the ultrafilter property. Intersect these sets with the set where the representative array is hollow. A violation of a geometric exclusion would therefore give a finite-field violation. The numerical conclusions $72$ and $81$ both fall below the [minimum size 97 of a counterexample](../../../TetraStereo/Combinatorics/ZakharovSixLower.lean#L164).

There is also a direct replacement when the three projected coordinates are rational and **every** occupied site belongs to $B$. The rational sites form a unit configuration. Indeed, otherwise some mixed support has positive rational weights $u_i$ and signed integer weights $v_i$, each family summing to one, giving the same projected mean. For a common denominator $m$ of the $u_i$, write $p=lm+s$ with $0\le s<m$. The counts $lm u_i+s v_i$ are positive integers for all sufficiently large primes and sum to $p$. Their projected sum is $p$ times the signed mean, hence zero after reduction away from denominators. This contradicts the hollowness of the projected sites just proved on the ultrafilter.

Now put a single fixed rational prism with all heights one above each rational site. Any failed unit test would project to a failed test unless confined to one fiber, by adding the weights separately at each site. In a single prism the signed projected mean is an integral point in the nonnegative triangle $x+y+z=2$, hence a corner or a midpoint. A corner allows only one label by positivity. At a midpoint, only the two incident corners and the midpoint pair can occur. The signed total on the pair is odd by either odd projected coordinate, so the signed height is odd. A mixed positive average there has height strictly between $-1$ and $1$. This proves the unit condition and gives the rational replacement with all labels retained.

The common frame is essential to the argument. In particular the proof does not treat independently sheared corner triangles or changing directions of the three pairs. The lifting argument permits one arbitrary final occurrence. It gives no general replacement for an array with several unaligned or smaller fibers.
