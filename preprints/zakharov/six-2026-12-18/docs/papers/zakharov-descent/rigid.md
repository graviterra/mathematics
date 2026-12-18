# Twelve labels force a square root of −3

[Descent problem](README.md) · [Four subspaces](four.md) · [The quadratic obstruction](pencil.md)

There is an admissible array of twelve labels in dimension five whose four maximal active supports each have deficiency one. Every split into two pairs shares **exactly four independent affine relations**. The prescribed rows have no simultaneous realization even over the reals in dimension five. Over a prime field of characteristic $p>3$ they have a realization precisely when $p\equiv1\pmod3$, and in that case the array can be chosen to have no mixed zero sum of length $p$.

This proves sharpness of the three-relation threshold for preserving local rows. The obstruction concerns those rows. The size twelve itself is attainable over the rationals, for example by selecting twelve vertices of the binary five-cube.

## Which data are fixed

Use four barycentric coordinates $b=(b_1,b_2,b_3,b_4)$ with $\sum_j b_j=3$, and two free coordinates. One can drop $b_4$. Write

$$
p_j=3e_j,\qquad c_i=\mathbf 1-e_i,\qquad 1\le i,j\le4.
$$

There are two labels $P_j^0,P_j^1$ over $p_j$ and one label $C_i$ over $c_i$. Require the four $b$-rows globally. On the facet $b_i=0$ let $J_i$ denote its seven labels. Require one additional affine reading $r_i$ on $J_i$ as follows.

| Reading | Pair 1 | Pair 2 | Pair 3 | Pair 4 | $C_i$ |
|---|---|---|---|---|---|
| $r_1$ | — | 0, 1 | 0, 1 | 0, 1 | 0 |
| $r_2$ | 1, 0 | — | 1, 0 | 0, 1 | 0 |
| $r_3$ | 0, 1 | 1, 0 | — | 0, 1 | 0 |
| $r_4$ | 1, 0 | 1, 0 | 0, 1 | — | 0 |

Entries in a pair are ordered by the superscript $0,1$. Dashes impose no condition. Each reading may have its own coefficients, and all twelve points may move. Only the dimension bound and indicated values are prescribed.

## Necessity from the eight corner labels

Work over a field of characteristic different from two and three. The first three base readings have independent linear parts, since their values at the corners affinely span three-space. The four pair differences $w_j=P_j^1-P_j^0$ therefore lie in a common vector space of dimension at most two.

Write $L_i$ for the linear part of $r_i$ on this space. The matrix of $L_1,L_2$ on $w_3,w_4$ has rows $(1,1),(-1,1)$, with determinant two. Thus we may use $L_1,L_2$ as coordinates. In these coordinates the table forces

$$
w_1=(a,-1),\qquad w_2=(1,b),\qquad w_3=(1,-1),\qquad w_4=(1,1).
$$

Since $L_3(w_4)=1$ and $L_4(w_3)=1$ we have $L_3=(c,1-c)$ and $L_4=(d,d-1)$. Evaluating on $w_1,w_2$ gives

$$
c(a+1)=2,\qquad c+(1-c)b=-1,\qquad
d(a-1)=-2,\qquad d+(d-1)b=-1.
$$

Eliminate $c,d$ by multiplying the second equation by $a+1$ and the fourth by $a-1$. The results are

$$
(a-1)b=-a-3,\qquad (a+1)b=a-3.
$$

Subtracting gives $b=a$ and substitution gives **$a^2=-3$**. This already rules out a real realization. The argument used just the base readings on the corner labels and the twelve signed differences of the local readings.

## Construction

Let $s^2=-3$ and put $t=(1-s)/2$. Thus $t^2-t+1=0$. Take the pair vectors above with $a=b=s$, and use

$$
L_1=(1,0),\quad L_2=(0,1),\quad L_3=(t,1-t),\quad L_4=(1-t,-t).
$$

The matrix of $L_i(w_j)$ is

$$
\begin{pmatrix}
s&1&1&1\\
-1&s&-1&1\\
1&-1&-s&1\\
-1&-1&1&s
\end{pmatrix}.
$$

Take $P_j^0=(p_j,0)$ and $P_j^1=(p_j,w_j)$. For each $i$ let $M_i$ be the set of indices $j\ne i$ with $L_i(w_j)=-1$. If $L_i=(u_i,v_i)$, put

$$
C_i=\left(c_i,\ \frac13\sum_{j\in M_i}w_j+(-v_i,u_i)\right),\qquad
r_i(b,y)=L_i(y)+\frac13\sum_{j\in M_i} b_j.
$$

This realizes the table. In each $J_i$ the three labels with reading one project to the three different corners, so they are affinely independent. The four labels with reading zero consist of one per corner and $C_i$. The only affine combination of the three corner projections giving $c_i$ uses weights $1/3,1/3,1/3$. The lift of $C_i$ differs from that combination by the nonzero vector $(-v_i,u_i)$. Thus each level is affinely independent.

## Admissibility and finite fields

In characteristic zero use $K=\mathbb Q(s)$ and extend the row space to $\overline{\mathbb Q}$. Suppose strictly positive weights on a support agree with a signed integral affine combination there on every rational-valued affine row. Their base average is a nonnegative integral vector of sum three. Some coordinate vanishes, so the support lies in $J_i$ for some $i$. The average of $r_i$ is integral and lies in $[0,1]$, forcing one level. That level is affinely independent, so every label indicator on the support is the restriction of an affine reading and has rational values there. All weights are integers, impossible on a mixed support.

For $p>3$ a root $s$ in $\mathbb F_p$ exists precisely when $p\equiv1\pmod3$, because $(-1+s)/2$ is then a nontrivial cube root of unity and the construction is reversible. The multiplicative group of a prime field is cyclic. If a list of length $p$ sums to zero in the five coordinates, the same holds for all four base readings. Use their ordinary integer representatives $0,1,3$. Their four sums are nonnegative multiples of $p$ adding to $3p$, so one vanishes. Now the list lies in a single $J_i$. Its binary reading sums to zero modulo $p$, forcing one level. Affine independence forces every multiplicity to be zero modulo $p$, hence the list is constant.

As a finite check, exact enumeration at $(p,s)=(7,2),(13,6)$ found just the twelve constant zero sums among 31,824 and 2,496,144 multisets respectively. To reproduce this check, take $b_1,b_2,b_3$ and the two free entries of each point modulo $p$. Enumerate nondecreasing index lists of length $p$ on the twelve labels and count those with all five sums divisible by $p$.

## The four subspaces and the shared relations

Use the [notation of the descent argument](README.md), with $P$ the base rows including the constant and $Y$ the two free rows. In characteristic zero the $w_j$ form a rational basis of $K^2$. Indeed $w_3,w_4$ span the rational coordinate plane, and $w_1,w_2$ add $s$ in its two independent directions. A global rational-valued affine reading must have zero free part, since otherwise its values on the differences would force a nonzero $K$-linear functional to send $K^2$ into $\mathbb Q$. Thus the global rational projection has dimension three.

Every active support lies in some $J_i$ by the base argument. Each $J_i$ is itself active, since the uniform mean of its seven base columns equals the column at $C_i$. Hence these are exactly the four maximal active supports.

The rational rows on $J_i$ are generated by the base rows there and $r_i$. Indeed any free part independent of $L_i$ would combine with $L_i$ to map the three rationally independent $w_j$ for $j\ne i$ injectively into $\mathbb Q^2$ on their rational span. A proportional free part has rational multiplier by the signed differences. Subtracting that multiple of $r_i$ leaves a rational-valued row on the base, whose rational coordinates are recovered from the three corners. The base rank on $J_i$ is three and the full rank is five, since any two of its three pair vectors are independent over $K$ by the displayed formulas. Thus $g_{J_i}=e_{J_i}=1$.

The space $D_{J_i}$ has dimension four. The images under $Y$ of its three pair differences span a three-dimensional rational space. Within that span the kernel of $L_i$ has rational dimension two, so it is the entire $K$-line $\ker L_i$. The remaining base relation, subtracting the three zero-level corners' mean from $C_i$, maps to $(-v_i,u_i)$ on this same line. Consequently $Y(E_{J_i})=\ker L_i$ and $Z_{J_i}$ has dimension one. Its generator has nonzero coefficient at $C_i$, since the three pair differences have independent images over $\mathbb Q$. These four local kernels therefore sum directly. They exhaust the global kernel on $D$, which has dimension $8-4=4$. The quotient $T$ identifies with $K^2$ over $\mathbb Q$.

In the new coordinates $(x,y)\mapsto ((1-t)y,-tx)$ the four kernel lines have slopes $0,\infty,1,t$ respectively, using $t^2-t+1=0$. All four are whole $K$-lines, so they realize the obstruction in [the four-direction calculation](pencil.md#four-directions-with-complete-freedom-to-move-the-lines). For every two-against-two split the shared labels are precisely the eight corner labels. Their base rank is four, and their four independent pair relations map to the basis $(w_j)$ of $T$. Thus every cut attains dimension four. The fixed local data fail exactly at the first possible cut size.

## The same obstruction in every dimension from five onward

Let $d=k+2$ with $k\ge3$. Use $k+1$ base coordinates of sum $k$, with corners $p_j=k e_j$. Keep the four pairs over the first four corners and use a single label with free coordinates $(0,0)$ at every remaining corner. Keep precisely the four centers $c_i=\mathbf 1-e_i$ for $1\le i\le4$. In the formulas for $C_i$ and $r_i$ replace each factor $1/3$ by $1/k$. The new singletons all read zero. This gives $k+9=d+7$ labels.

The base has affine dimension $k$, so preserving these global readings still leaves at most two free dimensions. The pair calculation is unchanged. There is no real realization preserving the table. Over prime fields with $p>k$, the same criterion $p\equiv1\pmod3$ holds.

Indeed a comparison in characteristic zero, or the integer representative sums of a mixed zero sum in characteristic $p>k$, forces at least one base coordinate to vanish throughout its support. For a vanishing coordinate $i\le4$ the two levels on $J_i$ are affinely independent by the same proof, using the $k$ zero-level corner projections and the shifted center. For a vanishing coordinate $i>4$ there are no centers on that facet. A signed integral combination of corners has every coordinate divisible by $k$, so a matching average lies at just one corner. In characteristic $p>k$ the multiplicity at each corner must be divisible by $p$ because $k$ is invertible. Again there is only one corner. Any mixed support there is a pair distinguished by one of the first four readings.

Each $J_i$ for $1\le i\le4$ is still active. Give total weight $1/k$ to each of its corner sites, divided equally over its labels, then mix this mean with $C_i$. All other active supports are contained in these four by the preceding argument. The extra singleton corners add independent base columns, so the base relation spaces retain their dimensions. More explicitly, the four pair differences and the four relations expressing each projected center as the mean of the projected zero-level corner labels on its facet form a basis of $D$. Each $D_{J_i}$ uses three of these pair differences and its own center relation. Their images under $Y$ are unchanged. In every split the shared labels are all the corner labels, of count $k+5$ and base rank $k+1$. Thus every cut still has dimension four.

The full rational projection has affine dimension $k$ by the same rational basis of pair differences. It admits no nonconstant two-valued affine reading. Such a reading could be normalized to take the values zero and one. The value on each $c_i$ is the mean of the values at all corners except $p_i$, so each such set of corners must be constant. The four sets overlap and cover every corner, forcing global constancy.

## A rational replacement keeping the entire base

In every one of these dimensions, drop just the four prescribed local readings. Assign heights $(0,0),(1,0)$ to each ordered pair, $(0,0)$ to the singletons and $(0,1)$ to the centers. Both height coordinates are binary. Any forbidden comparison must stay at a single height, since each positive average of a binary coordinate matching an integer forces that coordinate to be constant on the support. At each of the two corner heights the projections form a subset of simplex vertices with no repetition. At the center height the projections $\mathbf 1-e_i$ are affinely independent as well. This gives a rational hollow lift of exactly the same projected labels. It also works modulo every prime greater than $k$, by the binary sum test and affine independence of each level.
