# Six signed comparisons force a variance bound

## Six comparisons

Let $V$ be an $N$-dimensional rational vector space, $N>0$. A reading is a decreasing family of subspaces, called a flag. A basis reads a flag when its cut at every real threshold is the span of basis positions with scores at least that threshold. Probabilities are dimensions divided by $N$. A common basis for two flags gives their joint score law, determined by the dimensions of their intersecting cuts. A basis for a whole frame is an additional hypothesis.

Write $p,q,r$ for a basis over the **binary field** and use primes for its dual basis. Put $d=p+q$, $e=p+r$, $f=q+r$, $g=p+q+r$ and use the same naming convention on the dual. Addition of labels here is binary. Addition of scores is real. A positive frame and its dual admit a common reading basis with scores $a,b,c$ and $-a,-b,-c$ on corresponding entries. The signed model requires this for every binary basis, allowing a different splitting for each basis. For two frames compare the totals of the three positive entries, or the totals of the three negative entries, with the same sign on both sides.

These are the six pairs needed. The first two columns give ordered frames. In each row we compare totals on their **opposite** side. The last column records the opposite reading paired with the third entry.

| First frame | Second frame | Sign of totals | Third entry's opposite |
|---|---|---|---|
| $p,f,q$ | $d,f,q$ | negative | $f'\to g'$ |
| $r',d',q'$ | $f',d',q'$ | positive | $d\to g$ |
| $p,f,q$ | $e,f,q$ | negative | $f'\to g'$ |
| $r',d',q'$ | $e',d',q'$ | positive | $d\to g$ |
| $p,q,r$ | $e,q,r$ | negative | $r'\to e'$ |
| $r',q',p'$ | $e',q',p'$ | positive | $p\to e$ |

Use a common basis for each pair of totals. Within each side permute the frame basis positions so its total scores match those in this common basis, including multiplicities. Then every upper set of the total score spans the same subspace in the two bases. The individual readings need only be resolved in the frame basis. This is the [Side and Match input](lean/TetraStereo/Combinatorics/FlagCost.lean#L1936). For a row whose first two entries are $F,Y$ and whose last opposite is $A$, the opposite total has score $A-F-Y$.

Let $D$ bound all six **mean** squared errors. The [Lean input Board](lean/TetraStereo/Combinatorics/FlagCost.lean#L2057) uses $ND$ as its bound on each **sum** of squares. It lists the required simultaneous splittings. The lower cuts $H,I$ for $p,r'$ come from their opposites $p',r$ respectively, using strict complements of upper score sets. For example $p'$ pairs with each of $p,d,e$ and vanishes on $q,r,f$. Thus $p$ or $d$ or $e$ splits with $H$ and the fixed $q,f$ separately. The corresponding dual statement uses $r$. For $p$ and $d$ with $r'$ use frames $p,q,r$ and $d,q,r$. For $r'$ and $f'$ with $p$ use the dual versions. The common lower cuts use frames containing $r$ on the positive side or $p'$ on the dual side. This incidence table and the passage from full signed frames to the listed data are written arguments. The Lean proof begins with the data and derives the comparison bound.

## Why an integer step costs rank

First translate scores of each polarity by a common constant so all singleton indices are nonnegative integers. Opposite indices in a frame add to a common constant $L$. If $R$ is the opposite total, $R+F+Y=2L+A$ in that frame. For a flag $U$ write $U_k$ for its upper cut and define directed loss by

$$
\ell(C,E)=\dim C-\dim(C\cap E),\qquad
c_n(U,W)=\sum_{k=0}^{n-1}\ell(U_k,W_k).
$$

A paired basis position of scores $a,b$ contributes at most $(a-b)^2$ to this cost, because each crossed integer threshold costs one. The same bound holds in the other direction. Adding the same flag to both arguments [contracts this cost](lean/TetraStereo/Combinatorics/FlagCost.lean#L1085) by a recursion on upper cuts. This step does not require three flags to split together.

Construct $X,Z$ taking $p$ to $d,e$ respectively, with the same lower flag $H$. Construct $Y,T$ taking $r'$ to $f',e'$ with lower flag $I$. Each [canonical map](lean/TetraStereo/Combinatorics/FlagCost.lean#L835) identifies two splittings by the identity on each successive lower quotient. It preserves every subspace adapted to both splittings. Its difference from the identity strictly lowers the grade. Passing to the lower quotients cannot increase directed loss. Thus [decoding the opposite entry](lean/TetraStereo/Combinatorics/FlagCost.lean#L1401) after a move costs at most the squared error of that row in either direction.

Put $A=YX$, $B=XY$, with the rightmost map acting first. Write $d_0$ for the maximum unnormalized squared error in index units. The [two orders of movement](lean/TetraStereo/Combinatorics/FlagCost.lean#L1487) bound three discrepancies.

| Map | Flag tested | Directed cost bound |
|---|---|---|
| $P=A^{-1}TB$ | $p$ | $2d_0$ |
| $R=B^{-1}ZA$ | $r'$ | $2d_0$ |
| $J=T^{-1}Z$ | sum of $p,r'$ | $2d_0$ |

Here $J$ is unitriangular for the summed lower grading. Its rank distance from the identity is bounded by the indicated cost. In $P$ replace $T$ by $Z$, and in $R$ replace $Z$ by $T$. Each replacement costs at most $\operatorname{rank}(J-1)$ and gives a unitriangular comparison on the respective grading. For a lower-preserving map compared to a unitriangular map the diagonal errors cost at most the rank of their difference. The off-diagonal loss is charged to the upper cuts. [The rank proof](lean/TetraStereo/Combinatorics/FlagCost.lean#L427) uses these estimates and the word identities to give

$$
\operatorname{rank}(Z-1)\le 2d_0+2d_0+3(2d_0)=10d_0.
$$

The characteristic-zero step is that $Z$ is unipotent, so $Z+1$ is invertible and $Z^2$ fixes exactly the vectors fixed by $Z$. As $Z$ sends $p$ to $e$, [every cut](lean/TetraStereo/Combinatorics/FlagCost.lean#L1778) loses at most $10d_0$ dimensions. Zero cost forces the two flags to coincide without an independence assumption. At an independent half cut the loss is $N/4$. For grid spacing $h$, $d_0\le ND/h^2$, giving $D\ge h^2/40$.

## Arbitrary real levels

Take a common alphabet of $K\ge 1$ signed score levels $x_i$. Allow zero mass and repeated labels. Take any $x_i<x_j$ and put $a=x_j-x_i$. Partition the unit cube into $12^K$ boxes. Two of the first $12^K+1$ multiples of the list $x/a$, reduced modulo one, land in the same box. Their difference and an integer translation give [indices](lean/TetraStereo/Combinatorics/FlagCost.lean#L94) $0\le z_k\le 2L$ with

$$
1\le t\le 12^K,\qquad |(t/a)x_k+L-z_k|<1/12.
$$

The integer reading is monotone and separates $i,j$. For the signed triple $s=A-F-Y$ put $b=4L+z_A-z_F-z_Y$. Its [error](lean/TetraStereo/Combinatorics/FlagCost.lean#L1859) relative to $(t/a)s+3L$ is less than $1/4$. Two equal totals retain their tie. A strict order may collapse but cannot reverse, because a reversed order would cost at least one integer step. Therefore every new upper cut is an old upper cut. In particular the original paired bases still work. A nonzero difference of integer totals is at least one in magnitude, so

$$
(b-b')^2\le 4(t/a)^2(s-s')^2.
$$

The [reduction](lean/TetraStereo/Combinatorics/FlagCost.lean#L2081) only needs the decoded integer triples. It does not assume that a full Gaussian system survives rounding. The subspaces used for projected cuts are already present, so no approximate product law is substituted for the exact one.

Let $\mu$ be the common probability law of $p,e$ on this alphabet. For every upper set $U$ we use only the exact identity

$$
\ell(p_U,e_U)=N\mu(U)(1-\mu(U)).
$$

Apply the integer result to the cut at $z_j$. Its loss is at least $N\mu_i\mu_j$. Thus for **every** ordered pair, with a different rounding allowed for each,

$$
N\mu_i\mu_j(x_i-x_j)^2\le40\cdot144^K ND.
$$

The left side sums to twice $N$ times the variance $v$. This gives the [single-block bound](lean/TetraStereo/Combinatorics/FlagCost.lean#L2228)

$$
v\le20 K^2\,144^K D.
$$

There is no lower cutoff on the mass of an atom or on a gap. The bound deteriorates rapidly as the number of levels grows.

## Independent products

Let $f_{ci}$ be the paired difference in comparison $c$ for block $i$. Each comparison may use its own paired basis. Assume that for each $c$ the positions form a uniform product over blocks, the differences have mean zero, and the combined difference is $\sum_i w_i f_{ci}$. This is what happens for nonnegative weighted sums of block scores in tensor products with the corresponding product bases and common frame means. The array theorem also permits signed weights whenever the additive representation holds.

For each fixed comparison the cross terms vanish. The combined mean square is the sum of the individual mean squares weighted by $w_i^2$. Summing over all six comparisons includes each block's worst one. Taking the largest combined error pays a factor of at most six. [Lean checks](lean/TetraStereo/Combinatorics/FlagCost.lean#L2457) the product average, with the [block hypothesis](lean/TetraStereo/Combinatorics/FlagCost.lean#L2422) connecting each array maximum to the six geometric costs. With $K_i$ levels in block $i$, the same [averaging lemma](lean/TetraStereo/Combinatorics/FlagCost.lean#L2382) yields

$$
D_{\rm product}\ge\sum_i\frac{w_i^2 v_i}{120 K_i^2\,144^{K_i}}.
$$

In particular, the variance carried by blocks with $K_i\le K$ is at most $120 K^2\,144^K D_{\rm product}$. This is the claimed necessary condition as the error tends to zero. No assertion is made that large blocks suffice.

## A separate independence check

For additive scores on uniformly chosen Boolean masks, [SignedExterior](lean/TetraStereo/Combinatorics/SignedExterior.lean#L140) proves that exact independence is equivalent to disjoint nonzero coefficient supports. The two extreme joint outcomes force this even for signed coefficients. The [signed estimates](lean/TetraStereo/Combinatorics/SignedExterior.lean#L226) are conditional on the stated unsigned inequalities and comparison estimates. They are separate from the six-comparison proof.
