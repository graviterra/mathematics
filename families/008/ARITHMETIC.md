# Which shifts can a stencil hear?

The [two recorded patterns](../../experiments/) agree on every directed triple. A stencil made from the second chord breaks the tie. The same stencil works on a grid of prime labels with 17 positions along each axis. There we can prove that **exactly three fixed four-point tests** are needed to recover a shift.

## Move one of four tests

Take $N=39\,215=11\cdot23\cdot31\cdot5$. Give each prime a row of three discrete logarithms, reduced modulo 17. To check a column, start at 1 and multiply by its indicated base modulo the column prime until reaching the row prime. Reduce the step count modulo 17.

| Prime | Base 5 mod 103 | Base 3 mod 137 | Base 7 mod 239 |
|---|---:|---:|---:|
| 11 | 10 | 3 | 4 |
| 23 | 7 | 6 | 12 |
| 31 | 6 | 5 | 1 |
| 5 | 1 | 7 | 2 |

Call the rows $v_1,\ldots,v_4$ in this order. The first three have determinant 8 modulo 17 and $v_4=v_1+v_2+3v_3$. Thus as the test vector $u$ ranges over $\mathbb F_{17}^3$, the coordinates
$$
(x,y,z)=(v_1\cdot u,v_2\cdot u,3v_3\cdot u)
$$
visit every point once. Count how many of four tests pass by evaluating
$$
F_b(x,y,z)=[x=0]+[y=0]+[z=0]+[x+y+z=b].
$$
At $b=0$ these are exactly the membership tests of [note 196](../../preprints/arithmetic/notes/196-interval-masses.md). Weighting each pass by $\log_2 p$ gives the logarithm of its integer mass $H_u$. The variable $b$ is an **introduced shift** in the last test. In the original arithmetic problem all tests pass at the origin.

Slide a stencil with offsets $D$ over the grid. Multiply the readings at its holes and add over all starts to get
$$
S_D(b)=\sum_{w\in\mathbb F_{17}^3}\prod_{h\in D} F_b(w+h).
$$
All arithmetic inside the tests is modulo 17. The sum and products of readings use ordinary integers. The stencils are directed. Write $e=(1,0,0)$ and $f=(0,1,0)$ in the new coordinates.

| Stencil | $b=0$ | $b=7$ |
|---|---:|---:|
| $A=(0,e,4e,6e)$ | 1,160 | 1,160 |
| $B=(0,e,3e,7e)$ | 1,160 | 1,162 |

**Why triples miss the shift.** Expand the product by choosing one test per hole. Any three different test rows are independent. Whenever a term uses at most three different tests, a single translation of the starting point absorbs their shifts simultaneously, even when a test occurs several times. Consequently every sum through order three is independent of $b$.

## Choose the measurements

At order four, only the 24 assignments using each test once can vary. If $h_i$ is assigned to test $i$, the first three tests force the start to be $(-h_{1x},-h_{2y},-h_{3z})$. The fourth passes precisely when
$$
b=h_{4x}+h_{4y}+h_{4z}-h_{1x}-h_{2y}-h_{3z}.
$$
Let $n_D(b)$ count the permutations giving this residue. Then $S_D(b)=K_D+n_D(b)$ for a constant $K_D$. With positive weights $m_i$ on the four tests the varying part becomes $(\prod_i m_i)n_D(b)$, so the same comparisons hold for the logarithmic masses.

For holes on the $e$ axis, $n_D(b)$ is twice the number of ordered pairs of distinct holes separated by $b$. The two unused holes can swap places. The difference 7 occurs once in $B$ and never in $A$ on this clock. On the original twelve-step clock the two chords have identical difference counts. **Every four-hole stencil confined to this axis gives the same answer at $b$ and $-b$.**

Two stencils using a second axis resolve the remaining ambiguity. Take $C=(0,e,5e,4f)$ and $D=(0,2e,6e,4f)$. Each row below lists the counts $n$ in order from $b=0$ through 16. Reproduce a row by tallying the displayed residue over the 24 permutations. For the unweighted constant, sum the products at $b=0$ over the $17^3$ starts and subtract the first count.

| Stencil | $K$ | Counts |
|---|---:|---|
| $A$ | 1,160 | 0 2 2 2 2 2 2 0 0 0 0 2 2 2 2 2 2 |
| $B$ | 1,160 | 0 2 2 2 2 0 2 2 0 0 2 2 0 2 2 2 2 |
| $C$ | 689 | 3 4 0 2 3 3 0 0 1 1 0 0 2 1 1 0 3 |
| $D$ | 689 | 3 0 6 0 3 0 3 1 0 1 0 2 0 1 0 4 0 |

The 17 triples in rows $B,C,D$ are distinct. **Two fixed stencils cannot do this.** Each row sums to 24. Seventeen distinct pairs of nonnegative integers have total coordinate sum at least
$$
0+2\cdot1+3\cdot2+4\cdot3+5\cdot4+2\cdot5=50>48,
$$
by taking the cheapest pairs first. If both musical stencils are required, ten shifts give $(2,2)$ in their rows. Separating those ten with one more row would cost at least $0+1+\cdots+9=45>24$. In that design all four rows are necessary and sufficient.

## A general rule for directed correlations

Over $\mathbb F_q^k$ take distinct lines with fixed nonzero representatives $v_i$, positive masses $m_i$ and one offset $a_i$ per line. Put
$$
F(u)=c+\sum_i m_i[v_i\cdot u=a_i].
$$
Here $c$ is constant. For an unshifted arithmetic table, combine all primes on a line by adding their log masses. Put the zero labels in $c$. The full directed correlations of order $s$ give $\mathbb E_u\prod_{j=1}^s F(u+h_j)$ at every list of offsets, **including repetitions**. This is a richer measurement than querying just a few distinct stencils.

**Pairs recover the masses.** For $\mu=\mathbb E F$ and $R(h)=\mathbb E_u F(u)F(u+h)$,
$$
R(h)=\mu^2+\sum_i m_i^2\frac{q[v_i\cdot h=0]-1}{q^2}.
$$
Two different tests are independent. A test and its translate coincide or are disjoint. Thus the contrast of [note 194](../../preprints/arithmetic/notes/194-direction-contrast.md), now applied to the lag $h$, gives for any nonzero $w$
$$
\mathbb E[R(h)\mid w\cdot h=0]-\mathbb E R(h)
=\frac{q-1}{q^2}m_w^2,
$$
where an absent line has mass zero. The nonnegative square root recovers each mass, however the tests were shifted. The mean gives $c=\mu-\sum_i m_i/q$. In note 196 this recovers $m_w=\log_2 T_w$, where $T_w$ includes each prime power in full. If two primes share the same line their contributions remain combined. Lean proves [the directional pair formula](../../formalizations/lean/TetraStereo/Combinatorics/ArithmeticCorrelation.lean#L118) for one shifted stripe and arbitrary functions of off-target linear forms.

Suppose every occupied line has mass at least $M>0$. Even an estimate of $R$ with uniform error strictly below $(q-1)M^2/(4q^2)$ suffices to find the occupied lines. Subtracting two averages at most doubles the error, so the threshold $(q-1)M^2/(2q^2)$ separates them from empty lines.

**Which offsets survive?** For $r\ge2$, correlations through order $r$ determine the offsets up to a common translation of the grid exactly when all linear relations among the $v_i$ are spanned by relations involving at most $r$ rows.

To see what a relation reveals, take $\sum_{i\in I}t_i v_i=0$ with every $t_i\ne0$ and $1\le |I|=s\le r$. At independent uniform points $X_i$ write $Y=\prod_{i\in I} F(X_i)$ and $T=\sum_{i\in I}t_i v_i\cdot X_i$. Then
$$
\mathbb E[Y\mid T=d]-\mathbb E Y
=\frac{\prod_{i\in I}m_i}{q^s}
\left(q\left[\sum_{i\in I}t_i a_i=d\right]-1\right).
$$
The relation makes $T$ a function of differences from the first point. That point stays uniform given the differences, so the left side is a difference of averages of available correlations. In the expansion of $Y$, any constant or wrong line at position $i$ leaves $v_i\cdot X_i$ uniform, cancelling that term. The one matching event has probability $q^{-s}$ before conditioning and forces the indicated value of $T$.

The same cancellation works in both contrast formulas if we add the nuisance terms of note 194 to $F$ and restrict to lines with all entries nonzero that differ from the public line. Each nuisance has constant conditional mean given the corresponding linear form. For the pair contrast use two independent points $X_1,X_2$ and condition on $w\cdot(X_2-X_1)=0$.

For the converse, return to the displayed model with a constant and one shifted test per listed line. Each expanded product at fixed lags imposes a linear system on the start. A consistent system contributes a fraction $q^{-\mathrm{rank}}$ of starts. Consistency depends only on the relations among its at most $r$ rows, including any repetitions. Hence knowing all short relation sums gives every such correlation.

Finally, changes in the offsets that annihilate every relation are exactly the vectors $(v_i\cdot u)_i$, by the column space identity for a matrix with rows $v_i$. If short relations span a proper subspace, its annihilator is strictly larger, giving indistinguishable offsets unrelated by translation. Choosing a basis of rows and expressing every other row in it proves that $k+1$ always suffices. A basis together with its sum needs all $k+1$ for $k\ge2$, as in the three-dimensional example.

The span criterion and the sharp stencil counts are written results for supplied correlations. The [offline checker](../../verification/#check-the-arithmetic-in-family-020) recomputes all 68 four-point sums. It provides no efficient way to obtain them from $N$ alone. The arithmetic table of [Family 020](../020/) already has known offsets. Its remaining problem is the cost of obtaining informative readings.
