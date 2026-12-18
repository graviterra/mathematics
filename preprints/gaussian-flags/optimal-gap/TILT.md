# A stronger positive mean gap by balancing the pair totals

In the [finite signed model](../arithmetic-depth/GAP.md), let $D_{\rm av}$ be the mean of the three squared distances between positive pair totals on each of the seven lines, with equal weights throughout. Then

$$
 D\ge D_{\rm av}>\frac{113107}{5000000}=0.0226214.
$$

This is a lower bound. The exact optimum remains open. It holds under exact independence, using only the common signed splittings and their pairwise second moments. The metric change below affects only the Euclidean representatives. All original ranks and independence requirements stay unchanged.

## Balancing a third family

Use the spectral representatives and potentials of [the volume argument](../arithmetic-depth/MOMENT.md), with common metric $g$. Let $A,B$ denote the means of the seven positive and seven negative representatives, and $C$ the mean of the 21 positive pair-total representatives. Use $\phi_P,\phi_N,\phi_V$ for the corresponding means of potentials. Divide scores by $\sqrt n$ and use the unnormalized Frobenius product, equivalent to using raw scores with normalized trace.

Whenever finitely many flags split on one basis and their scores sum to zero at **every basis vector**, the sum of their potentials is bounded below uniformly in $g$. Write $E$ for the basis matrix and factor $gE=QR$ with $Q$ orthogonal and $R$ upper triangular. A cut indexed by a subset $J$ of basis vectors has transported volume at least

$$
 \frac{\prod_{j\in J}|R_{jj}|}{\operatorname{vol}(E_J)}.
$$

Indeed, project the selected columns onto the corresponding columns of $Q$. This cannot enlarge volume and the principal minor of $R$ is triangular. The denominator converts the original cut basis to unit volume. The full determinant satisfies $\log|\det g|=\sum_j\log|R_{jj}|-\log|\det E|$. The cut coefficients are nonnegative. In the resulting lower bound the coefficient of $\log|R_{jj}|$ is exactly the sum of the scores at $j$, hence zero. Only constants remain.

Apply this observation in an ordered frame to the positive pair total on its first two axes and the two negative singletons on their dual axes. Their scores are $a+b,-a,-b$. Averaging over all ordered frames counts each positive pair equally and each negative singleton equally, so $\phi_V+2\phi_N$ is bounded below. Likewise $\phi_P+\phi_N$ is bounded below.

A smaller selection of frames suffices. With line $L_i=\{i,i+1,i+3\}$, take spectator $i+2$ throughout. For the three ordered pairs of points with offsets $(1,3),(3,0),(0,1)$, the two dual functionals have kernel lines with offsets $(2,1),(6,2),(1,6)$ respectively. For example the functional dual to $i+1$ in the first pair kills $i+3$ and $i+2$, so its kernel is $L_{i+2}$. Each fixed offset translates the seven lines bijectively. Thus the 21 selected frames count each pair once and each negative singleton six times among the two dual axes. The spectator and its own dual have scores $z,-z$ and give the singleton bound by the same translation argument.

Set $s=761/72$. The potential

$$
 \Phi=(\phi_V+2\phi_N)+(s-2)(\phi_P+\phi_N)
$$

is bounded below. Its derivative in direction $Hg$ is the Frobenius product of $H$ with

$$
 R_0=C-2A+s(A+B).
$$

Apply the same compact penalty as in the volume argument. With $\eta=1/2000000$ it gives a common metric satisfying $\|R_0\|^2\le10^{-12}$. We use this metric throughout. In particular we do **not** impose $A+B=0$ as another constraint.

## Two uses of the point-line design

Write $a=\|A\|^2$, $b=\|B\|^2$. Summing the nonnegative incident pairings and centering both families gives

$$
 -3\langle A,B\rangle\le \sqrt{2(1-a)(1-b)}
 \le \sqrt 2(1+\langle A,B\rangle).
$$

The first inequality uses that the incidence matrix has singular value $\sqrt2$ on centered vectors. The second uses $a+b\ge-2\langle A,B\rangle$. In particular

$$
 -\langle A,B\rangle\le \frac{\sqrt2}{3+\sqrt2}
 \le \frac{3363/2378}{3+4756/3363}.
$$

On a line write $X_i$ for its three point representatives and $V_i$ for the pair total omitting $i$. Write $m,F$ for their respective line means, $v=\mathbb E\|V_i-F\|^2$ over lines and omissions. Contraction gives $3v\le D_{\rm av}$. The same incidence design yields

$$
 \mathbb E\|m-A\|^2=\frac29(1-a),\qquad
 \mathbb E\|X_i-m\|^2=\frac79(1-a),\qquad
 \mathbb E\|F-C\|^2=2-v-\|C\|^2.
$$

Rank alignment with the two constituents gives

$$
 \begin{aligned}
 2 &\le \mathbb E\langle V_i,3m-X_i\rangle\\
   &=2\langle C,A\rangle+2\mathbb E\langle F-C,m-A\rangle
     -\mathbb E\langle V_i-F,X_i-m\rangle.
 \end{aligned}
$$

Use the nonnegative squares of $k(F-C)-(m-A)$ and $l(V_i-F)+(X_i-m)/2$ with $k=6/13$ and $l=21/5$. For $q=2/(9k)+7/(36l)=19/36$ this gives

$$
 2\le 2k+q+(l-k)D_{\rm av}/3+
 2\langle A,C\rangle-k\|C\|^2-qa.
$$

## Why this weight works

Set $K=4-4k-q=761/468$. We chose $s=K/(2-4k)$ so the last three terms become exactly

$$
 -K\langle A,B\rangle-k\|C-2A\|^2+(2-4k)\langle A,R_0\rangle.
$$

The residual term is at most $10^{-7}a+10^5\|R_0\|^2\le 2\cdot10^{-7}$ by a squared norm inequality and $a\le1$. Consequently

$$
 D_{\rm av}\ge
 \frac{3}{l-k}\left(2-2k-q-K\frac{3363/2378}{3+4756/3363}-2\cdot10^{-7}\right)
 >\frac{113107}{5000000}.
$$

The numerical lower expression is approximately $0.0226214193$. This estimate uses neither a limiting metric nor any identification of pair-total representatives with sums of singleton representatives.

## What the kernel proof uses

[Minor.weights](lean/TetraStereo/Combinatorics/Minor.lean#L155) permits a factorial loss for each projected minor, constant in the metric. This adds a fixed constant to the lower bound and suffices for the variation argument. [TiltBound.three](lean/TetraStereo/Combinatorics/TiltBound.lean) cancels the diagonal terms for a triple. The [rational theorem](lean/TetraStereo/Combinatorics/TiltBound.lean#L113) derives the metric bound and the mean comparison directly from rational frame displays and the opposite slots. The signed display carries the scores already divided by the square root of the dimension. It need only supply the two product laws used for the centered cross terms. The stronger matrix independence assumption is compatible with these requirements.
