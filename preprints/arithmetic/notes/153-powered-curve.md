# Using higher powers after the first curve

Research derivation • 14 December 2026

The key choice is to use different lattices before and after finding a curve. Initially a single power of the line is enough. On the curve one can use up to eight powers in the calculation below. The dangerous case is a line that divides the curve more than once modulo the input. There the first derivatives themselves give another equation.

## 1. Theorem

In the notation of [note 152](152-curve-volume.md), take an odd $N$, an integral affine polynomial $F$, positive integer bounds $H_1,H_2$ and $Z=H_1 H_2$. Suppose some integer point $P=(u,v)$ in the centered box has $\sqrt{N/2}\le g=\gcd(N,F(P))<N$. A proper divisor can be found deterministically in polynomial bit time under the condition
$$
                      \boxed{(2^{32} Z)^{70}\le N^9 .}            \tag{1}
$$
By polynomial subdivision this permits $Z\le b^K N^{9/70}$ for every fixed $K$, with $b$ the bit length of $N$. Equal radii may reach $b^K N^{9/140}$. There is no assumption that $N$ is squarefree or that reduced polynomials are independent.

The algorithm uses a fixed, potentially large maximum dimension. The effect on the equal-width coefficient decision is to increase the sufficient cofactor count from $b^K N^{1/10}$ to $b^K N^{9/70}$. The dense example in [note 150](150-cofactor-boxes.md) still lies beyond the count bound.

## 2. Start with one quintic

If either slope gives a proper gcd, take it. If a slope vanishes modulo $N$, handle a constant or the [univariate linear problem](08-two-intervals-and-small-roots.md). The remaining two slopes are units. Order the variables so $H_1\ge H_2$, and normalize $F=X+aY+c$ with $a$ a unit. Preserve this orientation for the polynomial estimates.

Use the lattice $L_5$ of note 152, with determinant $N^6 Z^{35}$ in dimension 21. Its first LLL row has scaled 1-norm at most
$$
     \sqrt{21}\,2^5 N^{2/7} Z^{5/3}
                 \le 2^{8-160/3}\sqrt N<2^{-45}\sqrt N .
$$
It therefore gives an integer equation at $P$. Factor it over the rationals, retaining primitive integral irreducible factors $C$ separately. Every such factor of degree $e$ has
$$
             B=\|C(H_1 X,H_2Y)\|_\infty
                  \le 2^{10}\|\text{first row}\|_1
                  <2^{-35}\sqrt N .                             \tag{2}
$$
Indeed use the Mahler bound of note 152 and the fact that the scaled integral cofactor has Mahler measure at least one, by successive leading coefficients. Lines are handled as before. Work on a branch of degree $2\le e\le5$ with $C(P)=0$.

## 3. What multiplicity means over a composite

Use $F,Y$ as integral coordinates, which is a translation and shear with integral inverse. Write $C=\sum C_i(Y)F^i$. Test the coefficients of $C_0$ against $N$ by gcd. Absent a split, we have either a unit coefficient or $C_0=0\bmod N$. In the latter case test $C_1$ similarly.

If both vanish modulo $N$, $C$ is divisible by $F^2$ modulo $N$. Therefore both first derivatives of $C$ evaluate to multiples of $g$ at the point. Their absolute values there are at most $5n_5 B<g$ by (2), so both are zero as integers. Some derivative polynomial is nonzero and has smaller degree than $C$. Solve the coprime intersection directly. This step handles arbitrary higher multiplicities too.

For the remaining cases write $t=0$ if $C_0$ has a unit coefficient, and $t=1$ if $C_0=0\bmod N$ and $C_1$ has a unit coefficient. Let $I=(N,F)$ in $\mathbb Z[X,Y]$. For every positive integer $m$ we have
$$
                 CG\in I^m \quad\Longleftrightarrow\quad
                             G\in I^{m-t}.                        \tag{3}
$$
Here $I^0$ is the entire polynomial ring. To see this, $G=\sum G_i(Y)F^i$ belongs to $I^j$ exactly when $N^{j-i}$ divides every $G_i$ for $i<j$. Its degree-$j$ initial form, when it belongs to $I^j$, is
$$
       \sum_{i=0}^j (G_i/N^{j-i}\bmod N)\,U^{j-i}V^i .
$$
It vanishes exactly for membership in $I^{j+1}$. These forms multiply by ordinary coefficient convolution. The initial form for $C$ is $C_0$ at order zero or $(C_0/N)U+C_1 V$ at order one. In either case its leading coefficient in $V$ is a non-zero-divisor over $(\mathbb Z/N)[Y]$, by reduction at each prime power as in note 152. Thus multiplication by this form is injective. Applying it to the first nonzero initial form of any nonzero $G$ proves (3). This argument retains each prime-power multiplicity without knowing those primes.

## 4. The projection determinant

Write $L_{d,m}$ for the scaled polynomials of degree at most $d$ in $I^m$. For the parameters used below $0\le m\le d$. In the basis $F^i Y^j$, the exponent of $N$ in the determinant is
$$
 A(d,m)=\sum_{i=0}^{m-1}(m-i)(d+1-i)
            =m(m+1)(3d+4-m)/6 .
$$
Hence the determinant is $N^{A(d,m)}Z^{w_d}$, with $n_d=(d+1)(d+2)/2$ and $w_d=d n_d/3$. Every evaluation at $P$ is divisible by $g^m$.

Project out the scaled multiples of $C$ as in [note 152, sections 3 and 4](152-curve-volume.md). Define
$$
 \begin{aligned}
 s&=n_{d-e}, &r&=n_d-s,\\
 J&=A(d,m)-A(d-e,m-t), &W&=w_d-w_{d-e}.
 \end{aligned}
$$
By (3) the integral multipliers are exactly the degree-$d-e$ part of $I^{m-t}$, including all lower degrees. The convolution estimate of note 152 gives
$$
           \det\pi L_{d,m} \le 2^{2ds}N^J Z^W B^{-s}.              \tag{4}
$$
It suffices to make $\sqrt{n_d}\,2^{(r-1)/4}(\det\pi L_{d,m})^{1/r}<g^m$. The integer lift then gives a second equation coprime to $C$. It suffices to verify
$$
             2^{2ds+r(5+r/4)} N^J Z^W < g^{mr} B^s,              \tag{5}
$$
since $n_d\le325$. The large projected equations need only be constructed after identifying $C$.

## 5. Lower bounds supplied by the curve

When $t=0$ use $B\ge1$. The rest of this section assumes $t=1$. Thus $C=FQ+NR$ with the degree constraints of note 152. In the following estimates $a_0,c_0$ are chosen so that
$$
                       B\ge 2^{-11}Z^{a_0}N^{c_0}.              \tag{6}
$$

**Conic.** Solve singular conics directly. Otherwise use $(a_0,c_0)=(2/3,1/3)$ by the symmetric determinant of note 152.

**Smooth cubic.** Use $(1,1/6)$ by the square divisibility in (5) of note 152.

**Singular cubic.** Solve all rational singular points and test the line at each primitive representative by gcd. Geometrically reducible irreducible rational cubics have only singular rational points. In the remaining case the unique singularity is represented by $s_0$. With $\nu$ as in note 152, if $\nu\ge1$ use $(6/5,1/5)$ by the first inequality involving $Z^6\nu^3$ in (6) there. The bound on the numerical constant is unchanged.

For $\nu<1$, $s_0=(s_1,s_2,0)$ lies at infinity and $|s_i|\le H_i$. If $F(s_0)=s_1+a s_2=0\bmod N$ in homogeneous coordinates, primitivity implies $s_2$ is a unit. Then $s_2F(P)$ reduces to $s_2u-s_1v+c s_2$, with the variable part bounded by $2Z$. Solve this univariate problem. Otherwise $F(s_0)$ is a unit after the gcd test. In the coordinates of note 152, section 6.2, the quadratic partner reduces to a binary quadratic, independent of the last variable. Consequently
$$
             F(P)\,D_{s_0}C(P)=0\bmod N
$$
by differentiating the homogeneous identity along $s_0$ and using $C(P)=0$. Here $P$ is homogenized with last coordinate one. The derivative is the binary quadratic $Q_2$ in the singularity coordinates. It cannot vanish at $P$ since that would also give $D_3=0$ at a common binary projective point, and the finite point $P$ is distinct from $s_0$. Thus its magnitude is at least $N/g$. The scaled coefficient bound and $\nu<1$ give magnitude at most $30B$. In particular
$$
                              B g\ge 2^{-11}N .                   \tag{7}
$$

**Degrees four and five.** If the curve is independent of $X$, solve its univariate equation then the remaining linear problem. If it is linear in $X$, write $C=XQ(Y)+D(Y)$. Since $C_0$ vanishes modulo $N$, substitution shows $C=FQ\bmod N$. At $P$, $Q(v)\ne0$, since otherwise $Y-v$ would divide $C$. As $N/g$ divides $Q(v)$ and $|Q(v)|\le(e+1)B$, (7) follows.

Otherwise the degree in $X$ is at least two, so $B\ge H_1^2$. The top homogeneous part of $C$ must contain a term involving $X$. Indeed if it were only $dY^e$, its coefficient would vanish modulo $N$ by monic division by $F$, contrary to $0<|d|\le B<N$. Therefore $B\ge H_1H_2^{e-1}$. Together these imply
$$
                    B\ge Z^{2(e-1)/e}.                           \tag{8}
$$
For example if $H_1\ge H_2^{e-1}$ use the first bound, and otherwise the second. Use $(a_0,c_0)=(3/2,0)$ or $(8/5,0)$ accordingly. This elementary bound avoids the need for higher-degree discriminants.

## 6. Exact choices and endpoint

| $e$ | $d$ | $m$ | $n_d$ | $s$ | $r$ | $J$ for $t=0$ | $J$ for $t=1$ | $W$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 5 | 1 | 21 | 10 | 11 | 2 | 6 | 25 |
| 3 | 15 | 4 | 136 | 91 | 45 | 30 | 76 | 316 |
| 4 | 24 | 8 | 325 | 231 | 94 | 144 | 284 | 1,060 |
| 5 | 6 | 2 | 28 | 3 | 25 | 15 | 18 | 55 |

For (6) put $L=mr/2-J+c_0s$ and $V=W-a_0s$. At $t=0$ use $(0,0)$. For (7) use $(0,1/2)$ **only in the combined bound** $g^{mr}B^s\ge 2^{-11s}N^s g^{mr-s}$, since $mr\ge s$ in all three applicable rows. In all cases (5) follows from
$$
               2^{D} Z^V <N^L,\qquad
               D=(2d+11)s+r(5+m+r/4).
$$
The [twelve rational comparisons](curve-budgets.csv) give $70L-9V>0$ and $32V-D>0$ in every case, with $V>0$. Substitution from (1) proves the strict inequality. For instance at $e=4,t=1$ using (8), $L=92$ and $V=1427/2$, so $70L-9V=37/2$. The first quintic sets the limiting exponent in this construction.

All dimensions are fixed. Monic substitution, saturation, rational projection, LLL with a lift and univariate root isolation have polynomial bit cost here. To absorb $b^K$ and the factor $2^{32}$ subdivide the longer interval into consecutive translated boxes, using the plan in note 152 with target product $2^{-32}N^{9/70}$. When this would require a singleton use the linear univariate theorem for the remaining variable, whose length is $O(b^K N^{9/70})$. The number of subdivisions is polynomial with a large constant.

Under the promise of [note 150](150-cofactor-boxes.md) repeat its covering proof using $N^{9/70}$ everywhere it used $N^{1/19}$ in the count and slice bounds. Compare by seventieth powers. Since $9/70<1/4$ the exclusion of three fine directions continues to hold. This proves the new count guarantee for the original divisibility query. There is no general upper bound of this size on the surviving set.

## 7. Finite tests

The [ten quintic systems](quintic-boxes.csv) met (1) and all missed the numerical condition of note 152. Their first two ordinary quintics were already coprime. Solving the resultant and verifying the gcd found the constructed divisor in all ten. The largest input had 2,048 bits with 231 bits in the sum of the two radius exponents. These are constructed tests, with probable-prime generation and exact divisor checks.

In a separate [nine-curve experiment](double-curve.csv) we imposed a modular line with multiplicity one on three smooth cubics, three singular cubics and three quartics. Using $d=7,m=2$ for all nine, we verified the multiplier index by exact Gram determinants, projected away the curve, lifted a short row and recovered the designated gcd at a common integer point in every case. This tests (3) and (4) at the first nontrivial multiplicity. It does not exercise the largest dimensions in section 6. We also checked a differential determinant for the quartics before replacing that argument with (8). The [replay guide](REPLAY.md) separates these experiments from the rational checks proving the bounds.

In the [same census as note 152](powered-screen.csv) a further 5,725 mixed queries satisfied $M^{10}>N$ and $M^{70}\le N^9$. They gave 4,723 yes and 1,002 no by direct divisibility, checked against independent carries. The total within the three successive bare count thresholds is now 18,072 of 1,803,910 mixed queries. This comparison uses $K=0$ and the same limitations as the preceding census. In particular it is a measure of the size conditions alone.

A separate [coefficient test](curve-powers.csv) checked (3) on 19,200 pairs of small polynomials at eight composite moduli including prime powers. It used $m=1,2,4,8$ and both initial orders. All membership decisions matched. For the necessity of the coefficient test, at $N=15$ take $C=3F+15^2$ and $G=5$. Then $CG\in I^2$ although $G\notin I$. The coefficient 3 already gives a proper gcd. Omitting that check would invalidate the unrestricted implication.
