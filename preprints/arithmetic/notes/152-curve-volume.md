# Projecting away a common curve gives the one-tenth exponent

Research derivation • 14 December 2026

A short lattice row can vanish on an entire curve. There are two ways the curve can help. If its reduction does not contain the line we were testing, the lattice of its multiples has large index. If its reduction does contain that line, **a determinant has to be divisible by the input**. For a smooth cubic it must even be divisible by the square of the input. This forces the real volume occupied by the multiples of the curve to be large. Projecting away this volume makes a second equation small.

## 1. The result

Let $N>1$ be odd, $b$ its bit length, and $F$ an integer affine polynomial in two variables. Let $H_1,H_2$ be positive integers and $Z=H_1H_2$. Suppose there are integers $|u|\le H_1$, $|v|\le H_2$ with
$$
                  \sqrt{N/2}\le g=\gcd(N,F(u,v))<N .
$$
Then a proper factor can be found deterministically in polynomial bit time whenever
$$
                     \boxed{\quad 2^{90} Z^{10}\le N .\quad}       \tag{1}
$$
No squarefreeness, generic position, or algebraic independence assumption is used. The procedure also works for $Z\le b^K N^{1/10}$ for any fixed $K$ by polynomial subdivision. For equal radii this permits $H_1=H_2\le b^K N^{1/20}$ for arbitrary fixed $K$. The former equal-radius exponent from [note 148](148-two-coordinates.md) was $1/29$. The former exponent for unrestricted products of radii was $1/19$.

The conclusion is a split. A small representation still has to be supplied or constructed. Section 8 applies the bound to the original decision using the input alone. This is a research argument and has not undergone formal verification. No claim of historical priority is made.

## 2. Obtain one cubic

Test the slopes by gcd, as in [note 148](148-two-coordinates.md). If both vanish modulo $N$, test the constant. Otherwise exchange variables as needed and normalize a unit coefficient so $F=X+aY+c$ modulo $N$. The gcd at every point is unchanged.

Let $P_d$ denote the space of polynomials through total degree $d$, with $n_d=(d+1)(d+2)/2$ monomials. Use $w_d=d n_d/3$. The lattice $L_d$ consists of the integer polynomials in $P_d$ divisible by $F$ modulo $N$, with each coefficient of $X^i Y^j$ scaled by $H_1^iH_2^j$. Equivalently take the coefficients of $P(H_1 X,H_2 Y)$. Its determinant is
$$
                     \det L_d=N^{d+1} Z^{w_d}.
$$
Indeed division by monic $F$ leaves $d+1$ arbitrary coefficients in $Y$. This is triangular in the basis of monomials in $F,Y$. Each row evaluates to a multiple of $g$ at the hidden point after undoing the scale.

Apply [LLL with parameter $3/4$](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) to $L_3$. The first row has scaled 1-norm at most $\sqrt{10}\,2^{9/4}(N^4 Z^{10})^{1/10}<\sqrt{N/2}$ by (1). Its polynomial vanishes at the hidden point. Take the primitive irreducible rational factors, one at a time. A nonzero constant gives no point. Handle lines by integral parametrization and the [univariate small-root bound](08-two-intervals-and-small-roots.md). The parameter interval has length at most $2\max H_i$ since some integral step has magnitude at least one. Fixed-degree factorization can also use the algebraic sampling and rational arithmetic of [note 147](147-quotient-cuts.md), or ordinary rational polynomial factorization.

Let $C$ be a primitive irreducible factor of degree $e=2$ or 3 on which the desired point lies. We need to find a second polynomial coprime to it. Write $C_H=C(H_1 X,H_2 Y)$ and $B=\|C_H\|_\infty$ for the maximum absolute coefficient. A comparison of volumes will use this actual coefficient size even if some other factor of the first row is small.

## 3. Projecting with an exact integer lift

For $d\ge e$ let $V$ be the rational subspace of scaled multiples of $C$ in degree at most $d$. Its dimension is $s=n_{d-e}$. Let $\pi$ be orthogonal projection onto its perpendicular space. The projected lattice has rank $r=n_d-s$ and
$$
              \det\pi L_d=\frac{\det L_d}{\det(L_d\cap V)}.       \tag{2}
$$
A basis of $L_d\cap V$ extends to a lattice basis because this intersection is saturated in $L_d$. Orthogonally projecting the remaining basis vectors gives the formula by volume. One can equally project all generators, clear a common denominator, and compute a row basis with integer transformation records. Restore the scale after reduction. Everything has fixed dimension and polynomial bit length.

For any projected vector keep a preimage in $L_d$. At a point of $C=0$ the normalized monomial evaluation vector with entries $(u/H_1)^i(v/H_2)^j$ annihilates $V$. Its pairing with the projected vector is exactly the integer evaluation of the preimage, a multiple of $g$. A nonzero projection certifies that the preimage is not a multiple of $C$. Hence it suffices that
$$
        \sqrt{n_d}\,2^{(r-1)/4} (\det\pi L_d)^{1/r}
                           < \sqrt{N/2}.                          \tag{3}
$$
Apply LLL in the projected lattice and lift its first row. The preimage and $C$ are coprime over the rationals. Solve the isolated intersections by resultant and rational-root tests, including any degree drops after substitution, and verify each gcd. We never need to round a projected row back to a nearby integer polynomial.

## 4. An elementary volume lower bound

The scaled integral multiples of $C$ have determinant at least
$$
                       (2^{-2d}B)^s Z^{w_{d-e}}.                 \tag{4}
$$
Primitivity and Gauss's lemma ensure their unscaled multipliers are integral. The coefficient scaling of these multipliers gives the factor $Z^{w_{d-e}}$. Multiplication by $C_H$ has every singular value at least $2^{-2d}B$ on this space, as follows.

For a nonzero polynomial $A$ use its Mahler measure $M(A)$, the exponential of the mean of $\log |A|$ on the product of the two unit circles. In one variable factoring into linear terms gives $M(A)=|a_n|\prod\max(1,|\rho|)$ from the circle average for each root. The coefficient at index $i$ has magnitude at most $\binom ni M(A)$ by the elementary symmetric functions. Apply this inequality in the first variable on each slice, take logarithmic means in the other variable, and apply the one-variable bound again. Thus $\|A\|_1\le2^{\deg_X A+\deg_Y A}M(A)$. Also $M(A)\le\|A\|_2$ by the mean inequality and orthogonality on the circles. The one-variable formula applied on slices gives integrable logarithms for nonzero polynomials. Zero slices of measure zero have no effect. Using multiplicativity, for any nonzero multiplier $G$ of degree at most $d-e$,
$$
 \|C_HG\|_2\ge M(C_H)M(G)\ge 2^{-2d} B\|G\|_2 .
$$
This proves (4).

Test the coefficients of $C(-aY-c,Y)$ against $N$ by gcd. Take a proper divisor if available. Two cases remain.

* A unit coefficient makes the restriction a nonzero polynomial at every prime of $N$. Multiplication by this restriction is injective even modulo $N$. At each prime power reduce a nonzero multiplier after stripping its common power of that prime and use the domain over the residue field. Thus a multiple of $C$ belongs to $L_d$ exactly when its multiplier belongs to the corresponding unscaled congruence lattice in degree $d-e$. In (4) the determinant gains a factor $N^{d-e+1}$.
* If every coefficient vanishes, there is an integral identity $C=F Q+N R$ for polynomials of degrees bounded by $e$, also valid after homogenization to degree $e$. This follows by monic division. All multiples belong to $L_d$. Sections 5 and 6 exploit the size forced on $B$.

## 5. Conics

If the homogenized ternary quadratic is singular, any rational zero is singular since the geometrically distinct lines are conjugate and the conic is irreducible over the rationals. A double line would already be reducible over the rationals. Solve the linear gradient equations and verify.

Otherwise the determinant of twice its symmetric coefficient matrix is a nonzero integer. If $C=FQ+NR$, this determinant is divisible by $N$ since a product of two lines has matrix rank at most two. Scaling gives the lower bound $N Z^2\le48B^3$. At $d=4$ we have $s=6,r=9$, and (2)–(4) give
$$
 \det\pi L_4\le
 \begin{cases}
  2^{48}N^2 Z^{16} &\text{unit restriction coefficient},\\
  2^{60}N^3 Z^{12} &\text{zero restriction}.
 \end{cases}
$$
Both are less than $2^{-41}N^{9/2}$ under (1), which suffices in (3).

## 6. Cubics

Here $C$ itself is the primitive first row up to sign. Its content before division is below $N$, so a gcd test either splits the input or allows division by a unit. Thus $C=FQ+NR$ holds. Use homogeneous coordinates $X,Y,T$.

An irreducible rational cubic that splits over the algebraic closure has conjugate components. Every rational point must be on all conjugates and hence singular. On such a branch taking the intersection of $C$ and a nonzero partial derivative suffices. For a uniform algorithm one can always try this intersection, test all rational projective singularities as below, and then try the projected search. No factorization over an extension is needed.

### 6.1. A smooth cubic

Use a ten-by-ten matrix in the ten ternary monomials of degree three. Nine rows are $X_i C_{X_j}$ for all $i,j$ and the last is the determinant of the Hessian of $C$. Write $D(C)$ for the determinant of this matrix. It is nonzero exactly when the projective cubic is smooth in characteristic zero.

Here is the justification. With three arbitrary ternary quadrics in place of the three partials, use their Jacobian determinant for the last row. A common projective zero makes every row vanish there, including the last by Euler's identity. The matrix determinant is homogeneous of degree four in each quadric's coefficients. It is nonzero for the three coordinate squares. The [homogeneous resultant theorem](https://mate.dm.uba.ar/~nbotbol/pdfs/ResultantsM2.pdf#page=2) gives an irreducible equation of precisely these multidegrees for the common-zero locus. Thus the determinant is a nonzero constant times that resultant. Specialize to the partial derivatives and use Euler's identity once more.

For a generic product of a line and a conic, the two intersection points give two independent evaluation vectors in the kernel. All nine-row minors therefore vanish there, and by polynomial identity they vanish on every product. In particular both the constant and linear coefficients in $t$ of $D(FQ+tR)$ vanish. The linear assertion follows by differentiating the determinant using cofactors. The identity has integral coefficients, so
$$
                            N^2\mid D(C).
$$
This gives the whole square even for nonsquarefree $N$.

The column weights in the ten monomials multiply to $Z^{10}$. The nine derivative row factors cancel in pairs and the Hessian contributes $Z^2$. Hence $D(C_H)=Z^{12}D(C)$. Each entry in the first nine rows has magnitude at most $3B$, and any coefficient of the last row is bounded by $6(18B)^3$ by expanding three linear forms. Therefore
$$
         N^2 Z^{12}\le |D(C_H)|
                 \le 10!\,3^9\,6\cdot18^3 B^{12}<2^{52}B^{12}.   \tag{5}
$$

### 6.2. A geometrically irreducible singular cubic

There is just one projective singular point. Two distinct singularities would make their line a component, since a cubic restricted to it would have two double zeros. The singularity is therefore rational by conjugation. Choose a primitive integral vector $s_0$ representing it and take a determinant-one integral matrix with last column $s_0$, by the extended Euclidean algorithm. In the resulting coordinates the cubic is
$$
                      T Q_2(X,Y)+D_3(X,Y)
$$
with binary forms of the displayed degrees. Its binary resultant $J=\operatorname{Res}(Q_2,D_3)$ is nonzero since a common projective root would give a line component.

Write the transformed line as $aT+L$ and its quadratic partner as $cT^2+TM+R_2$. If $\gcd(a,N)$ is proper, a split is already available by computing the unique singularity with rational elimination. Equivalently this exceptional case can be handled by explicitly calculating the singular point on every geometrically irreducible singular branch. To avoid any need to test absolute irreducibility, solve the projective singular equations in the three affine charts and try every rational singular point. A squarefree plane cubic has finitely many singular points. For each primitive representative it suffices to test the given line evaluated on it.

Otherwise $a$ is zero or a unit modulo $N$. The missing $T^3,T^2$ terms give $ac=aM+cL=0$ modulo $N$. When $a$ is a unit, $c=M=0$ and the two forms reduce to $aR_2,LR_2$. When $a=0$ the two reduce to $LM,LR_2$. In each case the resultant vanishes modulo $N$ by the integral polynomial identities for forms with a common factor. Thus $N\mid J$ unless the split has already occurred.

For the size bound, changing the first two columns while keeping determinant one and the last column fixed leaves $J$ unchanged. The binary variables undergo a determinant-one transformation and the cubic part can acquire a linear multiple of the quadratic. Both preserve the binary resultant, directly by its root product formula. We can thus estimate using convenient real columns.

Let $D=\operatorname{diag}(H_1,H_2,1)$, $\nu=\|D^{-1}s_0\|\ge1/\max(H_1,H_2)$. In scaled coordinates choose the first two columns perpendicular to $D^{-1}s_0$ and each other, of length $(Z\nu)^{-1/2}$, oriented so the three columns have determinant $1/Z$. Applying $D$ gives the required real determinant-one matrix. Equivalently substitute the scaled columns into $C_H$. The coefficients of $Q_2$ and $D_3$ then have magnitudes at most $2^9 B/Z$ and $2^9 B/(Z\nu)^{3/2}$ respectively. Indeed each of ten cubic monomials expands into at most 27 ordered terms. A term containing $T$ once has two factors of length at most $(Z\nu)^{-1/2}$ and one of length $\nu$.

The five-row Sylvester determinant uses three quadratic and two cubic rows, so with $h=\min(H_1,H_2)$,
$$
        N\le |J|\le \frac{5!\,2^{45} B^5}{Z^6\nu^3}
                     \le\frac{2^{52} B^5}{Z^3 h^3}.              \tag{6}
$$
This covers a singularity at infinity as well as a finite one.

## 7. Closing the estimates

For cubics take $d=6$. Now $s=10,r=18,n_d=28$. Equations (2) and (4) give
$$
             \det\pi L_6\le 2^{120}N^7 Z^{46}/B^{10}.
$$
In the smooth case (5) bounds this by $2^{164}N^{16/3} Z^{36}$. In the geometrically irreducible singular case (6) bounds it by $2^{224}N^5 Z^{40}/h^6$. Under (1) each is at most $2^{-130}N^9$. This suffices since $\sqrt{28}\,2^{17/4-130/18}<1/\sqrt2$. Thus a nonzero projected row gives the required isolated intersection. Geometrically reducible branches were covered by their singular points.

For $Z\le b^K N^{1/10}$ divide the longer coordinate interval into $O(2^{12} b^K)$ parts, taking singletons if necessary. A translated integer radius at most $H_{\max}/(2^9 b^K)$ suffices when the parts have more than one point. This can be achieved by using consecutive blocks of at most twice the floor of that bound plus one. When it is below one the entire long coordinate range has polynomial size. A fixed variable leaves the univariate case. This proves the claimed subdivision and handles endpoints without changing the exponent.

## 8. Consequence for the original coefficient test

Under the equal-width distinct odd semiprime assumption of [note 150](150-cofactor-boxes.md), replace every occurrence of $N^{1/19}$ in its sparsity promise and its slice threshold by $N^{1/10}$. Use tenth powers for the size comparison. The three-direction exclusion still holds because $1/10<1/4$. Every retained slice has product of bounds at most $2^{20}M$, and (1) with subdivision handles all slices of rank at most two under the enlarged promise. The answer therefore follows in polynomial time whenever
$$
                        M\le b^K N^{1/10}.
$$
This is an input-only decision with possible abstention outside its guarantee. The [dense comparison in section 7 of note 150](150-cofactor-boxes.md) still has $M\ge 2^w/32$ and escapes this promise for large $w$. The result does not furnish a universal classical polynomial-time algorithm.

## 9. Experiments and distinctions

* [Twenty-two affine forms](projected-boxes.csv) generated by the two procedures of note 148 met (1) and missed the prior quartic inequality. The first cubic had the required norm on all 22. In every case the first two ordinary cubic rows were coprime and their intersection gave a verified divisor. The largest inputs had 1,536 bits, with exponents 70 and 74 for the two radii. These systems were constructed with information about a hidden divisor.
* [Eight shared curves](projected-curves.csv) were deliberately generated with an integer point and a modular line component at every prime of $N$. Four were smooth and four had a rational singularity. All were primitive irreducible cubics with a strict scaled norm certificate. Each smooth determinant was divisible by $N^2$. Each singular binary resultant was nonzero and divisible by $N$. The degree-six projection, keeping the integer lift, returned a coprime relation with a verified projection norm in every case. All eight intersections recovered the designated divisor. The preselected curves test the difficult branch separately. They were not asserted to be first rows produced by an unconditioned run.
* The [cofactor count comparison](projected-screen.csv) used 13,357 same-width prime pairs at widths 4 through 11. Of 1,803,910 queries mixed under note 146, 6,798 had $M^{19}\le N$. Another 5,549 had $M^{19}>N$ and $M^{10}\le N$. Direct divisibility in this latter group gave 5,051 yes and 498 no, all agreeing with base-prime carries. These occurred on 1,483 products. In 102 queries the outermost surviving candidates were more than $N^{1/4}$ apart. The old and new counts compare the bare exponents at $K=0$. They measure neither exclusive coverage over all other tests nor running time. In particular polynomial factors and the constants of the other interval tests can absorb very small examples. The census enumerated the small lists and did not benchmark the full covering routine.

The [replay guide](REPLAY.md) gives the generation and verification details. The cubic determinant argument replaces a preliminary approach using general irreducibility equations. The [Ruppert bounds reviewed by Busé, Chèze and Najib](https://arxiv.org/pdf/0906.2925#page=3) motivate that approach. Separating the smooth and singular cases here yields the needed powers and coordinate weights directly.

## 10. Returning to the dense comparison

The broad band $3/8<N/X^2<2/5$ in [note 150](150-cofactor-boxes.md) has $M$ of order $X=2^w$. We can still search around the threshold using two separated blocks of unknown bits. Put
$$
  A=\lfloor 2X/3\rfloor,\quad s=\lfloor3w/5\rfloor,\quad
  d=\lfloor(b-91)/20\rfloor,\quad F(U,V)=A+2^s U+V.
$$
Use sufficiently large $b$ that $d\ge0$. When the larger prime has this form with $|U|,|V|\le2^d$, (1) applies since $2^{90+20d}\le2^{b-1}\le N$. The algorithm receives no marked digits. The parameters are fixed functions of $N$. The representation is a promise that can fail. A successful split decides whether $3q<2X$. At large enough $w$ it also decides every other legal index pair on that product. Other positions and bounds can be tried in polynomial batches.

The [dense-band experiment](threshold-blocks.csv) used the same short search on 28 constructed inputs satisfying the representation and 14 controls without that design. Every larger factor lay more than $N^{1/4}$ away from $A$. None of the tested bounds met the older quartic inequality. Using the first two cubic rows alone recovered all 28 constructed pairs, evenly divided between opposite answers. It recovered none of the 14 controls. These are generated tests. They show the search extending beyond a contiguous threshold interval while retaining a strong dependence on the specified binary structure. A failed short search gives no negative certificate.
