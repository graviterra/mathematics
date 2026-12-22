# A one-variable formulation with two periodic changes of coordinates

**Graviterra · Gaussian flags · Written proof**

Use the raw transfer matrices of [the linked-word theorem](LINKED.md) and the common scalar field $B\subseteq\mathbb Q_2$. This note gives an exact one-variable version of the remaining coefficient question. It identifies the operations needed to keep the original three coordinates distinguishable after encoding them in the coefficients of one polynomial. All variables, matrices and powers in the final test are explicit.

Use $M=L^3$ at depth $N$. On polynomials in one variable $s$ of degree below $M$, define two diagonal involutions by
$$
  Q_y s^a=(-1)^{\lfloor a/L\rfloor}s^a,\qquad
  Q_z s^a=(-1)^{\lfloor a/L^2\rfloor}s^a.
$$
Thus on writing $a=i+Lj+L^2 k$ with $0\le i,j,k<L$, their signs are $(-1)^j,(-1)^k$ since $L$ is even. Put $Q_{b,c}=Q_y^b Q_z^c$ for $b,c\in\{0,1\}$.

For a Laurent polynomial $p(s)$ let $[p]_r$ multiply by $p$, take the output interval of exponents $[rM,(r+1)M)$ and shift it back by $rM$. Use the following fixed matrices with $f$ ranging over the fourteen factors of [the transfer model](TRANSFERS.md) and $\alpha,\beta,r\in\{0,1\}$:
$$
 \boxed{
  Q_{b,c}
     \left[\left(s^{-\alpha-L\beta}
                     f(s,(-1)^b s^L,(-1)^c s^{L^2})\right)^L\right]_r
  Q_{b,c} .}                                                       \tag{1}
$$
Normalize a single interval to one. Two equivalent size choices are available.

**Theorem.** Choose $L=4^{\lceil\log_4 N^2\rceil}$ or $L=4^N$. Then $B=\mathbb Q$ if and only if all fixed noncommuting rational polynomial matrices in (1), with one extra arithmetic scalar, satisfy rational generic specialization at transcendental scalars and normalized rational companion substitution at algebraic scalars. All these ranks exist, agree between the two sizes and satisfy the corresponding rules over $B$. For a **single** fixed $(b,c)$ the rational rules always hold. Thus any witness in (1) uses at least two choices.

At the larger size all the signs **inside** $f$ can be dropped and one may equivalently take the two diagonal involutions as separate generators alongside just
$$
            \left[\left(s^{-\alpha-L\beta} f(s,s^L,s^{L^2})\right)^L\right]_r .
$$
Hence the remaining obstruction can be confined to adjoining two rational diagonal involutions to a family already satisfying all rational scalar laws. Sections 1 through 7 use the smaller size, and Section 8 proves the claims at the larger size.

## 1. Adding the ordinary coordinate shifts changes no scalar law

Identify the three-variable cube with the interval by
$$
                       x^i y^j z^k\longleftrightarrow s^{i+Lj+L^2k}.
$$
On the cube denote the three ordinary truncated multiplications by $X_1,X_2,X_3$. One may also use cyclic shifts, since they differ only on a face of relative size $1/L$. We show that the extension rules over $B$ hold for any fixed polynomial matrices in the raw letters and the $X_i^{\pm1}$, with negative powers interpreted as inverse cyclic shifts. All commutations of coordinate shifts with raw letters are valid up to vanishing rank by the face estimate of [Section 4](LINKED.md#4-passing-from-translation-symbols-to-operators).

Use the weights of the linked-word theorem enlarged to $H\times\mathbb Z^3$, assigning $(h,0)$ to a raw word of weight $h$ and $(1,\alpha)$ to $X^\alpha$. Choose finite families of invertible words for any finite list of these weights up to common translation just as before, using cyclic shifts. Every quotient of equal weight in the enlarged grading agrees up to negligible rank with an old quotient, by commuting the shifts to the same side and cancelling. What needs proof is the independence bound (3) of that theorem for the enlarged grading. We give a characteristic-zero differential argument valid at the present polynomial sizes.

Let $\partial_q$ act by ordinary partial differentiation on the cube. For a raw word $W$ of weight $h$ and for an ordinary shift one has
$$
   [\partial_q,W]=L\,(\partial_q h/h)(X) W,\qquad
   [\partial_q,X_i]=\delta_{qi}I                                   \tag{2}
$$
up to negligible rank. Rational symbols with primitive denominators are interpreted as in the linked-word theorem. To verify (2), differentiate $f^L u$ and multiply by $f$ to clear the denominator. Extract its nodes. On node $\eta$ differentiation contributes the ordinary derivative of the coefficient and $L\eta_q X_q^{-1}$ times that coefficient, with only the bottom faces omitted. The polynomial multipliers $f,\partial_q f$ cost only the top faces. Cancelling $f(X)$ proves the formula on a letter, and the product rule gives it on words. The shift formula has the same face proof, including cyclic shifts. Thus equal-weight quotients and all their arithmetic linear combinations commute with the derivatives up to negligible rank.

For a finite list $Z_i$ of distinct enlarged weights $(h_i,\alpha_i)$, $1\le i\le k$, put
$$
                  g_i(t)=h_i(t)^L t^{\alpha_i}.
$$
We may arrange $\alpha_i\ge0$ by common translation. The $g_i$ are linearly independent over $\mathbb Q$ for all sufficiently large $L$. Here is a direct argument. Substitute
$$
                     t=(u,u^D,u^{D^2})
$$
with a sufficiently large **fixed** integer $D$. After clearing all the fixed denominators of the $h_i$, distinct factors and their relevant products stay distinct modulo two by separate exponent encoding, and the shifts become distinct powers of $u$ within each repeated group. Thus after grouping equal $h_i$ a proposed dependence is a relation among distinct fixed polynomial bases raised to $L$, with coefficients of bounded degree in $u$. The [uniform content lemma](TEICH.md#1-a-uniform-content-bound) rules this out as $L\to\infty$. This also proves independence over $\mathbb Q$ before substitution.

We give details of the differential matrix step. List multi-indices $\gamma$ by increasing total degree and then lexicographically. Over $\mathbb Q(t)$ form the column vectors
$$
                    v_\gamma=
                    \left(\frac{\partial^\gamma g_i}{g_i}\right)_i .
$$
Their span has dimension $k$. Indeed, before division by $g_i$, if the span of all derivative columns is proper then it is stable under each derivative. Its unique normalized basis with pivot coordinates forming an identity matrix must be constant, since derivatives vanish on the pivots and still belong to the span. This would give a rational linear relation on the $g_i$. Also all $k$ pivots occur by order $k-1$, since equality of the spans at successive total orders implies derivative stability. Each $v_\gamma$ through this order has entries in $\mathbb Q(t)[L]$ by the product rule. Hence the greedy pivot indices $\gamma_1,\ldots,\gamma_k$ are eventually fixed, by checking finitely many rational-function minors polynomial in $L$.

Consider the operator matrix $(\partial^{\gamma_j} Z_i)_{i,j}$, where multiplication means composition. By (2) and the product rule, after factoring $Z_i$ on the left its column $j$ is
$$
          \sum_{\gamma\le\gamma_j}
            \binom{\gamma_j}{\gamma}v_\gamma(X)
                              \partial^{\gamma_j-\gamma}.
$$
All columns below the leading term here are combinations of earlier pivots. This follows by the greedy order, with coefficients over $\mathbb Q(t,L)$. Thus the displayed matrix without the $Z_i$ factors is the product of the pivot matrix and an upper triangular operator matrix with identity diagonal.

For precision about denominators, the product-rule entries originally have only fixed primitive polynomial denominators and fixed scalar denominators. Any further nonzero rational-function minor polynomial in $L$ has, after clearing these, a numerator of fixed degree and valuation $O(\log L)=o(N)$. Indeed one fixed nonzero coefficient polynomial in $L$ suffices and its absolute value grows at most polynomially. Consequently all nonzero such minors have full limiting image rank by the face estimate. For triangular elimination at finite depth, remove the invertible row factors and multiply the entire matrix on the left by the adjugate of the pivot matrix. In column $j$ the leading term $v_{\gamma_j}$ now contributes exactly the determinant times the $j$-th standard column. Every lower-order column has zero entries at and below row $j$ by the corresponding vanishing minors. These identities use only fixed primitive denominators after scalar clearing and involve no inversion of a growing scalar. Hence the result is upper triangular modulo negligible rank, with a full-rank determinant on every diagonal block. Its kernel has vanishing rank by successive projection from the last block. The original matrix therefore has full limiting image rank as well.

The proof of [independence](LINKED.md#5-completing-the-independence-estimate) now applies using these derivatives in place of translations. The only requirement on each derivative is preservation of the tested image or kernel up to negligible rank, which follows from commutation. Formula (5) there applies to the enlarged grading. Each fixed block matrix of equal-weight quotients has the old scalar-extension laws, and its limiting rank exists by cancelling the shifts and using [the dyadic comparison](LINKED.md#6-uniform-comparison-of-dyadic-sizes). The increasing-box limit proves both existence and the asserted extension laws for all raw matrices with shifts.

## 2. Undoing the periodic changes of coordinates

Write $Y=X_2$, $Z=X_3$. Under the encoding, ordinary translation of univariate exponents by $L$ or $L^2$ agrees up to negligible rank with $Y$ or $Z$ respectively. Indeed the only discrepancies are on digit overflow faces. Bounded signed powers have the same property. When extracting a univariate interval, a displacement of $O(L^2)$ can move only a strip of $O(L^2)$ coordinates across its ends.

Conjugation by $Q=Q_{b,c}$ gives $QYQ=(-1)^bY$ and $QZQ=(-1)^cZ$ up to negligible rank. In a three-variable transfer with $y,z$ replaced by $(-1)^b y,(-1)^c z$, the node coefficient at $(u,v,r)$ is exactly $Q T_{f,(u,v,r),L}Q$, by expanding each monomial of the multiplier and using even $L$. After encoding, this node contributes to interval $r$ with displacement $(u-\alpha)L+(v-\beta)L^2$ in (1). All other third indices cost only the end strips in that interval. Thus (1) agrees up to negligible rank with
$$
     \sum_{u,v\in\{0,1\}}
       (-1)^{b(u-\alpha)+c(v-\beta)}
                          Y^{u-\alpha} Z^{v-\beta} T_{f,(u,v,r),L}. \tag{3}
$$
Section 1 gives existence and the extension laws over $B$ for the entire family, including all mixtures of conjugations.

Conversely average (3) over the four choices of $b,c$. Exactly the summand $u=\alpha,v=\beta$ remains. Its shift exponents vanish and the result is the original raw letter. Division by four is legitimate after fixed scalar clearing, or one can work with the sum and multiply the rest of a polynomial test by corresponding fixed powers of four. This recovers every letter by a rational linear construction from (1) up to vanishing rank. The equivalence with $B=\mathbb Q$ follows from [the linked-word theorem](LINKED.md). $\square$

## 3. A single choice of the periodic coordinates obeys the rational rules

**Single-choice theorem.** Fix one $(b,c)$ and use any number of occurrences of (1) and arbitrary linked rational words in them. Every rational generic and rational companion rank test holds.

Conjugate throughout by $Q_{b,c}$. Put $K=\mathbb Q_2$ and
$$
            \xi=(s,(-1)^b s^L,(-1)^c s^{L^2}).
$$
We analyze the univariate letters $[(s^{-\alpha-L\beta}f(\xi))^L]_r$ with no conjugation. The conclusion will follow from the relative-word calculation in Sections 4 and 5. The crucial difference from the three-variable theory is the availability of a uniformly controlled one-variable divisibility calculation even though the set of roots grows.

## 4. Weights and independence on the encoded line

Use the abstract weights $h=f/(x^\alpha y^\beta z^r)$ in the group $H$ of [the linked-word theorem](LINKED.md). The concrete multiplier of a letter on the output interval is
$$
   g_h=s^{-rM}(s^{-\alpha-L\beta}f(\xi))^L
       =h(\xi)^L .
$$
The signs disappear on taking the even power. Thus equal weights give identical normalized multipliers.

First, invertible words up to vanishing rank represent all weights after common translation. The letters for $x,y$ at interval zero with $\alpha=\beta=0$ are shifts by $L,L^2$. They are invertible up to the end strips. For $1+z$ the two exterior letters are triangular with unit diagonal. Their weights give $z$ by division. Every other nonconstant factor apart from $z$ has lowest degree $O(L)$ in $s$ with unit coefficient. Its letter at zero therefore has a unit minor of size $M-O(L^2)$ by triangularity. This gives the required generating list. Choose actual invertible approximations by extending each corresponding unit minor to an isomorphism, changing at most $O(L^2)$ columns or rows. The choice has no effect on limiting ranks.

For distinct weights $h_i$, the Wronskian
$$
          \det\left(\frac{(h_i(\xi)^L)^{(j-1)}}{h_i(\xi)^L}\right)_{i,j}
                                                                        \tag{4}
$$
has valuation $O(\log M)$. To prove this, multiply all the $h_i$ by a common product clearing denominators. This leaves (4) unchanged by the triangular product rule. We now have fixed polynomials $p_i(x,y,z)$ with pairwise distinct nonzero binary reductions. Use the [uniform content bound](TEICH.md#1-a-uniform-content-bound) for these polynomials with constant $C$. It gives a maximal coefficient minor of valuation at most $kC$. Indeed a Smith exponent greater than $C$ would give a primitive linear combination of valuation greater than $C$.

This minor bound survives substitution of $\xi$ after raising to $L$. For clarity, modulo $2^{C+1}$ each $p_i^L$ only has terms with all exponents multiples of $L/2^C$, by binary Frobenius followed by $C$ squarings. Their quotients by $L/2^C$ are bounded independently of $L$. Substitution of $\xi$ therefore sends these distinct positions to distinct positions for large $L$, multiplying each column by a common unit. The primitive-combination bound over $K$ follows by extension of the original Smith calculation and reduction modulo $2^{C+1}$. Apply [the logarithmic Wronskian estimate](WRONSKIAN.md#2-a-logarithmic-wronskian-bound) to the resulting univariate polynomials of degree $O(M)$. Its proof by unit minors and formal translation holds over the unramified ring unchanged. The denominators in (4) are primitive, proving the claim.

In applying the operator argument to (4), all divided logarithmic derivative entries through order $k-1$ are rational functions of degrees $O_k(L^2)$ with primitive denominators. Indeed differentiating a power a fixed number of times leaves only bounded powers of its base in the denominator after removing the power itself. Commutation with truncated multipliers of these degrees costs $O_k(1/L)$ at the ends of the interval. Equation (2) on this line follows by differentiating the univariate expansion, including the logarithmic derivative of the interval shift $s^{-rM}$. Negative exponents in the input multiplier cause no issue by working on Laurent intervals, with the same endpoint errors. There are only a bounded number of intervals.

Thus the proof of Section 1 with ordinary derivatives of orders $0,\ldots,k-1$ uses precisely matrix (4), which has full limiting rank by the adjugate and the estimate just proved. Quotients of equal weight commute with the derivatives. We obtain the same block bounds as [formula (5)](LINKED.md#2-the-independence-estimate-needed-for-linked-words), up to negligible error at each fixed box size. It remains to compare these equal-weight blocks with rational characteristic-zero matrices.

## 5. Separated lifts for equal-weight quotients

For each factor $f(\xi)$ choose an integral polynomial $\widehat f$ of the same degree and reduction obtained by lifting the binary roots with their multiplicities to an unramified extension, lifting zero to zero and using just one lift of each distinct residue for the whole system. Here the term binary roots refers to roots over the algebraic closure of the residue field. The leading and trailing coefficients of each original factor are units, so its degree and its order at zero are preserved. Use a lifted leading scalar to match the reduction. For $x,y,z$ take the displayed monomials exactly. We use a common finite unramified extension at each size, which preserves normalized arithmetic lengths.

In a quotient of equal-weight words these replacements make a negligible change in rank distance. In fact
$$
                           D_f=(\widehat f/f(\xi))^L
$$
modulo $2^N$ has primitive numerator and denominator of degrees $O(NL^2)$ by the binomial expansion with increment divisible by two. As in [the dyadic comparison](LINKED.md#6-uniform-comparison-of-dyadic-sizes), multiplication by this symbol passes through interval extraction and commutes with all letters up to $O(N/L)$ in rank. It is invertible to this accuracy. The factors $D_f$ cancel between words of equal abstract weight, because the monomial generators were left unchanged and all other multiplicities agree. This applies also to the approximate inverses of the supported words. The estimates hold simultaneously for every fixed finite block matrix.

After these replacements the graph of each relative word is obtained by the construction of [Section 1 of the linked-word theorem](LINKED.md#1-the-weights-and-the-old-graphs), now on Laurent intervals. In detail, accumulate the entire product in one component and retain the prescribed interval at each step in another. A power of $s$ takes both outputs to the common final interval, and the two accumulated products coincide. Joining gives the desired graph up to negligible rank since the chosen pivot word is invertible up to negligible rank. All intervals fit in a common interval of length $O(M)$ and may be translated to nonnegative degrees. All the operations are finite constructions from the following unary conditions on vector polynomials.
* A lower bound on the order at one of the chosen roots.
* An upper bound on the degree.

Indeed each initial interval is an order at zero and a degree ceiling. Multiplication by a polynomial transports any such condition by adding its own orders and degree, and requiring divisibility by the whole multiplier. Distinct lifts have unit differences, so this divisibility is exactly the conjunction of the root conditions. Common Laurent shifts are absorbed at zero. The multiplication is injective and thus transports all equations and projections relative to its image. Although the number of roots can grow, the number of distinct polynomial domains and auxiliary coefficient coordinates in this construction is bounded independently of $L$. Each domain has total prescribed finite order $O(M)$ and degree ceiling $O(M)$. The matrices on coefficient slots are fixed over $\mathbb Q$, with any extra fixed arithmetic parameter retained.

## 6. The one-variable estimate with a growing number of places

Here is the needed uniformity statement. In a fixed finite system of constant coefficient equations over $K$, take variable domains as in Section 5, with a total of $p=O(L^2)$ distinct finite places, unit-separated in some unramified extension depending on $L$. Their orders and the degree ceilings have size $O(M)$, and the sum of all prescribed finite orders is $O(M)$. Then the normalized arithmetic kernel and projected ranks differ by $o(1)$ from those of the same equations in ordinary characteristic zero. For the latter one may assign **any distinct rational numbers** to the places.

We spell out the estimates to justify both kinds of uniformity. As in [the one-variable theorem](WRONSKIAN.md), first pass to the fixed coefficient kernel $V$, at a cost $O(M)$ in unnormalized length by clearing fixed Smith denominators. On $V$ there are now finitely many possible underlying flags, independent of the number of places, because only the orderings of a fixed list of coordinate restrictions are used. The integer weights of these flags may vary with $L$. Use the same degree functional
$$
                          d(W)=-\sum_a s_a(W)
$$
with these **actual integer** weights, including infinity. Choose a maximizer among $K$-subspaces of $V$. Its degree is maximal after any field extension in characteristic zero by the [descent argument](SLICES.md). Moreover one can choose the maximizer from a fixed finite list, since all projection dimensions for the finite collection of possible flags have only finitely many profiles. Thus the subspaces, quotients and all fixed lattice comparisons in the proof may be chosen from finite lists as well.

For the nonpositive-degree case tighten the infinity bounds by $c(p+1)$, with $c$ a sufficiently large fixed integer. This costs $O(N(p+1))$ in length. A primitive solution of the tightened problem modulo $2^j$ has $j=O(\log(M+2))$. Here is the uniform part of that assertion. Otherwise perform the Smith-gap argument of [Section 3 of the Wronskian proof](WRONSKIAN.md#3-no-large-family-of-sections-when-all-degrees-are-nonpositive) with maximum degree $O(M)$. The primitive exterior plane of the retained rows can be viewed over the characteristic-zero limit field obtained by quotienting the ultraproduct of the unramified valuation rings by elements of valuation tending to infinity and taking fractions. As in [the slicing proof](SLICES.md), an independent coordinate restriction on this plane has determinant of bounded valuation along the ultrafilter. There are only finitely many possible coordinate subsets. The independence profile of this limiting plane is realized over an algebraic closure of $K$, by the finite vanishing and nonvanishing conditions on minors. Its degree is therefore nonpositive for **each** of the varying weight lists by descent. For every place select an attaining restriction in this one profile. All selected determinant valuations are simultaneously bounded.

The logarithmic Wronskian estimate now gives a nonzero reduced Wronskian whose total order loss at the finite places is at most $p\,r(r-1)/2$ for retained dimension $r$, from the derivative orders. Its degree ceiling at infinity improves by $rc(p+1)$. Counting the distinct reduced roots gives a contradiction once $c$ is fixed sufficiently large. This is the same degree count as for fixed places. Hence the tightened kernel has length $O(M\log(M+2))$ and the original nonpositive-degree kernel has length
$$
                  O\big(N(p+1)+M\log(M+2)\big).
$$
The ordinary characteristic-zero argument needs only distinct places and costs $O(p+1)$ in dimension.

Finally apply the same estimate on the quotient by the maximizing plane and on its dual after clearing the principal parts as in [Section 4 of the one-variable theorem](WRONSKIAN.md#4-duality-and-the-exact-leading-rank). The clearing product has degree $O(M)$ by the sum-of-orders hypothesis. A fixed lattice comparison or restriction costs $O(M)$ bits, since there are $O(M)$ coefficients and all lattice bounds come from finite lists. The maximizing plane therefore gives arithmetic length $N\max_W d(W)$ and ordinary dimension $\max_W d(W)$ up to the stated errors. Dividing by $NM$ and $M$, respectively, proves the required comparison since $p/M=O(1/L)$ and $\log M=o(N)$. The two-kernel formula gives it for projections as well.

## 7. Scalar laws for each separate choice

For a fixed block matrix of Section 4 we can now compute its rank up to $o(1)$ by the ordinary characteristic-zero construction of Section 5 with distinct rational roots. The comparison applies for each fixed scalar and for each fixed regular matrix substitution. In that construction the base coefficients are rational. Thus the finite ordinary companion rule holds exactly, and for transcendental specialization the finite ordinary rank equals the generic rank.

For completeness, generic specialization passes through the comparisons even though the ordinary matrices vary with $L$. A fixed finite construction is a difference of two kernel ranks of pencils after introducing a bounded number of tuple positions. For $m$ distinct rational parameters the sum of the individual deficits from the generic image rank of each ordinary pencil is at most its number of rows, by the vanishing orders of a nonzero maximal minor. The number of rows can be taken $O(M)$ by giving each variable a basis of its domain and recording polynomial identities coefficientwise. The average error in normalized rank is therefore $O(1/m)$ with a constant depending on the fixed construction. Compare first for fixed $m$ and the transcendental parameter, pass to the limit or a common subsequence, then let $m$ grow. This gives the rational generic rule for the block. Finally let the weight boxes grow as in [formula (5)](LINKED.md#2-the-independence-estimate-needed-for-linked-words). The errors of that comparison are uniform in the substituted parameters, proving the single-choice theorem. $\square$

## 8. Two independent signs at the larger size

For $L=4^N$ the signs inside $f$ in (1) can be omitted exactly by the parity identity of [the transfer model](TRANSFERS.md#2-why-the-ranks-exist). Two lifts with equal reduction have identical $L$th powers modulo $2^N$. The interval computation (3) still holds.

There is an independent explanation for the enlarged list including the two involutions separately. Write $q=2^N$, so $L=q^2$. Split each exponent $i,j,k$ into its residue modulo $q$ and the remaining quotient. By repeated parity splitting every raw letter is the identity on the three residue digits tensored with the corresponding letter at cube size $q$. The signs $Q_y,Q_z$ act only on their respective residue digits. Ordinary coordinate shifts by one act by shifts on the corresponding residues, up to rank at most $1/q$ where a carry occurs. All these claims are simultaneous.

Consequently any fixed polynomial matrix in raw letters, ordinary shifts, inverse shifts and the two signs can be approximated by a matrix in raw letters on the quotient digits and fixed rational matrices on the residue digits. Indeed partition each residue interval into consecutive blocks of a fixed even length $d$, discarding an end strip of width less than $d$. Both signs repeat identically on the blocks. Replace the shifts on them by cyclic shifts. The error for the entire fixed polynomial matrix is $O_P(1/d+d/q)$ in normalized rank. The constants are uniform in extra arithmetic coefficients after fixed scalar clearing. For each fixed $d$ the approximant has an ordinary limiting rank and the extension laws over $B$ by [the linked-word theorem](LINKED.md). Letting $d$ increase proves existence and these laws for the enlarged list. The untwisted interval matrices belong to this description by (3) with $b=c=0$. Conversely the list realizes all four conjugations by the two signs, giving the asserted equivalence.

It remains to check that the two size choices give the same ranks on (1), without separate signs. By (3) it suffices to check any fixed polynomial matrix in raw letters and ordinary shifts. Commuting the shifts to one side costs negligible rank. Group a matrix $P$ according to the pair of degrees $(h,\alpha)\in H\times\mathbb Z^3$ of Section 1. For a growing cube $E\subset\mathbb Z^3$ form the block matrix
$$
              R_E=(P_{*,\gamma-\delta})_{\delta,\gamma\in E}
$$
where $P_{*,\beta}$ denotes the raw coefficient of $X^\beta$, with the shift itself removed. At the larger size the limiting rank is
$$
                     \lim_E \frac{r(R_E)}{|E|}.
$$
Indeed this is just the preceding residue-block approximation with the outermost faces discarded, using the reversed order on the block coordinates if needed. At the smaller size apply the estimate of Section 1 on the product boxes $D\times E$, where $D$ grows in $H$. One may use square boxes of input and output indices by adding or deleting a vanishing relative boundary, and remove the invertible row and column factors without changing rank. The resulting matrix is exactly the weight convolution on $D$ for the raw matrix $R_E$. By [the block inequalities](LINKED.md#2-the-independence-estimate-needed-for-linked-words) its rank divided by $|D|$ differs from $r(R_E)$ by at most $C_P|E|$ times the relative boundary of $D$ for the fixed weight support of $P$. This estimate is uniform in $E$, since the arities of $R_E$ grow only by $|E|$. The two prescriptions therefore agree. In particular the single-choice rational rules carry to the larger size. $\square$

**Remaining question.** The separate-coordinate proof works with all the root conditions on one line in a common system of coordinates. The two explicit sign changes between interval extractions are the unresolved interaction.
