# Exact finite line tests for the Gaussian coefficient field

**Graviterra · Gaussian flags · Written proof**

Let $B\subseteq\mathbb Q_2$ be the ordinary coefficient field of the seven-reading diagram. The [translated-pivot theorem](COEFFICIENT-CUTS.md) gives a finite rational construction of a positive-rank subgraph of every scalar in $B$, at a fixed regular shape. We strengthen this to an exact finite calculation. At each depth the output of the test is a submodule of $(\mathbb Z/2^{2N})^2$. A single primitive solution on the smaller shape suffices. There are no rank estimates to evaluate in the test.

**Theorem.** The successful templates below produce exactly $B\cap\mathbb Z_2$. Their output slopes automatically stabilize to all $2N$ digits read at each sufficiently large $N$. No input scalar, prescribed digit sequence, or compatibility check between consecutive depths is required. Thus $B=\mathbb Q$ if and only if every successful template gives an eventually periodic binary expansion. Success requires the finite tests to pass at every sufficiently large depth. We do not give a stopping rule for that eventual condition.

## 1. The finite calculation

A template consists of a finite homogeneous linear system on tuple slots, with fixed integer coefficients and two designated output slots $x,y$. Each auxiliary or output slot is unrestricted or subject to a fixed centered upper weighted cut with rational weights and threshold. The frame and its integral lift are fixed per occurrence. As usual all rational finite constructions admit such presentations using extra witnesses and clearing denominators. Use the [polynomial model](COEFFICIENTS.md#1-the-test-at-a-fixed-shape) on
$$
  V_{j,L,a}=
  \left((\mathbb Z/2^j)[X_1,X_2,X_3,Y_1,Y_2,Y_3]/
                  \left(\sum_i X_iY_i\right)\right)_{\lfloor aL\rfloor,\lfloor aL\rfloor}.
$$
Scores use weights $w_i/L$ and $-w_i/L$ in the chosen frame. Remove constant cuts in advance. Write $W=\max |w_i|$ over all occurrences, or zero if there are none.

Choose rational $0<\epsilon<1/4$ and $\tau>2\epsilon W$. The outer system uses shape $a=1-\epsilon$ and the indicated thresholds. The inner system uses $a=1-2\epsilon$ and increases each threshold by $\tau$.

At each $N$ use both sizes
$$
          L=L_N,\ 2L_N,\qquad  L_N=2^{\lceil\log_2 N^2\rceil}.
$$
Do the following at **depth $4N$**, in both systems. If $F$ denotes the submodule of possible output pairs, form
$$
          R=\operatorname{red}_{2N}
                \{(u,v):(2^N u,2^N v)\in F\}.                      \tag{1}
$$
The witnesses in $F$ are unrestricted by the output division. For each normal monomial coordinate $i$ take the paired projection $(u_i,v_i)$ of $R$ and sum these projected submodules in $(\mathbb Z/2^{2N})^2$. Call the result $J$. Use the normal basis omitting monomials divisible by $X_1Y_1$. In fact $J$ is independent of the chosen common basis.

The test passes at $N$ exactly when the following two conditions hold.

1. At both sizes the outer $J$ is the graph of the **same** scalar $\lambda_N$ on the full ring $\mathbb Z/2^{2N}$. This is an elementary two-coordinate module test. One can take a pair with first coordinate a unit, divide the second by the first, then check every generator against that slope.
2. At each size the inner $R$ has a vector with at least one unit first-coordinate entry.

A template is successful if it passes for all sufficiently large $N$.

## 2. Uniform divisibility from vanishing rank

The depth comparisons of [the translated-pivot theorem](COEFFICIENT-CUTS.md#1-local-setting-and-reductions-in-depth) apply to our fixed presentations, including a fixed extra arithmetic coefficient. In particular, for $j=N,2N,3N$ one has
$$
               \frac{\ell(\operatorname{red}_{j}F)}{j d}
                        \longrightarrow r(F),                      \tag{2}
$$
where $\ell$ is binary length and $d$ the free unary dimension at the given size. These are ordinary limits, since the dyadic comparison and the elementary-divisor proof work for each fixed positive shape. The reduction formula applies to actual output modules. Moreover
$$
              \ell(R)=\ell(\operatorname{red}_{3N}F)
                                -\ell(\operatorname{red}_N F).
$$
Indeed the kernel of reduction between these latter modules is exactly $2^N R$, viewed in the depth-$3N$ coordinates. Thus $R$ has normalized rank approaching $r(F)$. It contains $\operatorname{red}_{2N}F$, so (2) also gives vanishing normalized distance between the two.

We will use the same comparison at fixed sizes $\gamma L$ in the score scale, in particular for the two shapes in Section 1. Consider a smaller shape and a larger one separated by $\epsilon$ in both gaps, with thresholds of the smaller system exceeding those of the larger by $\tau$. Write $h$ for the integer increase in each degree. For any $0\le s_i\le\lfloor h/2\rfloor$ multiply all witnesses by
$$
                 X_1^{h-s_1-s_2}X_2^{s_1}X_3^{s_2}
                                   Y_2^{s_3}Y_3^{h-s_3}.          \tag{3}
$$
In every frame this multiplier changes scores by at most $2hW/L<\tau$ for large sizes. Hence it carries solutions into the larger system and also carries the corresponding pairs (1) into the larger readout. On the split chart $X=(1,t_1,t_2)$, $Y=(-t_2-t_1t_3,t_3,1)$ it is just multiplication by $t^s$.

Fix $c\in\mathbb Z_2$. If the larger system has its output contained in $G_c$ in limiting rank, then **every** solution of the smaller system at depth $4N$ satisfies
$$
                             y-cx\in 2^{3N}V                       \tag{4}
$$
for all sufficiently large $N$, at both sizes. Indeed if a single error polynomial on the chart has content valuation $v<3N$, all its translates (3) occur in the larger error module. After dividing by $2^v$ they are independent modulo two since multiplication by a nonzero polynomial in a polynomial domain is injective. The normal chart inclusion is split and there are order $L^3$ independent translates. A unit minor before restoring the common factor gives binary length at least $N(\lfloor h/2\rfloor+1)^3$ in the larger error module, contrary to its zero limiting rank. This proves (4). In particular **every** smaller pair (1) satisfies $v=cu$ exactly modulo $2^{2N}$, where $v$ now denotes the second coordinate.

## 3. Every generated scalar passes

Take $c\in B\cap\mathbb Z_2$. By [finite subgraphs at a regular shape](COEFFICIENT-CUTS.md#4-exact-finite-subgraphs-at-every-regular-shape) at equal shape one there is a finite rational construction of positive rank contained in $G_c$. Use a fixed system presentation. We can take rational centered weights and thresholds by approximating every nonconstant test from inside with an arbitrarily small loss. Indeed on fixed bounded shape all normalized scores change uniformly little when the weights change little, and the score strips have vanishing mass with their width.

Choose $\tau>0$ rational sufficiently small that increasing the thresholds by $2\tau$ leaves positive rank at shape one. Then choose $\epsilon$ rational sufficiently small that $2\epsilon W<\tau$ and the same tightened construction has positive rank at shape $1-2\epsilon$ by continuity. Use thresholds increased by $\tau$ as the indicated outer thresholds of the template. The original system, the outer system and the inner system now form two successive smaller-to-larger comparisons of Section 2.

By (4) the outer readout (1) satisfies the exact slope $c$ at both sizes. The inner output has positive limiting rank, so (2) gives an inner output pair with some coefficient of valuation $v<N$ at depth $4N$, for all large $N$. Choose $v$ minimal over the coordinates of the pair. Multiply all witnesses by $2^{N-v}$ and use (1). This produces a primitive pair. Its first component must be primitive since its image under (3) has slope $c$ in the outer readout and (3) preserves primitivity on the chart. Thus the inner test passes. The same image gives a unit first-coordinate entry for the outer system. Consequently the outer $J$ is exactly the graph of $c\bmod 2^{2N}$ at both sizes.

## 4. A successful test supplies its own scalar

First show approximate coherence. For consecutive depths $N,N+1$, the two size lists overlap for large $N$ since $L_{N+1}/L_N$ equals one or two. At a common size take a primitive inner pair at $N+1$ with its witnesses. Multiply by any one monomial (3) to reach the outer shape. Reduce the witnesses to depth $4N$. All the cuts are unchanged at this size and the witnesses remain valid. Because the factor on output coordinates was $2^{N+1}$, the resulting pair in the outer readout at $N$ is **twice** the transported pair. At depth $N+1$ the transported pair itself has slope $\lambda_{N+1}$. Its first component is primitive, so
$$
                      \lambda_{N+1}\equiv\lambda_N
                                             \pmod{2^{2N-1}} .
$$
This gives a unique $c\in\mathbb Z_2$ with $c\equiv\lambda_N\bmod 2^{2N-1}$ for all large $N$.

The outer system has positive limiting rank. In fact transport one primitive inner pair at each size by **all** monomials (3). Their first components in the outer readout are independent modulo two by the same chart argument. Hence $\ell(R)\ge 2N(\lfloor h/2\rfloor+1)^3$ in the outer system, and (2) proves the assertion.

The outer system also lies in $G_c$ in limiting rank. Indeed each output reduces to a pair in (1), so the error $y-cx$ vanishes modulo $2^{2N-1}$ and in particular modulo $2^N$ at large depths. Apply (2) to the error module itself. The outer system is thus a positive-rank finite subgraph at a fixed regular shape, which forces $c\in B$ by [the strict witness criterion](GAP.md).

Finally apply (4) to the outer system, now known to lie in $G_c$, and its smaller inner system. Every inner pair (1) has slope $c$ modulo the full $2^{2N}$. Transport a primitive such pair into the outer readout and compare with $\lambda_N$. This gives the promised **exact** stabilization $\lambda_N=c\bmod 2^{2N}$ at every sufficiently large $N$.

An integral $2$-adic number is rational if and only if its binary digits are eventually periodic. One direction follows by geometric summation. For $a/b$ with $b$ odd, reading the next bit replaces $a$ by $(a-bd)/2$ for the unique $d\in\{0,1\}$ making it integral. These numerators stay in a bounded integer interval and the recursion is deterministic. Multiplying by a power of two reduces the general field question to integral elements. This proves the theorem. $\square$

## 5. Only cubic unary size is needed for existence

For every $c\in B\cap\mathbb Z_2$ there is a successful template and a fixed integer $C\ge1$ such that the tests of that template also pass with the same slope on **every dyadic size $L\ge CN$** at every sufficiently large $N$. Indeed choose the three nested systems in Section 3. The assertions there hold along every sequence $N\to\infty$, $L/N\to\infty$ through dyadic sizes, by the uniform geometric-series bound for doubling at fixed shape. If no such $C$ existed, choosing successive counterexamples with $N\ge j$ and $L/N\ge j$ would contradict that assertion. This is an existence claim for $C$.

Equivalently one may include $C$ in the finite template, perform the tests using $L_N=2^{\lceil\log_2(CN)\rceil}$ and $2L_N$, and require them also at all their dyadic enlargements. To retain a test with only **two** sizes per depth, keep the original success definition and use the new smaller two sizes just for computing the digits of a known member. In the latter computation a unary array has $O_c(N^3)$ coefficients, each stored at depth $4N$. The integer matrices have fixed arities on the slots. This size conclusion concerns the presentation and does not assert a cubic running time.

For any successful template a simple height criterion also follows. If at every sufficiently large $N$ the outer line contains a primitive pair with integer representatives of absolute value at most $2^N/3$, its scalar is rational. Indeed choose one such pair at each depth. Consecutive determinants are multiples of $2^{2N}$ and have absolute value at most $4\cdot 2^{2N}/9$. Thus all the pairs lie on a single rational line. Their first coordinates are odd, so that slope agrees with $c$ to every precision. Conversely a rational slope gives bounded primitive representatives. For an irrational all primitive output pairs must fail the indicated height bound at infinitely many depths. This is the two-coordinate version of the [digit obstruction](CARRIES.md).

## 6. A two-size criterion with cubic unary arrays

One can make the preceding size improvement bidirectional. Include a fixed integer $C$ in the template. Write $m$ for the number of slots of the finite presentation, including all witnesses and outputs. Take
$$
                 A=10^6m,\qquad \kappa=(\epsilon/8)^3,\qquad
                           C>128A/\kappa .
$$
Use just $L_N=2^{\lceil\log_2(CN)\rceil}$ and $2L_N$ in Section 1. Read the first **$N$ digits** of $\lambda_N$ while still performing the check modulo $2^{2N}$. The successful templates for this variant still give exactly $B\cap\mathbb Z_2$. By Section 5 every member has a template, increasing $C$ as needed. We prove the converse.

For any fixed kernel of linear equations on these same outer variable domains, including any extra integral coefficient equations, let $k_{j,L}$ be its normalized length at depth $j$ and $k$ its ordinary limiting rank. We use
$$
                    |k_{j,L}-k|\le A j/L+o_{j\to\infty}(1)
                     \qquad (L\ge4j,\ L\text{ dyadic}).           \tag{5}
$$
The vanishing term may depend on the equations. Here is a bound for the constant, to specify the finite template condition. Use the [degree doubling injection](DEPTH.md#1-dyadic-degrees-and-ordinary-limits) with $p=\lfloor(1-\epsilon)L\rfloor$ from eight copies into the auxiliary bidegree $(2p+2j+2,2p+1)$. Compare with the bidegree at $2L$ in that same auxiliary space. Both missing dimension fractions are at most $300j/L$ by the dimension formula, since $2p\ge L$ and both auxiliary degrees are at most $3L$ for large $L$.

For an individual nonconstant cut let $W'$ be the maximum absolute weight in its centered frame. The score displacement is at most $20W'j/L$. Indeed each primed variable differs from its square by an even numerator of degree at most four over a squared coordinate, so each of at most $j-1$ errors costs at most $8W'$ before score division by $2L$. The clearing multiplier and three padding factors cost at most $(2j+3)W'$, and ordinary monomial padding is within the same bound. In the auxiliary target the score strip of that width on either side of the threshold has relative size below $6000j/L$. To see this, split the normal basis in an adapted frame by whether $Y_1=0$ or $X_1=0$ in the exponent list. In the first triangle at least one of the two coefficients $w_2-w_1,w_3-w_1$ has absolute value at least $W'/2$, by centering. Use the opposite coefficients in the other triangle. After fixing the other two free indices, there are at most $160j+1$ choices in the strip. There are two triangles and at most $(3L+1)^2$ choices of the remaining indices on each, and the auxiliary dimension is at least $L^3$.

Each embedded cut lies in the enlarged target cut, and the image of its coordinate complement lies in the correspondingly enlarged opposite cut. Hence the distance to the auxiliary target cut is bounded by the missing dimension plus twice the strip size, as one sees by projecting to the strict sides of the strip. Intersecting the product of the $m$ domains with the fixed kernel of the coefficient equations costs at most the sum of these distances. This commutes with the two injections by injectivity. Adjusting the normalizations costs at most $300mj/L$ for each injection. In particular a doubling costs less than $10^5mj/L$. Dyadic summation and then the ordinary depth limit give (5) with room to spare.

The overlap and primitive-pair arguments in Section 4 still apply. Thus a successful template yields $c\equiv\lambda_N\bmod 2^{2N-1}$ for all large $N$. The number of translations in (3), divided by the outer dimension $d$, is at least $\kappa$ for large $L$, since $h\ge\epsilon L-1$ and $d\le(L+1)^3$. Consequently the outer output module $F$ at depth $4N$ has length at least $2N\kappa d$ by (1) and the independent primitive outputs. Express its rank as a difference of two kernel ranks, appending the zero output equations in the second. Formula (5) yields
$$
                             r(F)\ge \kappa/2-8A/C .
$$

Let $K_j$ denote the full outer solution kernel at depth $j$ with this same $L$, and $E_j$ its scalar error image under $y-cx$. The reduction of $K_{4N}$ to depth $N$ has zero error by the exact outer test. The length missing from $K_N$ after this reduction, divided by $Nd$, is
$$
                        k_{N,L}-4k_{4N,L}+3k_{3N,L}
                                  \le 26A/C+o(1)
$$
by the reduction identity and (5). This bounds the normalized length of $E_N$. Another difference of two kernel ranks gives $r(E)\le28A/C$. By the choice of $C$, $r(F)>2r(E)$. Since $r(F\cap G_c)=r(F)-r(E)$, the strict witness criterion gives $c\in B$. This proves the variant. The full extra precision is used for the check, and the first $N$ digits suffice for the resulting coherent scalar.
