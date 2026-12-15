# Synthesizing a shifted block from unshifted inverse tests

## 1. Statement

Let $D=2^d\ge2$ be the number of equal output blocks, let $Q$ be the least power of two at least $D(d+1)$, and put
$$
               H=2Q,\qquad K=Dd,\qquad E=Q+1-D.
$$
Take any power of two $L$ divisible by $H$, any odd $n$, any finite input interval $X$, and any $0\le j<D$. We want the bit
$$
  \#\{x\in X:x\text{ odd},\quad n/x\bmod DL\in[jL,(j+1)L)\}\bmod2.
$$

The available bit is an **unshifted** half test on an interval $Y$,
$$
  \mathcal U(m,Y)=\#\{y\in Y:y\text{ odd},\quad
                 m/y\bmod HL< QL\}\bmod2 .
$$
Denominators are inverted modulo the indicated power of two. An interval may be treated as an interval of integers before reduction. Full periods can be removed in pairs, and a wrap can be split if necessary.

**Theorem.** There is a common binary mask $M_j\subseteq\{0,\ldots,Q\}\times\{0,\ldots,D-1\}$ depending only on $D,j$ such that the desired answer is
$$
 \boxed{\displaystyle
   \bigoplus_{(b,c)\in M_j}
       \mathcal U\left(n-bL,\ X+L(c n^{-1}\bmod H)\right).} \tag{1}
$$
Here $X+w$ translates both endpoints by $w$. Constructing the mask takes polynomial time in $D$. The number of tests is at most $D(Q+1)=O(D^2\log D)$. The identity holds **pointwise** before summing over $x$.

The operation that makes this possible is changing both the numerator and the input. These two changes carry different powers of the same hidden inverse. An interpolation can combine them to realize a prescribed output block for every possible odd inverse simultaneously.

The guarantee is useful when $D$ is polynomial in the bit length and the input and output lengths have the stated relation. The half test still needs an efficient algorithm. Also $D$ can be exponential in the bit length in exact factor searches. Section 6 gives a lower bound for the indicated substitution method.

## 2. The two powers appear together

For one odd $x$ let $a=x^{-1}\bmod H$, and write $n/x\bmod HL=v+Lt$ with $0\le v<L$, $0\le t<H$. The desired condition is $t\equiv j\bmod D$. Since $H\mid L$, the term $L^2$ vanishes modulo $HL$. Thus
$$
 \frac{n-bL}{x+L(c n^{-1}\bmod H)}
          \equiv \frac nx-L(ab+a^2c)\pmod{HL}.
$$
The resulting half test is $[(t-ab-a^2c)\bmod H<Q]$. The choice of $n^{-1}\bmod H$ makes the coefficient of $c$ independent of $n$.

Work over $\mathbb F_2$ and let $Z$ encode the position $t$ modulo $H$. In the cyclic ring $Z^H=1$, put $T=1+Z$, so $T^H=0$. The first-half indicator has generating polynomial
$$
             1+Z+\cdots+Z^{Q-1}=T^{Q-1}.
$$
The desired residue class has polynomial
$$
            Z^j\sum_{i=0}^{H/D-1}Z^{iD}=Z^j T^{H-D}.
$$
Translating the first indicator by $ab+a^2c$ multiplies its polynomial by $Z^{ab+a^2c}$. We therefore need a bivariate polynomial $P_j$ satisfying
$$
 \boxed{\displaystyle
        P_j(Z^a,Z^{a^2})\equiv Z^j T^E\pmod{T^{Q+1}}
                  \qquad(a\text{ odd}).} \tag{2}
$$
The precision is $H-(Q-1)=Q+1$. The exponent is $(H-D)-(Q-1)=Q+1-D$. Both plus ones matter. An initial test with exponent $Q-D$ failed at $D=2$, $j=0$, $a=1$. At those parameters $H=8,Q=4$, and the desired total exponent is 6. Adding 2 to the half indicator's exponent 3 would give only 5.

## 3. Interpolation in a formal variable

Introduce $S=1+X_0$, where $X_0$ is a formal variable unrelated to the input interval. Write $\operatorname{ord}$ for order in $X_0$ and $\operatorname{ord}(0)=+\infty$. For distinct integer exponents $u,v$,
$$
           \operatorname{ord}(S^u-S^v)=2^{\nu_2(u-v)}. \tag{3}
$$
Indeed the difference after removal of a unit is an odd power of $1+X_0^{2^{\nu_2(u-v)}}$ minus 1. Only integer exponents at finite precision are needed below.

For every odd residue $r$ modulo $2D$, represented by $1,3,\ldots,2D-1$, set
$$
         W_r=S^r,\qquad
         u_r=r^{-1}\bmod H,\qquad
         F_r=S^{j u_r}(1+S^{u_r})^E .
$$
Take the interpolation polynomial in $Y$
$$
    P_j(S,Y)=\sum_r F_r
          \prod_{v\ne r}\frac{Y-W_v}{W_r-W_v}. \tag{4}
$$

At first the calculation takes place over the field of Laurent series in $X_0$. In fact every term has coefficients in the power series ring. By (3) each denominator product has order
$$
     \sum_{k=1}^d\frac{D}{2^k}2^k=Dd=K.
$$
For fixed $r$, exactly $D/2^k$ of the other odd nodes differ from $r$ with valuation $k$. Each numerator factor $F_r$ has order $E\ge K$. This is the reason for widening the modulus. It pays the full cost of division before any interpolation terms are added.

## 4. Between the interpolation nodes

A proof at the $D$ nodes would leave out most of the possible inverses. We show that (4) also has the required accuracy between them.

Take an odd representative $a\bmod H$ and let $r=a\bmod 2D$. Define $u_a=a^{-1}\bmod H$ and $F_a$ by the same formula as $F_r$. If $a=r$ the interpolation is exact. Otherwise let $m=2^{\nu_2(a-r)}\ge 2D$. For $v\ne r$ let $m_v=2^{\nu_2(r-v)}\le D$. Denote the Lagrange basis polynomial for node $v$ by $\Lambda_v(Y)$.

All denominator orders equal $K$. In evaluating $\Lambda_v(S^a)$, the numerator acquires the factor of order $m$ from the node $r$, and loses the factor of order $m_v$ that would occur for the node $v$ in the product based at $r$. The other orders stay unchanged. Thus
$$
                \operatorname{ord}\Lambda_v(S^a)=m-m_v\qquad(v\ne r).
$$

For any two distinct odd representatives $p,q\bmod H$, their inverses differ to the same binary order, since inversion multiplies differences by a unit modulo $H$. If $m'=2^{\nu_2(p-q)}$ then
$$
             \operatorname{ord}(F_p-F_q)\ \ge\ E-1+m'. \tag{5}
$$
To see this, the two bases $1+S^{u_p}$ and $1+S^{u_q}$ have order one, and their difference has order $m'$. Factor the difference of $E$th powers. Every term after removing the difference has order at least $E-1$. The difference of the unit prefactors has order at least $m'$, so it also satisfies the stated bound after multiplication by the power.

Since the basis polynomials sum to 1,
$$
 P_j(S,S^a)-F_r=\sum_{v\ne r}(F_v-F_r)\Lambda_v(S^a).
$$
Each summand has order at least $E-1+m_v+m-m_v=E-1+m\ge Q+1$. Equation (5) gives the same bound for $F_a-F_r$. Hence
$$
                P_j(S,S^a)\equiv F_a\pmod{X_0^{Q+1}} .
$$
Finally substitute $S=Z^a$. The order of $X_0=Z^a+1$ in $T$ is one because $a$ is odd. Since $a u_a\equiv1\bmod H$, we obtain (2). This proves the identity for every odd $a$, including the choices that were never nodes.

## 5. Finite implementation

All series can be calculated with finite binary polynomials.

1. For each node form $\prod_{v\ne r}(W_r-W_v)$ and $F_r$ modulo $X_0^{Q+1+K}$. **Keep the $K$ extra positions** before dividing either by $X_0^K$.
2. Invert the resulting denominator unit to precision $Q+1$ by the binary coefficient recurrence. Multiply by the shifted $F_r$ and by $\prod_{v\ne r}(Y-W_v)$ at that same precision.
3. Sum the terms, reduce every coefficient modulo $X_0^{Q+1}$ and replace $X_0$ by $1+S$. Read the nonzero monomials $S^bY^c$ as the pairs in $M_j$.

The degree in $Y$ is at most $D-1$ and that in $S$ is at most $Q$. Arithmetic with these polynomials has cost polynomial in $D$. No table indexed by $L$ is used in the construction. There is a second, direct construction by binary elimination, with one equation for every odd $a<H$ and every $t<H$ and variables indexed by $(b,c)$. The existence proof ensures consistency. The resulting masks need not agree with each other.

## 6. A lower bound on the number of translations

Consider any XOR of tests $[(t-ab-a^2c)\bmod H<Q]$ that equals $[t\equiv j\bmod D]$ for every odd $a\bmod H$ and every $t\bmod H$, where $H=2Q$ and $D\mid Q$. Constants independent of $t$ may also be used. We show that at least
$$
                           \frac{Q}{2\sqrt{2D}}
$$
tests are necessary.

Take the XOR at $t$ and $t-1$. A single test changes exactly when $t\equiv ab+a^2c\bmod Q$. The desired result changes at $t\equiv j,j+1\bmod D$. Choose the odd one of these two residues and call it $w$. For the $Q$ odd choices of $a$ and the $Q/D$ choices of $t\bmod Q$ in this residue we must cover $Q^2/D$ pairs.

Each test covers at most one $t\bmod Q$ per $a$, and requires $ca^2+ba\equiv w\bmod D$. This has at most $\sqrt{2D}$ odd solutions modulo $D$.

* If $b$ is odd, two odd inputs have an output difference equal to their difference times the odd number $b+c(a+a')$. There is at most one odd solution.
* If $b$ is even, $c$ must be odd. Divide by $c$ and complete the square using $(b/2)c^{-1}$. The zero square congruence has at most $\sqrt D$ solutions. For a nonzero square residue of valuation $2v<d$, divide by $2^{2v}$ after writing the root as $2^v$ times an odd number. With $k=d-2v$ remaining bits, the odd square congruence has at most one root at $k=1$, two at $k=2$ and four at $k\ge3$. All these bounds are at most $2^{(k+1)/2}$. There are $2^v$ lifts per root, giving the claim.

There are $H/D$ lifts of each odd solution to modulus $H$. A test therefore covers at most $2Q\sqrt{2/D}$ pairs, proving the claim. In particular even $Q=D$ would require order $\sqrt D$ tests if the identity existed at that precision.

This bound concerns a pointwise XOR before summation. It does not cover a method exploiting cancellations across different $x$, a nonlinear evaluation, or an efficient way to sum a compressed family of tests without evaluating them separately.

## 7. What the construction resolves

For $D=16$ and $L\ge256$ a power of two, all the cells of the sixteenth grid can now be expressed using just ordinary parities for unshifted inverse halves, for every odd target. All output blocks share the same family of shifted inputs and numerators. In particular this addresses the two classes for which the moving-line argument alone left more than one unknown. For smaller $L$ in this fixed grid there are only boundedly many candidates.

For fixed $D$ the construction is independent of the number of bits in $L$. For growing $D$ there are two costs. The number of tests grows, and $H\mid L$ is required for linearization. A balanced search for factors near $\sqrt N$ typically has both $L$ and $D$ around $\sqrt N$. Widening the modulus as in this theorem is then not automatically available. Most importantly, even one unshifted half count on a general input interval has not been shown here to be computable in polynomial time.

[The audit table](interpolation-checks.csv) includes 4,737,088 pointwise comparisons, 1,116 interval comparisons and 120 checks at longer bit lengths. The masks were constructed by (4) and tested against direct inversions. The [replay guide](REPLAY.md) also describes independent Gaussian elimination and the earlier small-precision tests.
