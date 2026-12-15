# Prime-index tests with growing degree

Research derivation • 14 December 2026

A useful exponent can reveal which small power characters vanish at a hidden prime. [Note 115](115-period-classes.md) established this for bounded index on a progression family. Here the **prime index can grow polynomially with the input length**. The proof uses several small coefficients for each algebraic integer. This increases the number of distinguishable products while controlling their sizes at every complex embedding.

There is a second gain. A single orbit can fit every value being counted into one finite field. An equation of degree $T$ then has room for only $T$ values, even when the ambient algebra is much larger. This part applies to general inputs and exponents subject to the hypotheses below. [Note 159](159-finite-periods.md) gives an explicit finite certificate and tests in the dense comparison.

## 1. A conditional split for general integers

Let $N$ have bit length $b$, and take $r\le b^C$ coprime to $N$, with $C\ge1$ fixed. Write $G=(\mathbb Z/r)^\times$. Suppose an explicit subgroup $H\le G$ has prime index $m\ge128$. Work with the cyclotomic polynomial $\Phi_r$ and the ring
$$
                 A_N=(\mathbb Z/N)[X]/\Phi_r(X).
$$
An element is represented by its coefficients in degrees below $\varphi(r)$. Write $\sigma_u$ for substitution $X\mapsto X^u$ in this ring and over the integers. Let $T\ge2$ be public with polynomial bit length.

**Theorem.** There is a deterministic polynomial-time procedure which splits $N$ if it has distinct prime divisors $p,q$ satisfying
$$
 \begin{aligned}
          p\bmod r&\in H, &p-1&\mid T-1,\\
          q\bmod r&\notin H, &T&\le q^3 .
 \end{aligned}                                                     \tag{1}
$$
It need not be told these primes or the truth of (1). Repeated factors of $N$ are allowed. More precisely, at each prime $v\mid N$ the following two implications hold after a polynomial small-prime check.

* If $v\bmod r\in H$ and $v-1\mid T-1$, all tests pass at $v$.
* If $v\bmod r\notin H$ and $T\le v^3$, at least one test fails at $v$.

The same construction applies when $G/H$ has composite size at least 128 and the outside prime generates that quotient. A nonidentity element of a group of prime order always generates it. For general composite index the generation requirement matters.

## 2. A finite certificate lemma

Write $\zeta$ for a complex primitive $r$th root. Let $\alpha_1,\ldots,\alpha_J\in\mathbb Z[\zeta]$ be fixed by $H$, with all complex conjugates of absolute value at most $B$. Suppose that for each $j$ a homomorphism to a finite field kills $\alpha_j$ and none of the others. These homomorphisms may use completely different characteristics from the prime $v$ being tested.

Then products over different equal-size subsets of the list are distinct as algebraic integers. A homomorphism for an index in their symmetric difference distinguishes the products. If
$$
                    2B^k<v,\qquad \binom{J}{k}>T,               \tag{2}
$$
they are also distinct in $A_v$ for subsets of size $k$. Indeed two equal reductions would give a nonzero difference $v\beta$ with $\beta\in\mathbb Z[\zeta]$. Each conjugate of $\beta$ would have magnitude less than one. Its nonzero integral norm rules this out.

Assume the class of $v$ generates $G/H$. Evaluate at a primitive $r$th root $\xi$ in an algebraic closure of $\mathbb F_v$. Every $H$-invariant reduction is determined by this one value. To see this write $u=v^j h$ in $G$ for some $j\ge0$ and $h\in H$. Evaluation at $\xi^u$ gives the $v^j$-th power of the value at $\xi$. These are all the roots of the separable polynomial $\Phi_r$ in this characteristic. Hence the products yield more than $T$ distinct values in **one field**.

If every $\alpha_j$ passed $\alpha_j^T=\alpha_j$ modulo $v$, so would every product. The polynomial $Z^T-Z$ has at most $T$ roots in that field, a contradiction. This argument even permits zero values. Conversely if $v\bmod r\in H$, the $v$-th power fixes each $\alpha_j$ in $A_v$. Each component value is then in $\mathbb F_v$ and passes when $v-1\mid T-1$.

The public algorithm tests each generator alone. Compute its power by repeated squaring in $A_N$, subtract it from the original element, and take a gcd of $N$ with all resulting coefficients. If (1) and (2) hold for the indicated primes, one of these gcds is divisible by $p$ and prime to $q$. The large set of products exists only in the proof.

## 3. Constructing enough independent small elements

Here is an asymptotic construction that works uniformly for all the allowed prime indices, including those much smaller than $b$. Constants are intentionally generous.

Choose $A=8(C+1)$, increasing to an integer if needed, and $Y=b^A$. We have $r,m,b\le Y^{1/4}$. In the rational cyclotomic field the $H$-fixed space has dimension $m$, by the [cyclotomic Galois group description](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf) and the fixed field theorem. The averages of the powers of $\zeta$ over $H$ span this space since averaging is a projection. Select 128 rationally independent elements $\theta_i$ among the sums
$$
                        \sum_{h\in H}\zeta^{ah},\qquad 0\le a<r .
$$
Each conjugate has magnitude at most $r$. Selection is ordinary rational row reduction in the cyclotomic basis, of polynomial size.

For $1\le i\le Y^8$ choose distinct primes $L_i\equiv1\bmod r$ with $L_i<Y^{64}$. To justify the size uniformly, take a prime $s$ between $2rY^8$ and $4rY^8$, and for each $i$ use the residue $1+ri\bmod rs$. These residues are distinct and coprime to $rs$. The [least-prime bound stated by Xylouris, page 65](https://www.impan.pl/shop/publication/transaction/download/product/83078#page=1) permits an absolute exponent 6. Thus a prime of size $O((rs)^6)=O(Y^{51})$ exists in each progression. The weaker cutoff $Y^{64}$ suffices for all sufficiently large $b$. Enumeration and trial division take polynomial bit time with a large constant exponent. One can instead scan primes congruent to one modulo $r$ until the required count is reached. Only existence uses the specific progressions.

At $L_i$ choose a primitive $r$th root in the prime field. Its evaluation defines a homomorphism on $\mathbb Z[\zeta]$. There are $(Y+1)^{128}>L_i$ vectors in $\{0,\ldots,Y\}^{128}$. Two linear combinations of the chosen $\theta_j$ therefore agree under this homomorphism. Find a collision by enumeration and use their difference $\alpha_i$. Independence ensures a nonzero algebraic integer. It is $H$-invariant and satisfies
$$
                    |\sigma_u\alpha_i|\le128Yr\le Y^{3/2}
                           \qquad (u\in G)
$$
for sufficiently large $b$. The exponent 128 on the search size is a fixed constant. The number of combinations is independent of $m$ at fixed $Y$.

Some of these elements can vanish at other labels. Join two distinct indices by an edge whenever either evaluation also kills the other element. Each additional prime killing $\alpha_i$ divides its nonzero integral norm, since the norm is the product of its conjugates. The absolute norm is at most $Y^{3\varphi(r)/2}$. Hence each index contributes at most $(3/2)r\log_2Y$ outgoing edges. In any induced subgraph the average degree is at most $3r\log_2Y$. Repeatedly keep a minimum-degree vertex and delete it and its neighbors. This leaves at least
$$
                         J\ge\frac{Y^8}{1+3r\log_2Y}
                                    \ge Y^7
$$
selected indices for sufficiently large $b$. They have exactly the separate labels required by section 2. Even a full pairwise check takes polynomial time.

## 4. Size comparison without knowing the prime

First trial divide through $Y^{100}$. If a residual prime $v$ matters for the theorem, it has $v>Y^{100}$. For the proof take
$$
                       k=\left\lfloor\frac{\log v}{2\log Y}\right\rfloor,
                         \qquad B=Y^{3/2}.
$$
Then $2B^k\le2v^{3/4}<v$. Also $k\le b\le Y^{1/4}$ and $k\ge0.49\log v/\log Y$. Consequently
$$
                 \binom{J}{k}\ge (J/k)^k
                         \ge Y^{(27/4)k}>v^3 .
$$
Thus (2) holds whenever $T\le v^3$. The algorithm needs neither $k$ nor $v$. If a public size or construction bound fails, it can fall back to trial division of $N$. This occurs only at bounded bit lengths by the estimates just given. The bound on the auxiliary computation can be implemented using integer powers, and all ring coefficients are reduced after each multiplication. This proves the theorem. One could test the whole unpruned generator list as well.

The count gains its strength from using many independent coefficients **before** taking products. A one-parameter shift large enough to label many primes can require a much larger conjugate bound. Here the 128-dimensional search supplies a large set of labels at a cost of only one factor of $Y$ in the height.

## 5. Removing the fixed prime-order restriction in the progression case

Suppose $N=pq$, $p<q$ odd primes and $p-1\mid q-1$. Take $T=N$. First use ordinary gcds with $z^{N-1}-1$ at all prime bases $z\le b^A$ for sufficiently large fixed $A$. If no split occurs, the subgroup they generate modulo $q$ has order dividing
$$
                    \gcd(q-1,N-1)=p-1.
$$
By the distinct small-products estimate in [note 111, section 2](111-order-agreement.md), its size exceeds $q^{3/4}$ for sufficiently large inputs after choosing $A$ large enough. Thus $N<p^3$ and $N<q^3$. We have $p-1\mid N-1$.

Now for **any** explicit character $\chi:G\to\mathbb F_\ell$ written additively with $\ell$ prime and $r\le b^C$, there is a deterministic polynomial-time test that either splits $N$ or determines whether $\chi(p)=0$. If $\chi(p)=0$ and $\chi(q)\ne0$, it always splits. For a nontrivial character of order $\ell\ge128$ apply sections 1–4 to its kernel. In the absence of a split all tests return gcd $N$ exactly when $\chi(p)=0$. The finitely many smaller prime orders are covered by [note 115](115-period-classes.md) with a fixed index bound of 127. A trivial character needs no tests.

For polynomially many characters of the same prime order, apply this also to pairs $\chi_i-a\chi_j$ on the least common multiple of their conductors, at most $b^{2C}$. Enumerating all $a\in\mathbb F_\ell$ is polynomial since a nontrivial character requires $\ell\le r$. Write $x_i=\chi_i(p)$ and $y_i=\chi_i(q)$. If $x=0$ then $y=0$ or a split occurs. Otherwise use one detected nonzero coordinate $x_j$ and recover every ratio $x_i/x_j$. Unless the tests split, the same vanishing equations must hold at $q$. Thus
$$
                    y=\lambda x\quad\text{for some }\lambda\in\mathbb F_\ell.
$$
Any failure of proportionality forces a proper divisor. The argument determines a direction, with a possible common scalar ambiguity. It imposes no fixed upper bound on the prime order.

## 6. What this does and does not resolve

The split criterion in (1) also applies outside the progression family. For example, a polynomial list of powers $T$ and characters suffices if one entry meets (1). One can replace $v^3$ by $v^D$ for any fixed positive integer $D$ by increasing both the exponent 8 in the label count and the fixed dimension 128. To see this choose the count $Y^{4D+8}$, use dimension $32D+128$, and run the same inequalities. The least-prime upper exponent in $Y$ is at most $6(4D+8+1/2)$ before the absolute constant. This is less than $32D+128$. After pruning, $J\ge Y^{4D+7}$ gives the required product bound.

The general algorithm still needs a usable exponent and a separating character. Neither is proved to exist in a public polynomial list for every input. The progression $p-1\mid q-1$ itself is incompatible with distinct equal-width odd primes, since then $q\ge2p-1$ exceeds their common upper endpoint. The equal-width experiments in [note 159](159-finite-periods.md) use a different exponent and an explicit special family. Arbitrary composite index with non-generating outside class, and extraction of the common scalar without a calibration, also remain separate problems. The universal binomial decision is not proved. No formal verification or historical priority is claimed.
