# Factoring when both primes have short rational coordinates

Research derivation • 14 December 2026

A multivariate lattice may leave an entire algebraic family of possibilities. In the setting below it suffices to reconstruct the family. The individual coordinates can remain unknown. The reason is a factorization theorem for invertible functions on products of varieties. It allows us to evaluate a surrogate for a prime at one sample point. The surrogate can be irrational. A gcd with the constant term of its minimal polynomial recovers the prime.

This is a deterministic sufficient condition. [Note 137](137-two-free-carries.md) applies it to the original binomial problem using the product alone on a specified range. [Note 138](138-blind-trials.md) reports a shorter computation on fresh inputs. The general algebraic sampling algorithm below was not used in those numerical trials.

## 1. Statement

For a reduced rational $a/c$ with $c>0$, define its height as $\max(|a|,c)$. Fix positive integers $r,s$. Let $N=pq$ with distinct primes $p,q$. Suppose public rational rows $A\in\mathbb Q^r$, $B\in\mathbb Q^s$ have polynomial bit length. Assume that for some hidden rational columns $x_0,y_0$ of entry heights at most $H\ge2$,
$$
                    p=A x_0,\qquad q=B y_0.                       \tag{1}
$$

**Theorem.** There is a constant $C=C(r,s)$ such that if $\min(p,q)>H^C$, the two primes are recoverable deterministically in time polynomial in the public bit length. The algorithm receives $N,A,B$. Neither the coordinates nor a bound on their height need be supplied.

The rows may share entries, and the coordinates may satisfy additional relations. An affine offset can be included as a coefficient of a coordinate equal to one. A polynomial list of possible row pairs is also allowed by verifying every returned divisor. The dimension is held fixed. No numerical value of a favorable height exponent for arbitrary dimensions is claimed.

## 2. Build a low-height space inside a large equation

The single relation $(Ax_0)(By_0)=N$ is linear in the entries of the augmented array
$$
                           (1,x_0 y_0^\top).
$$
Use a trial cap $H$ for the moment. Let $d=1+rs$. In $\mathbb Z^d$ take the lattice of solutions $(t,M)$ of
$$
                               A M B^\top=N t.                     \tag{2}
$$
Clear the public denominators. This is an exact integer kernel computable by extended gcd operations or [Smith reduction](https://doi.org/10.1137/0208040). The product of all $r+s$ coordinate denominators clears the entire augmented array, giving a nonzero lattice vector of Euclidean norm at most
$$
                              D=d H^{r+s+2}.
$$

Apply [LLL with parameter 3/4](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) to a basis of this kernel. Let $W$ be the rational span of all reduced rows of norm at most $2^d D$. Then
$$
         (1,x_0 y_0^\top)\in W\subseteq\{(t,M): A M B^\top=Nt\}.    \tag{3}
$$
Indeed any lattice vector of norm at most $D$ has a last nonzero basis coefficient at some index $k$ unless it is zero. Its projection orthogonal to the earlier rows has norm at least the $k$th Gram–Schmidt length, which is thus at most $D$. Going backwards each squared Gram–Schmidt length increases by at most a factor two under the reduction inequalities. Size reduction then places all rows through $k$ below the retained bound. This proves (3).

The entries of the selected basis and the coefficients of linear defining equations for $W$ now have bit lengths $O_{r,s}(\log H)$. For the equations use minors of a fixed-size matrix. In particular the description of this space can be much shorter than (2). No uniqueness or randomness of a shortest vector is assumed.

## 3. Two spaces with an exact product identity

Consider two affine algebraic sets, defined over the rationals using only $W$.
$$
 \begin{aligned}
 X&=\{(x,y):(1,xy^\top)\in W\},\\
 Y&=\{(u,v):u M v^\top=t\text{ for all }(t,M)\in W\}.
 \end{aligned}                                                     \tag{4}
$$
Here $x,y$ are columns and $u,v$ rows. The second definition requires just the selected basis rows. In defining $X$ over any extension field use the linear equations for $W$ over that field. Both systems have bounded numbers of variables and equations and degree at most two. Their coefficients have bit lengths $O_{r,s}(\log H)$.

The hidden point $a_0=(x_0,y_0)$ belongs to $X$. The known large point $b_0=(A,B/N)$ belongs to $Y$. On the entire product, including complex points,
$$
         F(a,b)=ux,\qquad G(a,b)=vy,\qquad F(a,b)G(a,b)=1.          \tag{5}
$$
The universal quantifier in the definition of $Y$ enforces (5) between every pair of points. This is much stronger than a single factorization identity at one pair.

Take a real algebraic point $a_*$ in the same real connected component of $X$ as $a_0$ and $b_*$ in the same real connected component of $Y$ as $b_0$. Then
$$
              F(a_*,b_0) F(a_0,b_*)=F(a_0,b_0) F(a_*,b_*).         \tag{6}
$$
To see this, extend (4) to $\mathbb C$, take reduced structures, and restrict to the connected components containing the respective pairs. A connected real subset cannot meet two different complex algebraic connected components, since there are finitely many and they are both closed and open. These components over the algebraically closed field meet the hypotheses of [Rosenlicht's theorem on units, Conrad, Theorem 1.1](https://math.stanford.edu/~conrad/papers/unitthm.pdf#page=1). By (5), $F$ is an invertible regular function, so it factors as a function of $a$ times a function of $b$ there. This gives (6), even if either component has positive dimension or is reducible. The result is about regular functions with regular inverses. A rational function with an uncancelled pole would not suffice.

## 4. Why a sample point can reveal an exact prime

We use the following fixed-format fact of real algebraic computation. A system with bounded numbers of variables, polynomials and degrees and integer coefficient bits at most $\tau$ admits a bounded list of real algebraic sample points meeting every real connected component. Their algebraic degrees are bounded, their coordinate defining polynomials have $O(\tau+1)$ coefficient bits, and sampling costs polynomial time in $\tau+1$. The constants depend on the format. For background see [Basu's survey, sections 2.1–2.2](https://www.math.purdue.edu/~sbasu/raag_survey2011_final-sep4-2014.pdf#page=11).

For clarity, sign-invariant cylindrical algebraic decomposition suffices here. With dimension, counts and degrees fixed, projection uses boundedly many coefficient operations and polynomial determinants of bounded order. Bit sizes stay linear in $\tau+1$. Lifting through a fixed number of levels uses isolated algebraic roots of bounded degree. Sections use the roots themselves, and sectors can use midpoints of adjacent roots or an outer root shifted by one. Degrees remain bounded and coefficient bits stay linear by fixed-degree resultants or number field arithmetic. The cells are connected, so one point per cell contained in the set suffices. Real root isolation and the exact sign tests take polynomial bit cost in this fixed format.

Choose such samples in (4). The algorithm needs to enumerate only the samples of $X$. The existence of the corresponding small sample of $Y$ proves the estimate. Write $\alpha=F(a_*,b_0)=A x_*$. By (6),
$$
           \alpha=p\rho,\qquad
           \rho=\frac{F(a_*,b_*)}{F(a_0,b_*)}\ne0.                 \tag{7}
$$
The expression for $\rho$ involves only bounded-degree algebraic numbers of coefficient bit lengths $O_{r,s}(\log H)$ and small rational coordinates. Both statements persist under this fixed number of operations. For example an inverse reverses a defining polynomial and sums and products can use resultants, then primitive irreducible factors of bounded degree. Thus the primitive integer minimal polynomial
$$
                      h(T)=h_e T^e+\cdots+h_0
$$
of $\rho$ has all coefficients of magnitude at most $H^{C(r,s)}$ after increasing the fixed constant. Both $h_0$ and $h_e$ are nonzero.

If both primes exceed that bound, the primitive minimal polynomial of $\alpha$ is, up to sign,
$$
                          g(T)=p^e h(T/p).
$$
It is irreducible over $\mathbb Q$ by the invertible substitution. The only possible new content is a power of $p$, and $p\nmid h_e$. Consequently
$$
                        \gcd(N,|g(0)|)=p.                          \tag{8}
$$
For each sample compute the minimal polynomial of $A x_*$ by exact algebraic arithmetic or resultants and rational polynomial factorization. Test (8) and retain only verified proper factors. Some sample is in the correct component, so no identification of the component of the hidden point is needed. Even an annihilating polynomial can be used if its irreducible factors are tested individually. Its full constant term might contain both primes.

Try caps $2,4,\ldots,2^b$ where $b=\operatorname{bitlength}(N)$. Increasing $C$ once in the statement absorbs the factor of two at the first adequate cap. All operations are polynomial-time for fixed $r,s$, including the trials at incorrect caps. Skip empty sets and verify every output.

## 5. Scope and a simple check on the mechanism

If $W$ allows all pairs $xy=1$ in one scalar coordinate and the public rows happen to be $A=p,B=q$, then $X$ and $Y$ both have positive-dimensional components. A sample $x_*=2$ gives $\alpha=2p$. The hidden value $x_0=1$ never has to be selected, and the gcd works for odd primes. This example illustrates (7) only, since that choice of public rows already gives the factors.

A less trivial use is [the two-carry construction](137-two-free-carries.md). Without further input, splitting arbitrary factors into $r$ digits of radix about $N^{1/(2r)}$ does **not** prove the theorem applicable. The height constant depends on the dimension. Even the first short-vector bound can then retain the full kernel of the large public equation. Finding sufficiently small coordinates from a general modulus remains unresolved. No claim of historical priority is made for this application of the units theorem.
