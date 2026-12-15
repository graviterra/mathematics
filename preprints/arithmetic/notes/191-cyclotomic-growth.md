# Splitting from any cyclotomic order, with a growing index

Research derivation • 14 December 2026

**Theorem, using the prime-ideal estimate below.** Given a composite integer $N$ of bit length $b$, any positive integer $m$, and a positive binary exponent $E$, a deterministic procedure splits $N$ if even one prime $p\mid N$ satisfies
$$
                               \Phi_m(p)\mid E .
$$
Here $\Phi_m$ is the ordinary cyclotomic polynomial. The bit cost is polynomial in $b,m,\operatorname{bitlength}(E)$ with an absolute exponent. Neither $E$ nor any shifted factor needs to be factored. The bound charges for the **value** of $m$ and therefore permits every index polynomially bounded in $b$.

This extends [the fixed-degree argument](189-higher-plus.md) in two ways. It includes odd indices such as $m=3$ and mixed indices such as $m=15$. It also avoids a search whose dimension depends on the index. For $m=2k$ with $k$ a power of two, $\Phi_m(p)=p^k+1$. The construction uses a second orbit where the other hidden prime has a much larger degree. It builds on [note 114](114-extension-degrees.md). No historical priority claim is made.

## 1. A prime supply with explicit scope

The outside input is [Grenié and Molteni, Corollary 1.2](https://arxiv.org/pdf/1312.4463#page=3) under the extended Riemann hypothesis for Dedekind zeta functions. For any number field $K$ of degree $n$ and absolute discriminant $\Delta$ it bounds
$$
 |\psi_K(x)-x|\le \sqrt{x}\left((\log x/(2\pi)+2)\log\Delta+
           ((\log x)^2/(8\pi)+2)n\right),\qquad x\ge100.
$$
We rely on the mathematical hypothesis as specified. The recent [OpenAI release](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/README.md) and [Sutherland's independent check](https://math.mit.edu/~drew/erh/) concern that wider statement. We did not run the kernel check here. The argument is also a direct conditional proof for readers keeping these inputs separate.

For a Galois field, let $S_K(x)$ sum $\log r$ over unramified rational primes $r\le x$ splitting completely. Each contributes $n\log r$ to the first-power, degree-one part of $\psi_K$. All other unramified terms lie above primes at most $\sqrt x$ and contribute at most $n\sqrt x\log x$ altogether. At a ramified prime the first degree-one terms cost at most $n\log r$, and the higher terms are already covered by the same small-prime count. Consequently
$$
 S_K(x)=x/n+O\big(\sqrt{x}(1+\log^2 x)(1+\log\Delta)+\log\Delta\big).
$$
One may take 10 for the absolute constant. Removing all primes dividing an auxiliary integer costs at most its log. The overestimate with $\log\Delta$ instead of $\log\Delta/n$ is useful for a simple uniform bound.

For integers $a,c\mid d$ and distinct primes $p,q$ coprime to $d$, use
$$
             K_{a,c}=\mathbb Q(\zeta_d,p^{1/a},q^{1/c}).
$$
Its degree is $\varphi(d)ac$. At a place over $p$ the first radical is Eisenstein since the cyclotomic field is unramified there. The second prime $q$ is unramified after adjoining that radical, by the discriminant of $Z^a-p$. Apply Eisenstein at $q$. These are splitting fields. A power-product integral basis of the order, using the cyclotomic power basis and the indicated radicals, has conjugate entries bounded by $pq$. Thus the field discriminant satisfies $\log\Delta\le2n(\log n+\log(pq))$ by the determinant bound. These arguments use standard [cyclotomic and ideal theory](https://math.mit.edu/classes/18.785/). At $r\nmid dpq$, splitting is equivalent to $r=1\bmod d$ and $p,q$ being respectively $a$th and $c$th powers modulo $r$.

In particular, inside primes $r=1\bmod d$, the two discrete logs of $p,q$ in the order-$d$ quotient have uniform **divisibility** statistics up to this effective error. Conditions on the exact orders follow by inclusion-exclusion. Only bounded-degree-in-the-parameters fields occur in the estimate. The algorithm does not construct them.

## 2. Prescribing two different orders

Take $L=\operatorname{bitlength}(E)$ and choose a prime $R>2m(L+1)$ of polynomial size by enumeration. Put $d=mR$. For any distinct $p,q\mid N$ above $d$, there is a prime $r\nmid N$, $r=1\bmod d$, of polynomial magnitude, such that in the cyclic quotient of $(\mathbb Z/r)^\times$ of order $d$ the images of $p,q$ have orders $m,R$ respectively.

Indeed sum the splitting estimates of section 1 over $i\mid\operatorname{rad}(m)$ and $j\mid R$, with coefficient $\mu(i)\mu(j)$, using $a=Ri$ and $c=mj$. This requires the log of $p$ divisible by $R$ and prime to $m$, and the log of $q$ divisible by $m$ but not by $R$. The main coefficient of $x$ is
$$
          \frac1{\varphi(d)d}\frac{\varphi(m)}m(1-1/R)=1/d^2 .
$$
The total error is at most $2m$ times the uniform error with $n\le d^3$, $\log\Delta\le2d^3(3\log d+b)$ and an extra $b+\log d$ for exclusions in each field. For example $x=(100(b+d+2))^{40}$ more than suffices by substitution. The exponent is chosen only for clarity.

Handle perfect powers and trial factors up through polynomial cutoffs in advance. Alternatively, when $N$ is below a required cutoff, trial divide through its square root. Enumerate $r$ through this bound and all candidates $t\bmod r$ with order $m$ in the quotient. At a successful choice $t$ represents $p$. No hidden prime is used by the search.

## 3. Constructing the two coordinates

Work in $A=(\mathbb Z/N)[X]/\Phi_r(X)$ and let $\sigma_t(X)=X^t$. For each $s=m,R$ use the subgroup $H_s$ of index $s$ in $(\mathbb Z/r)^\times$. In the component at $q$ we can ensure that the $s$ cosets are distinguished by one element
$$
             w_s(\lambda)=\sum_{i=0}^{r-1}\lambda^i\sum_{a\in H_s}X^{ia}
$$
among $0\le\lambda\le r^3$. In fact at a primitive root over the algebraic closure the coefficient vectors for different cosets are distinct by the invertible Fourier matrix on $r$ roots. Each pair rules out fewer than $r$ choices, and $q>r^3+1$ can be arranged by the trial cutoff. Try the two parameters independently. Set $\theta=w_m$, $y=w_R$. At $q$ the values $\theta_j=\sigma_t^j\theta$ at a fixed primitive root are distinct elements of $\mathbb F_q$ for $0\le j<m$, and $y$ has degree $R$. The reason is that the $q$-action is trivial on the order-$m$ quotient and generates the order-$R$ quotient. Also $\sigma_t y=y$ globally. At $p$ the action of $\sigma_t$ on these two elements is exactly the $p$th power and its $m$th iterate is the identity.

The logarithmic size of $E$ determines how large the second degree must be. No coefficient proportional to $E$ occurs in a loop length.

## 4. Projecting to just one cyclotomic factor

Use the operator polynomial
$$
             H(Z)=\prod_{\ell\mid m,\ \ell\ {\rm prime}}(Z^{m/\ell}-1).
$$
For $m=1$ the product is 1. Each proper divisor of $m$ divides some $m/\ell$, so $(Z^m-1)/\Phi_m(Z)$ divides $H$. No primitive $m$th root is a zero of $H$. Reduce modulo $Z^m-1$ to coefficients $h_0,\ldots,h_{m-1}$. Their absolute sum is at most $2^{\omega(m)}\le m$, and at least one is nonzero.

For a nonnegative scalar $c$ form the numerator and denominator of
$$
           B_c=\prod_{j=0}^{m-1}(y+\sigma_t^j\theta+c)^{h_j}.
$$
Compare their $E$th powers by the joint coefficient gcd with $N$. At $p$, for any $c$ making all bases units, this comparison succeeds. The expression is $(y+\theta+c)^{H(p)}$ since the $p$th power acts as $\sigma_t$ and $p^m$ acts trivially. Our divisibility assumption gives $p^m-1\mid E H(p)$. At most $dm$ values of $c$ need be avoided at $p$, since the operands are fixed by the kernel of the order-$d$ quotient and have at most $d$ values per translate under evaluation.

At the distinguished $q$-component each $B_c$ is a nonzero rational function of $y$ evaluated without a pole, since $y$ has degree $R>1$. Use the integers $0\le c\le dm+(L+1)m^2$ below the trial cutoff. After removing the $p$ exceptions one can choose $L$ translates for which all the sets $\{\theta_j+c\}_j$ are disjoint. Each chosen translate excludes at most $m^2$ others. Distinct subsets of the chosen rational functions have distinct products as formal functions by unique factorization. After cross multiplication their differences have degree at most $2mL<R$, so the products remain distinct at $y$. If all the comparisons passed at $q$, these $2^L>E$ distinct values would solve $Z^E=1$ in a field. This is impossible.

One comparison therefore succeeds at $p$ and fails at $q$. The search tries all translates individually. It never constructs the subset products. The coefficient gcd is a proper divisor, even when other prime powers occur. Every loop bound is polynomial with an absolute exponent. This proves the theorem. Recursive splitting plus testing $\Phi_m(p)\mid E$ at the prime leaves can recover every supported prime with multiplicity. A failed search certifies absence under the stated hypothesis on the tested composite after preprocessing.

## 5. Finite tests and limitations

The [seventeen positive tests](cyclotomic-growth.csv) span indices 3 through 60, including 15, 21, 30 and 42. They use $E=N+1$ and exclude every $\Phi_i(v)\mid E$ with $1\le i<m$ at both primes $v$. They also require $\gcd(2^E-1,N)=1$. All split on the first generator tried in the order-$m$ quotient for the first prime conductor $r=1\bmod m$. These particular inputs required just one ordinary period sum with shift 2 and no second coordinate. The largest product has 516 bits. Its chosen smaller prime has 30 bits. The test does not demonstrate a 516-bit balanced factorization. The [five ordinary controls](cyclotomic-controls.csv) missed at all 85 corresponding probes. Both tables check a short implementation of the projected comparison. They do not time the full search in the theorem.

The unresolved issue persists for this supplier. Large cyclotomic divisors generally evade polynomial dictionaries in $N,\lfloor\sqrt N\rfloor$ by [note 188](188-polynomial-periods.md), since $\Phi_m(p)\mid p^m-1$. [Note 192](192-period-gap.md) uses the prime supply without asking for an annihilating exponent. Its missing comparison is different.
