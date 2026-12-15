# Which indices admit a multiple passing the binomial congruence?

Research derivation • 14 December 2026

Fix $d\ge2$ and let
$$
 F_d(x)=\left[x\mid \binom{x+d}d-1\right],\qquad x=1,2,\ldots
$$
We ask when $F_d(x)=1$ for some multiple $x$ of $d$. This is the existence question behind [OEIS A290040](https://oeis.org/A290040) and [A290041](https://oeis.org/A290041). We impose no minimality of $d$ among the divisors of a particular $x$. [Note 73](73-babbage-window.md) treats prime powers. Here we classify the entire binary obstruction and a family containing the question about $d=6$.

## 1. A finite criterion and a bound on the period

Let $L=\operatorname{lcm}(1,\ldots,d)$. The least positive period $T$ of $F_d$ exists and satisfies
$$
                   \prod_{p\le d}p\ \mid\ T\ \mid\ L^2,           \tag{1}
$$
where $p$ always denotes a prime. For each $p\le d$, write $a=\lfloor\log_p d\rfloor$ and define the local condition
$$
       F_{d,p}(x)=\left[p^{\nu_p(x)}\mid \binom{x+d}d-1\right].
$$
This is automatically true at units. Primes above $d$ impose no condition since all denominators in $\prod_{j=1}^d(1+x/j)$ are then units.

**Proof of the upper bound.** Suppose $x,y$ are positive and $x\equiv y\bmod p^{2a}$. If $e=\nu_p(x)<a$, then $\nu_p(y)=e$. Taking $y\ge x$, Vandermonde's identity expresses the difference of binomials as a sum of terms with a factor $\binom{y-x}j$, $1\le j\le d$. These have valuation at least $2a-\nu_p(j)\ge a$ by pulling out $(y-x)/j$. The case $x=y$ is immediate.

If $x,y$ are both divisible by $p^a$, consider the rational polynomial
$$
  R_d(X)=\frac{\prod_{j=1}^d(1+X/j)-1}{X}
          =\sum_{k=1}^d c_k X^{k-1},\qquad \nu_p(c_k)\ge -ka.
$$
The local condition is integrality of its value at $p$. The constant cancels from the difference. For $k\ge2$, $y^{k-1}-x^{k-1}$ has valuation at least $2a+(k-2)a=ka$. Thus $R_d(y)-R_d(x)$ is integral at $p$ and the conditions agree even when the two valuations of the inputs differ. This also covers the zero residue class by representing it by $p^{2a}$. CRT gives the upper bound.

**Proof of the lower bound.** The condition at $p$ is nonconstant. The unit 1 passes. At $x=p^a$ write $d=c p^a+r$, $1\le c<p$ and $0\le r<p^a$. By extracting the coefficient of $X^{p^a}$ in $(1+X)^{d+p^a}$ over the field of $p$ elements, the binomial is $c+1$ modulo $p$, which fails. If a period omitted $p$, its multiples could move 1 to this failing class modulo $p^{2a}$, leaving every other local residue of 1 unchanged by taking the multiple divisible by their periods. This contradicts $F_d(1)=1$. A least period divides every period by ordinary division with remainder. This proves (1). In particular the lower bound applies even when the output at each input is a single bit.

**Existence test.** For each $p\mid d$ list the multiples of $p^{\nu_p(d)}$ in $1,\ldots,p^{2a}$ satisfying $F_{d,p}$. A qualifying multiple exists exactly when every list is nonempty. Choose one class from each list and set $x=1\bmod p$ at the other primes through $d$. CRT gives an infinite arithmetic progression of qualifying multiples. Necessity follows from the local periods. This gives a finite classification algorithm with cost polynomial in the numerical value of $d$. The bound can be exponential in its bit length.

## 2. Binary obstruction, lifting and exact counts

For $p=2$ put $a=\lfloor\log_2 d\rfloor$. Take a positive integer $f$ with $1\le f\le a$ and require $2^f\mid x$. Write $d_j$ for bit $j$ starting at the least significant bit zero. Then
$$
 \boxed{\text{There exists such an }x\text{ passing locally at }2
          \iff d_e=0\text{ for some } f\le e<a.}                  \tag{2}
$$
The number of acceptable classes modulo $2^{2a}$ with $2^f\mid x$ is
$$
         \sum_{\substack{f\le e<a\\d_e=0}} 2^{a-e+z_e},
      \quad z_e=\#\{j:e<j<a,\ d_j=0\}.                           \tag{3}
$$

**Proof.** Write $e=\nu_2(x)$. If $e\ge a$, formula (2) of [note 73](73-babbage-window.md) with the power $2^a$ gives valuation $e-a<e$ for the difference. Otherwise oddness of $\binom{x+d}d$ requires disjoint binary ones of $x$ and $d$. This follows by summing the binary carries in the factorial formula. In particular $d_e=0$. With $e$ fixed and this bit zero there are $2^{z_e}$ allowed low words for $x$ through bit $a$, each giving an odd binomial.

For any such word, extend the bits of $x$ one at a time. The interval $(x,x+d]$ contains exactly one multiple of $2^a$ and it is an odd multiple. Indeed the low $a$ bits add without carry and the next bit of $x$ is zero. With $B_x(d)=\binom{x+d}d$ and $j\ge1$,
$$
 \frac{B_{x+2^{a+j}}(d)}{B_x(d)}
       =\prod_{u=1}^d\left(1+\frac{2^{a+j}}{x+u}\right)
       \equiv 1+2^j\pmod {2^{j+1}}.
$$
Only the unique multiple contributes. Thus if the current value passes modulo $2^j$, exactly one choice for the next bit gives 1 modulo $2^{j+1}$. Starting from the low word, lift for $j=1,\ldots,e-1$. The remaining $a-e$ bits up to precision $2a$ are free, since further changes preserve the answer modulo $2^e$. This proves (2) and (3).

The proof also gives the exact binary part of the unrestricted period in (1). Let $E$ be the greatest zero bit of $d$ in $1,\ldots,a-1$. When there is none only odd inputs pass locally and $\nu_2(T)=1$. Otherwise $\nu_2(T)=a+E$. Indeed the disjointness test and all lifts use at most that many bits. A passing class of valuation $E$ changes to a failing class on toggling bit $a+E-1$. For $E=1$ this toggles the leading bit of $d$ in the input word and creates a carry. For $E>1$ it reverses the last lift. To see the same lower bound in the combined period, fix every odd component at 1 and use CRT as in section 1. Thus for $d=2^i$ with $i\ge2$ the binary part of $T$ is $2^{2i-1}$.

For even $d$ take $f=\nu_2(d)$. Failure at 2 alone excludes exactly those $d$ whose odd part has all its binary digits equal to one. This includes $6=110_2$, so six cannot occur as the divisor asked about in [the OEIS comment](https://oeis.org/A290040). Passing at 2 still leaves the odd conditions.

## 3. A complete family

Let $d=2^f p$ with $f\ge1$ and $p>2^f$ an odd prime. Then
$$
 \boxed{\exists x>0,\quad d\mid x,\quad F_d(x)=1
       \quad\Longleftrightarrow\quad p\ne 2^h-1\text{ for all }h.} \tag{4}
$$
The left side, whenever true, holds on an infinite arithmetic progression.

Only the odd local condition needs proof. Set $c=2^f$. If $p>c+1$, impose $x=pv\bmod p^2$ with $v=-c-1\bmod p$ nonzero. Modulo $p$ the only nontrivial terms in the product for $B_x(d)$ have denominators $p,2p,\ldots,cp$. They give
$$
            \prod_{j=1}^c(1+v/j)\equiv(-1)^c=1.
$$
Here $\nu_p(x)=1$, which is all that is required. If $p=c+1$, take $x=0\bmod p^2$ with $e=\nu_p(x)\ge2$. The same terms give, modulo $p^e$,
$$
                 1+(x/p)\sum_{j=1}^{p-1}1/j\equiv1,
$$
since $2(e-1)\ge e$ and inverse residues sum to zero at an odd prime. Combining with (2) proves (4). For example $d=10$ admits $x=260$. In contrast the obstruction excludes $d=14,28,56$.

## 4. Checks and relevance

The [period scan](babbage-periods.csv) computed the least local binary period for every $2\le d\le255$ by comparing halves of full binary tables. All 254 periods matched the formula, with 2,396,744 classes evaluated. At $2\le d\le9$ a separate check of the full Boolean function over a complete period of length $L^2$ confirmed both (1) and the binary component of its least period.

The [class table](babbage-classes.csv) enumerates 350,494 candidate local classes for $2\le d\le192$ with $p\mid d$. The criterion accepts 86 of the 191 indices. The binary count agrees for all 96 even indices, with 4,014 accepted binary classes in total. In the family (4), 36 of 41 indices passed. Two explicit members of each positive progression were checked with integer binomials. The column crt_first records a constructed representative, which can exceed the smallest witness. A separate direct scan of 145,035 pairs with $d\mid x\le30000$ matched local reduction in every case. Only 12 different indices were seen in that scan. A bounded search alone would have missed 74 proved-possible indices.

These statements concern the congruence to one with variable upper shift. The requested [two-coefficient zero test](01-signatures.md) has a different modulus and fixed dyadic arguments. The first interval connects them by (3) in [note 73](73-babbage-window.md). The period theorem gives no fast general method for evaluating either bit. In particular generating a list of every local residue becomes expensive precisely when $d$ is a large power of two.
