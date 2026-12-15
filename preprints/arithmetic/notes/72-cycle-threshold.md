# An exact one-bit threshold from a cyclic difference matrix

Research derivation • 14 December 2026

Let $N>1$ be odd, $C$ the cyclic shift on $N$ coordinates and $L\ge1$ odd. Define the integer
$$
 {\cal D}_L(N)=\det\big(NI+(I-C)^L\big)
              =\prod_{\zeta^N=1}\big(N+(1-\zeta)^L\big).
$$
The second expression follows by diagonalizing a cyclic shift. This is a binomial resultant, of a related type to the classical [Wendt determinant](https://www.mathnet.ru/links/77824077d16ba1df20de846782de5ff7/sm10344_eng.pdf#page=47). The specific parameter, threshold and use below are derived here.

## 1. A transition at the first weighted prime

Put $\tau(N)=\min_{p^e\parallel N}e(p-1)$. Then
$$
 \boxed{\displaystyle N^{L+1}\mid{\cal D}_L(N)
                       \quad\Longleftrightarrow\quad L<\tau(N).}       \tag{1}
$$

There is a version with a small output modulus. For $M=NI+(I-C)^L$ let $\theta=(N M^{-1})_{00}$ over the rationals. The rational $N\theta$ has denominator prime to $N$ and
$$
             N\theta\equiv[L<e(p-1)]\pmod p
                                 \quad(p^e\parallel N).               \tag{2}
$$
Consequently (1) is equivalent both to $N$ dividing the **reduced denominator** of $\theta$ and to $N\theta$ being a unit modulo $N$. The latter asks for just a unit test at the original modulus, though it must follow the rational cancellations.

A deterministic factoring algorithm with this bit supplied uses bisection on odd $L$ between 1 and $N$. The first failing odd index is $\tau(N)+1$ since $\tau(N)$ is even, at least 2 and at most $N-1$. For the upper bound, $(1+(p-1))^e\ge1+e(p-1)$. Try all $1\le e\le b$ dividing the recovered threshold and test $1+\tau(N)/e$ for primality and divisibility. At least one succeeds. Remove the full power of that prime and repeat, handling powers of two separately. The first prime under this rule need not be the smallest. At $135=3^3\cdot5$, the costs are 6 for 3 and 4 for 5. The first failing odd index is 5. At $45=3^2\cdot5$ the costs tie, which causes no problem.

The matrix still has $N$ coordinates. This is an equivalence with a specific integer test, **not an efficient method for the test itself**. Given the factors, the test is immediate. Conversely bisection uses $O(b)$ queries per recovered prime with polynomial extra work.

## 2. The local calculation

For every $p^e\parallel N$ one has the stronger equality
$$
 \boxed{\displaystyle
         \nu_p({\cal D}_L(N))=e+
                       \sum_{a=1}^e\min\{L,e\varphi(p^a)\}.}           \tag{3}
$$

Partition the complex roots by exact order $d\mid N$. Their product in each group is the norm of $N+(1-Z)^L$ in the algebra with the cyclotomic relation $\Phi_d(Z)=0$. Here the norm is the determinant of multiplication in the polynomial basis. The corresponding sum is the trace. These identities follow by extending to the complex numbers where all roots are distinct.

Use coefficients in $\mathbb Z_{(p)}$, the rationals whose denominator avoids $p$. For $d=1$ the factor is $N$. For $d>1$ the norm of $1-Z$ is $\Phi_d(1)$. This equals the prime $r$ if $d$ is a power of $r$, and equals 1 otherwise. Indeed the prime-power case follows from the geometric sum formula. In general $\prod_{d\mid n,\ d>1}\Phi_d(1)=n$ by evaluating $(X^n-1)/(X-1)$ at one. Induct on $n$, since the proper prime-power divisors of a non-prime-power already give exactly $n$ in the product.

It follows that $1-Z$ is a unit in each group except at $d=p^a$ or 1. Adding $N$ to a unit does not change invertibility in these algebras, by reduction of the multiplication determinant modulo $p$.

At $d=p^a$ put $\pi=1-Z$ and $v=\varphi(p^a)$. Then
$$
                  p=\prod_{\substack{1\le j<d\\(j,d)=1}}(1-Z^j)
                               =\pi^v u
$$
for a unit $u$. Each quotient $(1-Z^j)/(1-Z)$ is a geometric sum with inverse given by the corresponding sum in $Z^j$ for the exponent $j^{-1}\bmod d$. The product identity can be checked at every primitive root. Modulo $p$ one has $\Phi_{p^a}(Z)=(Z-1)^v$ by the geometric sum and the characteristic-$p$ power law. Thus any element that remains nonzero upon setting $\pi=0$ modulo $p$ is invertible. These facts suffice without a choice of a complex root in a local field.

We can write $N=\pi^{ev}u'$ with $u'$ a unit. Because $ev$ is even and $L$ is odd, the two powers of $\pi$ in $N+\pi^L$ are unequal. Factoring out the smaller leaves a unit. The norm of $\pi$ is $p$, giving exactly the corresponding summand of (3). This argument proves invertibility over the rationals as well.

Each summand is at most $L$. The maximum $e(L+1)$ is reached precisely when $L<e(p-1)$ because the totients in the sum increase and equality at the boundary is excluded. This proves (1).

## 3. The trace

Every diagonal entry of the rational circulant $N M^{-1}$ is $\theta$, so $N\theta$ is its trace. The contribution at the trivial root is one. For $d>1$ other than a power of $p$, the element $N/(N+(1-Z)^L)$ belongs to $p$ times the local algebra, hence has trace zero modulo $p$.

At $d=p^a$, cancellation of the smaller power above makes the element integral. Reducing modulo $\pi$ gives zero when $L<ev$, and one when $L>ev$. The trace modulo $p$ is $v$ times this value, since the reduced ring has basis $1,\pi,\ldots,\pi^{v-1}$ and multiplication is triangular with the constant coefficient on the diagonal. For $a\ge2$, $v$ is divisible by $p$. Only $a=1$ changes the answer, contributing $p-1$ when $L>e(p-1)$. This proves (2). The denominator assertion follows by taking valuations of $N\theta$ at each $p$.

## 4. Checks and the cost of a direct calculation

[The exact determinant table](cycle-threshold.csv) uses 28 odd moduli and 396 pairs $(N,L)$. It compares the determinant and principal cofactor calculated by integer elimination to all three threshold expressions, with 636 local checks of (2) and (3). All agreed. There were 144 passing and 252 failing cases. In 90 cases the gcd of the trace residue with $N$ already gave a proper divisor. This count includes repeated primes and is not used to justify bisection.

These results connect the low-precision trace with the [higher-precision recovery](71-local-residue.md). The determinant in (1) and the modulus $N^{L+1}$ can both be extremely long. The small comparison (2) offers an alternative computational target. Forming the rational inverse first and reducing it afterwards is still costly. In particular reducing $M$ modulo $N$ before inversion leaves a noninvertible cyclic difference, since it kills the all-ones vector. An efficient evaluation must address that singularity.
