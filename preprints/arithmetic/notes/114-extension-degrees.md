# Separating with extension degrees

Research derivation with Astra • 14 December 2026

An exponent of polynomial bit length can be much larger than the moduli in [the order argument](111-order-agreement.md). A field extension gives a different way of bounding the group killed by the exponent. Here only one prime needs to have a suitable linear root. We also give a direct cyclotomic implementation, and explain a limitation of a quadratic tower proposed during the investigation.

## 1. A test for a polynomial with different local root degrees

Let $p,q$ be distinct odd prime divisors of $N$. Suppose $E>0$ has polynomial bit length and $p-1\mid E$. Set $d=1+\operatorname{bitlength}(E)$. Suppose a public monic polynomial $F$ of polynomial degree has at least one linear root modulo $p$ while every irreducible factor modulo $q$ has degree at least $d$. These hypotheses imply a deterministic polynomial-time proper split. The solver needs only $N,E,F$. It can try polynomial lists for either auxiliary input.

Trial divide through $d$. Start with $G=F\bmod N$. For $c=0,\ldots,d-1$ replace $G$ by the monic polynomial gcd of $G$ and
$$
                    (X+c)^{E+1}-(X+c).
$$
Reduce modulo $G$ during binary powering. Run the Euclidean algorithm, checking each leading coefficient before normalizing a nonzero polynomial. A nonunit gives a proper factor by integer gcd. Otherwise the entire computation reduces to the corresponding monic gcd computation over every prime field, with equal degrees. This remains true when $N$ has repeated factors. The surviving linear root at $p$ persists even if it equals $-c$. Thus a positive degree must survive at $q$ as well unless a split has occurred.

Take a surviving root $\alpha$ in the algebraic closure at $q$. Its degree is at least $d$, so every $\alpha+c$ is nonzero and has $E$-th power one. The $2^{d-1}$ subset products of the first $d-1$ translates are distinct. They come from distinct monic polynomials of degree at most $d-1$ with distinct available linear factors. No nonzero difference of that degree can vanish at $\alpha$. This exceeds the $E$ possible roots of $X^E-1$. The contradiction proves the claim. The products serve only in the proof. The idea of counting many polynomials evaluated at roots is also used in [AKS](https://doi.org/10.4007/annals.2004.160.781) and [note 35](35-cyclotomic-separation.md).

## 2. A public family without polynomial gcds

Let $r$ be any polynomially bounded positive integer coprime to $N$, $G_r=(\mathbb Z/r)^\times$ and $H=\langle p\bmod r\rangle$. Suppose
$$
                         D=\operatorname{ord}_{G_r/H}(qH)\ge d.
$$
Then a proper split follows in polynomial time, with no knowledge of the residues of $p,q$. Enumerate $r$ and try $H=\langle a\rangle$ for each unit $a$. There is no need to recognize a qualifying choice before the trial.

Work in $(\mathbb Z/N)[X]/\Phi_r$. Form the elements
$$
       \theta_j=\sum_{a\in H}X^{ja},\qquad
       \theta(\lambda)=\sum_{j=0}^{r-1}\lambda^j\theta_j .
$$
All indices of $X$ may be reduced modulo $r$. At $p$, the $p$-power action fixes every $\theta_j$ because it permutes $H$. Thus $\theta(\lambda)$ evaluates in the prime field at every primitive root. The cyclotomic polynomial has distinct roots at both primes since they do not divide $r$.

At $q$, fix a primitive root $\zeta$ of order $r$. The vectors $(\theta_j(\zeta^u))_{0\le j<r}$ distinguish the cosets $uH$. Indeed they are the Fourier transforms of the coset indicator vectors, and the Vandermonde matrix on the $r$ distinct roots is invertible. Each pair rules out at most $r-1$ choices of $\lambda$ for which their scalar values would agree. There are fewer than $r^3$ exclusions. After trial division through $r^3$, testing $0\le\lambda\le r^3$ contains a separating choice. For it, the $q$-power orbit of each scalar value has length exactly $D$. The least $k>0$ with $x^{q^k}=x$ is the degree of $x$ over the prime field, by the finite field root description.

For each scalar and each translate $c$ of section 1 take the gcd of $N$ and **all coefficients** of
$$
                (\theta(\lambda)+c)^{E+1}-(\theta(\lambda)+c).
$$
Every coefficient vanishes at $p$. For some choice one does not vanish at $q$, by the same subset count at just one root. The coefficient gcd gives a proper split. Polynomial degree, number of choices and exponent bit length are all polynomial. The simple period $\theta_1$ can be tried first.

In particular, if $p-1\mid q-1$ and $N=pq$, this works with $E=N-1$. The condition $D\ge d$ is an additional hypothesis. The two-dimensional short-relation argument in note 35 does not imply it. A long relation $q\equiv p^a\bmod r$ can make $D=1$ even in the absence of short relations.

## 3. A quadratic tower and its internal control

Astra proposed the iteration $T(X)=X^2-2$. Take $F=T^{\circ k}(X)-t$ with $2^k$ the first power of two at least $d$. Suppose $t+2$ is a nonzero square at $p$ and a nonsquare at $q$, and $2-t$ is a nonsquare at both.

At $q$ the first quadratic is irreducible. If $\alpha$ is a root at level $j\ge1$ and that level is irreducible, the norm of $\alpha+2$ equals $T^{\circ j}(-2)-t=2-t$. Thus $\alpha+2$ is a nonsquare, giving the next doubling. At $p$ the roots of $Z^2-tZ+1$ lie in the split multiplicative group or the norm-one group of the quadratic extension according to the sign of $t^2-4$. The group order is $p+\chi_p(-1)$, with two-part exactly two. Take $y^2=t+2$ at $p$. The discriminant $y^2-4=t-2$ has the same sign as $t^2-4$, so $u+u^{-1}=y$ is soluble in that same group. Then $u^2+u^{-2}=t$, and the square $u^2$ has odd order. It has iterated square roots of all depths in the group. Taking their traces gives the required linear roots.

These signs already allow a simpler split. Test $t+2$ and $2-t$ directly with $E$ and successive halvings. A nontrivial full-power gcd wins. Otherwise $2-t$ is a nonsquare at both primes so its two orders expose any difference of $\nu_2(p-1)$ and $\nu_2(q-1)$. If these agree, $t+2$ exposes the sign difference. This construction validates the field argument without adding coverage over those two direct tests.

## 4. Arithmetic checks

[Thirteen semiprimes](period-powers.csv) gave a proper split using $\theta_1$, $c=0$, $E=N-1$. For each we selected the first qualifying odd prime $r$ using reference factors, and used the corresponding subgroup. This tests the public family's successful member. It skips preliminary trial division and exhaustive enumeration. The largest input has 82 bits. Each period's full predicted orbit was checked over **all** primitive roots at $q$ by computing gcds with $\Phi_r$ for each maximal proper suborbit. A total of 23,881 ordered coefficient decisions obtained from the split agreed with independent carry calculations, including 6,052 positive answers.

For $N=3317044064679887385961981$ all ordinary full and successively halved powers agree through prime base 41. At $r=673$ the period of a subgroup of size seven has degree 96 at $q$, and its $N$-th power minus itself has coefficient gcd $1287836182261$ with $N$. There is also a direct ordinary witness at 43. This is an illustration of two mechanisms on the same integer. It provides no lower bound on the search cost of the ordinary one.
