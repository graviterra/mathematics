# Recovering a common direction for small power characters

Research derivation with Astra Ultra • 14 December 2026

Fix $N=pq$, odd primes $p<q$, with $p-1\mid q-1$. The user supplies only $N$. Astra observed that a nonsplit power test in a quadratic algebra can tell us the sign at a hidden prime in this family. We extend this to **any fixed index** in a cyclotomic group and then to a collection of such tests. For the combination step compare the logic of choosing an extra comparison after an initial reading in the TetraStereo note on matched sign probes.

## 1. A test of subgroup membership

For fixed $C,h$, take $r\le b^C$ coprime to $N$ and an explicitly given subgroup $H$ of $(\mathbb Z/r)^\times$ of index $m\le h$. There is a deterministic algorithm, polynomial in $b$ for fixed $C,h$, that either splits $N$ or returns the correct answer to

$$
                           p\bmod r\in H.
$$

Moreover if $p\bmod r\in H$ but $q\bmod r\notin H$, it splits $N$. Each test is implementable with residue arithmetic, polynomial powering and gcds. The claim is uniform in $r,H$ within these bounds. The successful tests do not require a degree exceeding the bit length of the exponent as in [note 114](114-extension-degrees.md).

Write
$$
             q=t(p-1)+1,\qquad E=N-1=(p-1)(tp+1)=(p-1)(q+t).
$$
Here $t\ge2$. Trial divide and test ordinary prime bases through $b^A$ with $E$ for a sufficiently large fixed $A$. The full powers are one at $p$. Unless there is a split, the order of the subgroup generated at $q$ divides $\gcd(q-1,E)=p-1$. By [note 111, section 2](111-order-agreement.md), for any fixed $\delta>0$ we can choose $A$ so that for sufficiently large $b$
$$
                 p-1\ge q^{1-\delta},\qquad t\le q^\delta .
$$
Use the estimate there with a smaller loss to absorb the polynomial factors. The choice of $\delta$ will be made last. All bounded exceptional lengths can use trial division.

## 2. A period with bounded conjugates

Suppose $m>1$. Write $G=(\mathbb Z/r)^\times$ and choose a complex primitive $r$th root $\zeta$. As in note 114, use the $H$-invariant periods $\theta_j=\sum_{a\in H}\zeta^{ja}$ for $0\le j<r$. There is an effective integral combination $\theta$ with coefficients between 0 and $m^2$, taking distinct values on the $m$ cosets. Start at zero and add one period at a time. At each step preserve every already distinct pair, and separate every still equal pair distinguished by the new coordinate. At most one coefficient per pair is forbidden. Equality of two algebraic values is tested by reducing their difference modulo $\Phi_r$. The Fourier argument in note 114 proves that all cosets are eventually distinguished.

All conjugates of $\theta$ are bounded by $m^2r^2$, and
$$
        f(Z)=\prod_{uH\in G/H}(Z+\sigma_u\theta)
$$
is monic integral of degree $m$. Here $\sigma_u$ sends $\zeta$ to $\zeta^u$. The product is fixed under every cyclotomic automorphism and has algebraic integer coefficients. Its nonzero discriminant, and the heights of all its coefficients, are bounded by fixed polynomials in $b$. These facts also follow by computing the product and discriminant in the cyclotomic presentation. We use the classical [cyclotomic Galois group description](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf).

## 3. Many distinct small products

We need a polynomial list of $\alpha=\theta+c$, with integral $c$ of polynomial magnitude, from which we can select at least $b^3$ elements for the proof. For any $s\in G$ outside $H$, products of subsets of their ratios $\alpha/\sigma_s\alpha$ must be distinct in characteristic zero.

Here is one construction. Take $J=\lceil b^5\rceil$ and an integer $B$ larger than $r,J,|\operatorname{disc} f|$, of polynomial magnitude. Choose a prime $B'>1+r(B+J)$ by enumeration. The elementary prime count ensures polynomial magnitude. For $i=B+1,\ldots,B+J$ ask for a prime
$$
                      l_i\equiv 1+ri\bmod rB'.
$$
Each residue is a unit because it is one modulo $r$ and strictly between zero and $B'$. The classes are distinct and every positive representative exceeds $B$. By [Linnik's theorem](https://www.impan.pl/shop/publication/transaction/download/product/83078#page=1) the least primes have polynomial magnitude. All searches can be done by enumeration. No density estimate for a varying progression is used.

At each $l_i$ take a primitive $r$th root and choose $0\le c_i<l_i$ so $\theta+c_i$ vanishes there. The conjugate values remain distinct by the discriminant. Thus $\sigma_s(\theta+c_i)$ does not vanish there. The norm $f(c_i)$ is nonzero because $m>1$ and the conjugates are distinct. Its absolute value is polynomial in $b$. Each such norm is divisible by at most $O(\log b)$ of the selected primes. Make two indices adjacent if either prime divides the other norm. Every induced subgraph has average degree $O(\log b)$ by counting directed incidences. Repeatedly retain a minimum-degree vertex and discard its neighbors to obtain at least $b^3$ indices for sufficiently large $b$. At a prime belonging to just one of two subsets, the cross products of the two ratios have different vanishing behavior. This proves distinctness. Trial division can cover all prime factors of the polynomial-sized norms.

Fix $B_0$ large enough that every conjugate of every selected $\alpha$ has absolute value at most $b^{B_0}$. At $v=p$ or $q$, compare products of exactly
$$
                     k=\left\lfloor\frac{\log v}{4B_0\log b}\right\rfloor
$$
ratios in $\mathbb F_v[X]/\Phi_r$. An equality would put their nonzero integral cross difference in $v\mathbb Z[\zeta]$. Every complex conjugate of the difference has magnitude at most $2b^{2B_0 k}<v$. Its nonzero integral norm could not then be divisible by $v^{\varphi(r)}$. Therefore the products remain distinct. As $k\le b$, their number is at least $(b^3/k)^k\ge v^\gamma$ for some fixed $\gamma>0$ depending only on $h,C$ and sufficiently large $b$ in the present range $p-1\ge q^{1-\delta}$, $\delta<1/2$. One can take $\gamma=1/(4B_0)$ by increasing the starting bit length. The products are counted only in the proof.

## 4. What the full power reveals

Test whether $\alpha^E=1$ by a coefficient gcd with $N$ for every selected $\alpha$. Suppose $s=v\bmod r$ lies outside $H$, with order $d>1$ in $G/H$. If all powers passed at $v$, the group of ratios in section 3 would have exponent dividing both $E$ and
$$
                         S_d(v)=1+v+\cdots+v^{d-1}.
$$
Indeed the $v$th power acts as $\sigma_s$, and the product of the successive conjugate ratios telescopes. The group is detected by evaluation at $m$ cosets over an algebraic closure. Each coordinate has at most $\gcd(E,S_d(v))$ possible values.

At $p$, $\gcd(p-1,S_d(p))\le d$ and the gcd with $tp+1$ divides $|S_d(-t)|$ by multiplying the sum by $t^{d-1}$ and substituting $tp=-1$. At $q$, $p-1\mid q-1$ and $q+t$ plays the same role by direct substitution. Since $t\ge2$, $S_d(-t)\ne0$. In either case the group therefore has size at most
$$
                       (d^2 t^{d-1})^m.
$$
Choose $0<\delta<\min(1/2,\gamma/(4h^2))$. This upper bound is smaller than $v^\gamma$ for large inputs, a contradiction. The constants for the periods and the norm bound were chosen independently of $\delta$.

At $p$ inside $H$, all the elements evaluate in the prime field and all pass, since $p-1\mid E$. Consequently, after any proper split is taken, *all* full gcds equal $N$ exactly when $p$ belongs to $H$. If $q$ lies outside while $p$ lies inside, some gcd necessarily splits. The argument does not assume a converse at $q$ inside $H$.

## 5. Pairing the measurements

For a fixed prime $l$, take polynomially many explicitly computable homomorphisms $\chi_i$ from units of moduli at most $b^C$ to the additive group $\mathbb F_l$. Write $x_i=\chi_i(p)$ and $y_i=\chi_i(q)$. First test the individual kernels. If $x$ is nonzero, choose any detected nonzero coordinate $x_j$ and test the kernels of $\chi_i-a\chi_j$ for $a\in\mathbb F_l$ on the least common multiple of the two moduli. It is at most $b^{2C}$. Each index is at most $l$. Without a split we recover every $x_i/x_j$ as the unique zero answer. A trivial character simply yields its guaranteed membership.

Furthermore any tested equation true of $x$ must also hold for $y$, or the tests split the input. Thus $y$ is proportional to $x$, with $y=0$ if $x=0$. The public vector $\chi(N)=x+y$ determines the line whenever it is nonzero. The tests leave a common scalar ambiguous in general. One calibrated nonzero value fixes that scalar. For $l=2$ it is already fixed.

## 6. Tests of the implication

[The finite check](period-classes.csv) uses eleven semiprimes, the orders 2, 3, 5 and three prime conductors per order. It tries the simple period of each kernel, with the power comparison $\theta^N=\theta$ to allow zero evaluations. This is a single candidate per kernel. The large collection of shifts in the theorem was unnecessary in this sample. Of 330 tests, 94 split. No membership at $p$ was misclassified. In 32 tests a pair gave a proper split at $p$ with both constituent characters nonzero there. The individual kernels alone did not contain $p$ in these cases. A split by another mechanism on an individual kernel is possible.

The theorem has two important restrictions. The divisibility $p-1\mid q-1$ is assumed. Index $h$ is fixed independently of $b$. A uniform extension to indices growing with the input, or a general supplier of usable exponents, has not been proved.
