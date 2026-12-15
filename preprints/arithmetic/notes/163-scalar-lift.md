# Turning a short character reading into an integer factor

Research derivation • 14 December 2026

The coefficient decision needs a classical algorithm polynomial in $b=\operatorname{bitlength}(N)$. The complete progression calculation in [note 162](162-linked-characters.md) has a remaining $\log\log b$ in its time exponent. Keeping only a polynomial range for the shared exponent still has a consequence. The short residue left by that restriction works together with two independent divisibilities.

## 1. A polynomial-time theorem from $N$ alone

Let $N=pq$ for distinct odd primes $p<q$ with $q=1+t(p-1)$ for some integer $t\ge2$. Fix an integer $C\ge1$. For any squarefree $K\le b^C$ let $M$ be the product of some or all odd primes $r$ with $r-1\mid K$. Write $g=\gcd(p-1,M)$.

**Theorem.** A deterministic classical algorithm using only $N$ splits it whenever the full product for at least one such $K$ satisfies
$$
                       \boxed{t^2 g^3\le M^4.}                     \tag{1}
$$
The running time is polynomial in $b$ for fixed $C$. It suffices that $t\le\sqrt M$, uniformly in $g$. If $g=1$ the sufficient range extends to $t\le M^2$. For a specified subset of the conductors the same proof works with its own $M$. In fact adding an allowed prime to $M$ always improves $M^4/g^3$.

In particular there is a positive constant $c$ such that, for sufficiently large $b$, the polynomial-time conclusion holds on the whole progression family with
$$
                 t\le \exp\!\left(\exp(c\log b/\log\log b)\right).   \tag{2}
$$
This function eventually exceeds every fixed power of $b$ and is $N^{o(1)}$. To see the lower growth available for $M$, take $x=b^{C/2}$ in [Adleman, Pomerance and Rumely, Proposition 10](https://math.dartmouth.edu/~carlp/PDF/paper37.pdf#page=29). There is a squarefree $K\le b^C$ with at least $\exp(c'\log b/\log\log b)$ admissible primes, decreasing $c'>0$ to absorb the omission of 2. Each contributes at least $\log 3$ to $\log M$. Taking a smaller positive $c$ gives (2). A constant factor in the exponent of the inner exponential matters here. The statement is asymptotic and the enumeration can be expensive.

## 2. The short residue and two congruences

Use the ordinary tests of [note 115](115-period-classes.md), handling any split, then the prime-order character tests of [note 158](158-growing-periods.md) including the bounded-order argument of note 115. They are valid in this progression family with $E=N-1$, including for the small prime orders. Conductors in a pair are at most $(b^C+1)^2$. On the nonsplitting branch [note 162, section 1](162-linked-characters.md) with $A=1$ supplies at most $K$ candidates $c_0$ for the residue $p\bmod M$. Exclude a shared prime of $M,N$ by trial division. The case $M=1$ is immaterial to (1). Scan all squarefree $K$ in the stated range. No test needs $p$, $t$ or the true $g$.

On the correct residue branch, take $0\le c_0<M$ and write $p=Mx+c_0$. Directly check $c_0$ as a possible factor. We may now assume $p\ge M$ and $x>0$. Compute $g=\gcd(c_0-1,M)=\gcd(p-1,M)$ and $P_0=(N-1)/g$. Remove from $P_0$ every prime power supported on primes of $M/g$, by repeated gcd and division, obtaining $P$. Since $M$ is squarefree, none of the primes removed divides $p-1$. Thus
$$
        (p-1)/g\mid P,\quad P\le N/g,\quad
        \gcd(P,M/g)=1,\quad \gcd(P,N)=1 .
$$
The two linear tests for $x$ are
$$
 \begin{array}{c|c|c}
 \text{modulus}&\text{linear form}&\text{guaranteed divisor at }x\\ \hline
 N & Mx+c_0 & p\\
 P &(M/g)x+(c_0-1)/g &(p-1)/g .
 \end{array}
$$
Both leading coefficients are invertible in their respective rings. Normalize the forms to monic polynomials and omit a unit modulus. If $(p-1)/g=1$ one can simply check $g+1$.

## 3. Paying for the unknown quotient

Use real logarithms in a common base and abbreviate
$$
         n=\log N,\quad h=\log p,\quad
         u=\log M,\quad v=\log g,\quad \beta=h/n\le1/2 .
$$
Try dyadic upper bounds on $p$ and hence $x$ so the appropriate one has log radius at most $h-u+O(1)$. The mixed-agreement theorem in [note 30, section 2](30-mixed-residues.md) recovers $x$ if the following score exceeds that log radius up to an additive constant. Its guaranteed value is at least
$$
            \frac{h^2}{n}+\frac{(h-v)^2}{n-v}-O(1).
$$
Replacing $\log(p-1)$ by $\log p$ costs only a bounded amount since $n-v\ge n/2$. Subtract $h-u$ and use $z^2/y\ge2\beta z-\beta^2 y$ with $z=h-v,y=n-v$. The remaining margin is at least
$$
 \begin{aligned}
      &2h^2/n-h+u-(2\beta-\beta^2)v-O(1)\\
      &\quad=-\beta\log(q/p)+u-(2\beta-\beta^2)v-O(1)\\
      &\quad\ge -\tfrac12\log t+u-\tfrac34 v-O(1).
 \end{aligned}
$$
The final inequality uses $q/p<t$ and $0<\beta\le1/2$. Condition (1) makes the explicit terms nonnegative. The constant loss is covered by the endpoint subdivision in note 30. The same proof permits multiplying the right side in (1) by any fixed power of $b$. After recovering the factor, repeated quotient parities give every coefficient decision without expanding either target binomial.

For comparison, omitting the character residue by setting $M=1$ in the score leaves $-\beta\log(q/p)$ up to constants. This explains the particular role of the common scalar. We can afford to try the scalar when it is much smaller than the range of possible multipliers $t$.

## 4. Forcing the reconstruction branch

The [twelve generated products](scalar-inputs.csv) use $K=210$ and the seven conductors
$$
             3,\ 7,\ 11,\ 31,\ 43,\ 71,\ 211,\qquad M=4\,612\,994\,463 .
$$
All twelve have $M<t<12M$ and satisfy (1). They use $q\equiv p^a\bmod M$ for a unit $a$ modulo 210. Thus the two prime vectors have the same zero equations for every order. The data generation additionally required $t\mid W$ for $W=\operatorname{lcm}(1,\dots,256)$. We used $E=W(N-1)$ to make both base fields pass. This deliberately changes the exponent from the one in the asymptotic proof. The finite single-period readings were checked separately at both reference primes. This diagnostic does not assert that the small-order theorem for $N-1$ applies unchanged to an arbitrary multiple.

The [526 readings](scalar-readings.csv) contain 216 single tests and 310 pair tests. Their gcds were $N$ in 168 cases and 1 in 358, with zero proper divisors. Every zero reading agreed with the direct character value at both primes. Each group of readings reduced the unknown factor to powers of one $B$ of order 210. Exactly $\varphi(210)=48$ unit exponents were available per input. The [reconstruction records](scalar-roots.csv) show the first verified branch.

| Smaller factor width | Products | Recovery | Verified |
|---|---:|---|---:|
| 23–31 bits | 6 | Least residue and exact division | 6 |
| 43–63 bits | 6 | Two linear congruences in dimension eight | 6 |

For the largest example $N$ is
$$
 893597187677132736772894422866497371335103033121 .
$$
The readings give $B=3\,599\,926\,405$. At the twelfth unit exponent $z=47$, the residue is $B^{47}\bmod M$. The degree-seven polynomial in the table has scaled coefficient norm of bit length 228. Its required divisor has bit length 245. This forces an exact integer zero and returns $p=4\,611\,686\,018\,427\,723\,679$. All six certificates were verified by translating their coefficient vectors at both modular roots, with divisibility through multiplicity two. A second implementation built the 83 different minimal polynomials of the tested elements by small-prime interpolation and checked all 526 powers.

**Controls and scope.** On every one of the twelve examples the simpler gcd $\gcd(N,2^{N-1}-1)$ already gives $p$. Therefore this sample shows how to recover a factor when the specified family of character gcds gives no proper split. It provides no evidence of a speed advantage over the preliminary tests on these inputs. The theorem covers cases where the preliminary tests also fail, without assuming there are hard instances in the tested range. The generation and the successful finite branch use a public scale for $t$ in the lattice radius. The general proof enumerates the dyadic scales. See the [replay guide](REPLAY.md).

The [coefficient replay](scalar-decisions.csv) used all 162,540 ordered pairs of indices on the twelve inputs. The quotient-parity calculation at the reconstructed divisors agreed with a separate digit-carry calculation at the reference primes in all cases. There were 50,678 divisible products and 111,862 nondivisible products. The input lengths ran from 78 to 160 bits.

## 5. The unresolved scale

The multiplier bound from failure of the small ordinary bases is $t\le q^\delta$ for any chosen fixed $\delta>0$ after increasing the fixed polynomial cutoff. This is weaker than (2). Choosing $\delta$ tending to zero with $b$ in that proof would change the complexity. The gap remains even on the progression family between the polynomial guarantee here and the full $b^{O(\log\log b)}$ algorithm. Ordinary equal-width pairs of distinct primes do not satisfy this progression promise. A public exponent fixing the required field on arbitrary inputs is still missing.
