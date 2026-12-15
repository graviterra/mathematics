# Decoding many possible residues without enumerating the shared exponent

Research derivation • 14 December 2026

The [linked reconstruction](162-linked-characters.md) determines residues of a prime factor up to a common exponent. One can retain **all** local choices at the same time. This gives a polynomial-time algorithm when the readings are sufficiently concentrated, regardless of the number of combinations. The degree cost depends on the actual order of the hidden prime at each conductor. In the examples below every individual reading leaves ambiguity.

## 1. The algorithm for the progression family

Suppose $N=pq$, $p<q$ distinct odd primes and $q=1+t(p-1)$ for $t\ge2$. Write $b$ for the bit length. Take any polynomial list of odd prime conductors $r\le b^C$ with $r-1$ squarefree, for fixed $C$. A conductor dividing $N$ immediately supplies a split for sufficiently large $N$. In all theorems below one can directly handle bounded inputs.

Use [note 158, section 5](158-growing-periods.md) for each prime $\ell\mid r-1$. It either splits the input or tells whether
$$
                      p^{(r-1)/\ell}=1\bmod r.
$$
Indeed this is precisely the zero test for a surjective character of order $\ell$. Therefore the product of the $\ell$ at which the test answers no is
$$
                     h_r=\operatorname{ord}_r(p).
$$
Only the squarefreeness of $r-1$ is needed to pass from these bits to the order. The modular power tests use $N$ globally. Their auxiliary information differs from the local predictors in [note 168](168-joint-readings.md).

Keep all $r$ with $h_r>1$, writing $\mathcal R$ for this set. Divide every prime power supported on these $r$ out of $N-1$ to get $D$. It is crucial that $p-1\mid D$, since no removed prime divides $p-1$. If $D=1$ there is no qualifying odd $p$. Use natural logs and define
$$
     A=\sum_{r\in\mathcal R}\frac{\log r}{\varphi(h_r)},\qquad
     \beta=\frac{\log p}{\log N}.
$$

**Theorem.** Deterministic polynomial bit time suffices whenever
$$
            A+\beta^2\log((N-1)/D)
                      \ge\beta\log(q/p)-C_0\log b                \tag{1}
$$
for any fixed $C_0\ge0$. In particular $A\ge\tfrac12\log t$ suffices. No test needs $p,q,t$ or $\beta$ as an input. The only enumeration of sizes is over polynomially many scales and multiplicities.

Use the following simultaneous tests for the integer $x=p$.
$$
\begin{array}{c|c|c}
 \text{modulus}&\text{monic polynomial}&\text{guaranteed divisor}\\\hline
 N & X & p\\
 D & X-1 & p-1\\
 r\in\mathcal R & \Phi_{h_r}(X) & r
\end{array}
$$
Here $\Phi$ denotes a cyclotomic polynomial. Because $h_r\mid r-1$, its roots in the prime field are exactly the elements of order $h_r$. One can instead use the product of the linear factors with those residues as integer representatives. All moduli in the table are pairwise coprime.

The [mixed agreement calculation](30-mixed-residues.md) gives the sufficient score
$$
           \frac{(\log p)^2}{\log N}
       +   \frac{(\log(p-1))^2}{\log D}+A
            \ \ge\ \log p-O(\log b).                             \tag{2}
$$
The notation on the right permits a specified fixed multiple of $\log b$ as slack. To check the implication from (1), put $n=\log N$, $u=\log p$ and $v=\log D$. Replacing $\log(p-1)$ by $u$ costs a bounded amount since $D\ge p-1$. Then
$$
        \frac{u^2}{n}+\frac{u^2}{v}-u
        =-\beta\log(q/p)+\frac{u^2(n-v)}{nv}
        \ge-\beta\log(q/p)+\beta^2\log((N-1)/D).
$$
Also $q/p<t$, $\beta<1/2$.

For clarity about the number of tests, in dimension $n_0$ use multiplicity $\lfloor n_0/\varphi(h_r)\rfloor$ at $r$. For the first two rows try all multiplicities through $n_0$. The desired choices are the floors of $n_0$ times the two respective agreement fractions. With these choices the proof of note 30 loses at most a constant times $\sum_j d_j\log M_j$ before dividing by $n_0$, using degree $d_j$ and modulus $M_j$ for each row type. Explicitly the contribution of a row of log agreement $g$ is
$$
     m g-\frac{d\log M}{2n_0}(m^2+m)
       \ge\frac{n_0g^2}{2d\log M}
                    -\frac{d\log M}{2n_0}-\frac{\log M}{2}.
$$
Choosing $n_0$ a sufficiently large multiple of one plus that sum and subdividing each dyadic search interval by a fixed polynomial factor gives the strict norm inequality there. The number of rows to generate, their degrees and coefficient lengths are polynomial. The number of distinct residue assignments is absent from the running time. Every proposed root is checked by division.

## 2. Combining this with a short shared exponent

One can choose a squarefree $K\le b^C$ and obtain the normalized directions at the orders dividing $K$ by the pair tests of note 158. Scan the common units modulo $K$, using just one for $K=1$. The correct choice determines the exact coordinates at those orders. At the others retain the zero flags. For the correct branch the local candidate count becomes
$$
             d_r=\prod_{\substack{\ell\mid h_r\\ \ell\nmid K}}(\ell-1).
$$
This follows from the cyclic group of squarefree order $r-1$. List the admissible residues at each individual $r$ by checking the character conditions. Use their monic product in the last line of the table. Formula (1) now uses $d_r$ in place of $\varphi(h_r)$. All eligible conductors may be used even when $r-1$ does not divide $K$. Incorrect branches can be discarded on inconsistency or lack of a verified divisor.

The omitted $h_r=1$ are also useful. Put $g=\prod_{h_r=1}r$. Try $p=g+1$ directly. Otherwise write $p=1+gx$, use $D/g$ in the second row with polynomial $X$, and use the normalized $1+gX$ in the first row. Translate all other candidate sets by the same invertible affine substitution at their own primes. The sufficient score becomes
$$
 \frac{(\log p)^2}{\log N}
 +\frac{(\log((p-1)/g))^2}{\log(D/g)}
 +\sum_{h_r>1}\frac{\log r}{d_r}
       \ \ge\ \log(p/g)-O(\log b),
$$
where a unit modulus contributes zero. The case $D/g=1$ has already been checked. This combines partial candidate information with the two integer agreements of [note 163](163-scalar-lift.md).

A particularly useful quantity is the total log weight of a *repeated order*, $W_h=\sum_{h_r=h}\log r$. Setting $K=h$ turns all these readings into exact residues in the same trial. Thus for polynomially bounded conductors one order with $h>1$ and $W_h\ge\tfrac12\log t$ suffices. [Note 170](170-orientation-moments.md) proves a converse up to subpower factors for a worst-case model of separate predictions from the directions.

## 3. What transfers to arbitrary composites

Let $N$ be composite. Suppose a proper odd prime divisor $p$ has $p-1\mid E$, where $E$ is public, coprime to $N$, and of polynomial bit length. At conductors where the zero flags are available, the construction uses $E$ in place of $N-1$. Only positive evidence excluding $p=1\bmod r$ is needed before stripping a conductor. For any known nonempty sets $S_r\subseteq(\mathbb Z/r)^\times$ containing $p\bmod r$ and excluding 1, remove the supported prime powers from $E$ to get $D$. The same polynomial proof gives the sufficient criterion
$$
    \frac{(\log p)^2}{\log N}+\frac{(\log(p-1))^2}{\log D}
                  +\sum_r\frac{\log r}{|S_r|}
               \ge\log p-O(\log b).                                \tag{3}
$$
A polynomial list of candidate exponents or sets works when one choice is correct. When $E+1\le p^F$ for fixed $F$, [note 162](162-linked-characters.md) supplies the individual prime-index tests at $\ell\ge32F+128$. Leave untreated coordinates unrestricted at cost $\ell$ each rather than guessing them separately. Even without this size bound one can test prime indices $\ell\ge1+\operatorname{bitlength}(E)$ by the shifted period argument in [note 114](114-extension-degrees.md). At $p$ outside a prime-index kernel a moved period has degree $\ell$ in the relevant finite field. Choosing all the spanning periods and the stated shifts therefore forces at least one failure there. At $p$ inside, all pass. The gcd procedure either splits or tells which case holds. Trial division removes the small characteristics needed in that proof.

Even when no $E$ is known, remove the second row and require $(\log p)^2/\log N+\sum_r(\log r)/|S_r|\ge\log p-O(\log b)$. This is a reconstruction statement. Generating suitable sets or the required exponent for every input is still open.

## 4. Finite tests and controls

The [six inputs](order-probes.csv) were designed to give both primes the same order at each listed conductor. They range from 144 to 201 bits. For this diagnostic we used the public exponent $(N-1)\operatorname{lcm}(1,\ldots,79)$ to make both base fields pass. All the chosen $t$ divide that least common multiple. The membership experiment used one period per test and the enlarged exponent. Its correctness was checked on the actual examples independently of the asymptotic construction for $N-1$.

* The 66 conductor readings used 196 prime-index powers. There were 111 identity and 85 nonidentity results with no proper gcd. A separate evaluation with orbit multiplication and the two reference primes confirmed the results.
* Every conductor left at least two residues. All six [joint lattice certificates](order-roots.csv) used dimension 12. The margins in bit length between required divisor and scaled coefficient norm were 43, 49, 23, 60, 66 and 70. All six polynomials vanish at the intended divisor and satisfy every modular Taylor condition.
* At the same dimension, [66 single-conductor runs](order-controls.csv) and six runs with only the two integer tests after pruning gave zero hits at the target. Three of the pruned controls and one single-conductor control had positive leading score margins. A leading margin does not guarantee a particular finite dimension.
* Every ordinary base-two gcd at $N-1$ already returned the desired factor. These examples test a mechanism under a chosen diagnostic exponent. They provide no evidence of beating ordinary preliminary tests on these inputs. The conductors and successful dyadic scales were selected during construction. The theorem permits using the full polynomial list and trying all scales.

The [replay guide](REPLAY.md) gives the generation, measurement, lattice and independent checks. There is no proof here that (1) or (3) holds universally. No formal verification or historical priority is claimed.
