# Lowering an exponent until the hidden orders agree

Research derivation • 14 December 2026

A large public multiple can make a power test true at every prime divisor. That can hide a useful difference in the orders. There is a second problem with a large exponent. It can invalidate the degree bound in the root count of [note 158](158-growing-periods.md). One operation addresses both issues. The operation computes the least multiplier needed by a whole list of tests, or it splits the input.

The order calculation extends [note 111](111-order-agreement.md) to extension rings, zero values and a shared exponent containing unknown factors. Its use with a degree bound is important here. The underlying practice of removing known prime factors of an exponent is standard. See also the earlier discussion there of deterministic methods based on smooth numbers. These are research proofs with no claim of priority.

## 1. A simultaneous descent

Let $N$ be composite. Supply positive integers $F,W$ with a complete prime factorization of $W$. No factorization of $F$ is needed and $\gcd(F,W)$ can be large. Work with a finite list of elements $\alpha$ of finite free algebras over $\mathbb Z/N$, given with bases and efficient multiplication. Require that reduction modulo every prime $v\mid N$ gives products of fields. Cyclotomic algebras of conductor prime to $N$ have this property. The base ring itself works too.

For each $v$ define
$$
 L_v=\operatorname{lcm}_{\alpha,i:\,\alpha_i\ne0}
        \frac{\operatorname{ord}(\alpha_i)}
             {\gcd(F,\operatorname{ord}(\alpha_i))},
 \qquad
 G(a)=\gcd\bigl(N,\ \text{all coordinates of all }\alpha^{Fa+1}-\alpha\bigr).
$$
The index $i$ runs through field components at $v$. The empty lcm is 1. Neither the components nor their orders are inputs. For every positive $a$,
$$
                    v\mid G(a)\quad\Longleftrightarrow\quad L_v\mid a.       \tag{1}
$$
In a nonzero component cancel $\alpha_i$, and in a zero component there is no condition. This proves (1).

Start with $a=W$. If $1<G(a)<N$, return the proper divisor. If $G(a)=1$, no prime passes the entire list. Otherwise, for each prime $\ell\mid W$ try $G(a/\ell)$ while $\ell\mid a$. On a proper gcd stop with that divisor. On $N$ divide $a$ by $\ell$ and continue. On 1 move to the next prime without changing $a$.

**Conclusion.** If the initial gcd was $N$ and no split occurred, the final $a$ is exactly $L_v$ at **every** $v\mid N$. Indeed all $L_v$ divide the final $a$. For each prime left in it, removal failed with gcd 1 at an earlier multiple of $a$ with the same valuation at that prime. A successful removal at even one $v$ now would also have succeeded at that $v$ then. This proves equality. A discrepancy between a prime and a higher power of that prime can give a proper gcd as well. The proof requires no lifting hypothesis.

There are at most $1+\Omega(W)+\omega(W)$ gcd tests with multiplicity counted by $\Omega$ and distinct primes by $\omega$. Each uses repeated squaring. All costs are polynomial in the explicit input length and the algebra operations. For elements known to be units one may replace $\alpha^{Fa+1}-\alpha$ by $\alpha^{Fa}-1$.

## 2. A public multiple whose size can exceed any fixed power of the prime

**Theorem.** Fix an integer $D\ge1$. Suppose some proper prime divisor $p$ of $N$ satisfies
$$
                 p-1\mid FW,\qquad F\le p^D.                            \tag{2}
$$
Assume the bit lengths of $F,W$ are polynomial in $b=\operatorname{bitlength}(N)$, with $W$ factored as above. A deterministic proper split costs $b^{O(\log\log b)}$ bit operations. No numerical bound $W\le p^c$ for fixed $c$ is needed. A polynomial list containing one qualifying pair also works.

Try dyadic scales $S$ up to the first power of two at least $N$. Consider the scale $S/2<p\le S$. For each character kernel $H$ of prime index at least $32(D+2)+128$ used in [note 162, sections 1–3](162-linked-characters.md), take its separately labeled list with power bound parameter $D+2$. This includes kernels of the paired characters. The label construction and the preliminary trial divisions depend on the bound and the conductor, independently of the final exponent. Use the entire list for one joint descent.

* If $p\bmod r\in H$, all component values at $p$ lie in the base field. Thus $L_p\mid (p-1)/\gcd(F,p-1)$, which divides $W$. The initial gcd contains $p$. Unless a proper split occurs, the descent finishes with $a=L_p\le S$.
* If the descent started with gcd $N$ and ended without a split with $a\le S$, all the equations hold at $p$ with $T=Fa+1\le 2p^{D+1}+1\le p^{D+2}$ for $p\ge3$. If $p\bmod r\notin H$, its class generates the prime-order quotient. The single-orbit count in [note 158, sections 2–4 and 6](158-growing-periods.md) gives more than $p^{D+2}$ distinct roots of $Z^T-Z$ in one field, a contradiction. Even inputs are handled directly.

Consequently the conjunction of an initial gcd $N$ and a final multiplier at most $S$ is an exact membership test on the correct scale whenever no split occurs. The others can be discarded on any inconsistency. Now use note 162 to omit the bounded small orders, link the remaining directions, and enumerate the common scalar to recover $p^A$ as an integer. Here $A$ is the product of the omitted prime orders and is bounded in terms of $D$. The squarefree conductor parameter and its search cost are bounded there using the Adleman–Pomerance–Rumely result. A polynomial number of descents per character suffices, and every candidate divisor is checked against $N$.

For example choose $F=N-1$ and $W=\prod_{\ell\le b^C,\ \ell\ {\rm prime}}\ell^b$ for fixed $C$. Then (2) holds at any $p\ge N^{1/D}$ for which the part of $p-1$ supported above $b^C$ divides $N-1$. This uses only the input. It does not ensure such a $p$ exists. The extra size of $W$ disappears from the root count because only the final $a$ occurs there. [Note 172](172-two-sided.md) gives a polynomial consequence for two shifted primes.

## 3. Direct checks

In [40 small examples](effective-powers.csv) take $F=N-1$, $W=\operatorname{lcm}(1,\ldots,97)$ of bit length 136 and use the single unit $X+2$ modulo $\Phi_{r^h}$. All inputs are synthetic semiprimes. The two minimal multipliers are stored as Tp and Tq. Each was checked by powering at the proposed value and after removal of each of its distinct prime factors. The coefficient calculation was repeated using a different polynomial reduction. There were 287 gcd tests in the descent runs.

| Cases | Count | Initial gcd $N$ | Proper split on descent | Proper split immediately |
|---|---:|---:|---:|---:|
| Prime conductor, one residue outside the identity | 20 | 20 | 20 | 0 |
| Prime square, outside the identity at the second level, masked | 4 | 4 | 4 | 0 |
| Prime square, outside at the second level, unmasked | 8 | 0 | 0 | 8 |
| Both residues equal to 1 | 8 | 8 | 8 | 0 |

For $N=13493=103\cdot131$ and $r=13$, the residues are $-1,1$. Every prime-order character modulo 13 kills both since the element of order two lies in the kernels of the order-two and order-three characters. The generator test has $L_{103}=2652$ and $L_{131}=65$. The initial gcd is $N$. Removing powers of two eventually gives 131. This test uses the full algebra, and the example illustrates how a choice of generator can expose a difference invisible to those characters. The finite sample was selected to include masking and does not estimate a success probability.

As a control with no split, take $F=1$, the same $W$, and the ordinary base 2 modulo $2047=23\cdot89$. Both orders equal 11, and descent ends at 11. On $47081=23^2\cdot89$ the initial gcd is the whole input. Removing the prime 23 gives the proper gcd 2047. These checks also distinguish the joint exponent operation from a guarantee that a factor always emerges.

The coefficient tests are exact arithmetic checks. The asymptotic character lists of section 2 were not instantiated at these small sizes. See the [experiment instructions](REPLAY.md).
