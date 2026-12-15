# A polynomial split when both shifted primes have smooth quotients

Research derivation • 14 December 2026

There is a way to avoid reconstructing the common scalar of [note 162](162-linked-characters.md) on a different promise family. It uses the part of $N-1$ forced by simultaneous readings. The key arithmetic gain is **a square of a prime for each detected prime**. The factor of two in the logarithm pays for both unknown quotients in an integer interpolation.

## 1. Result from the integer alone

Write
$$
 N=pq,\qquad 2<p<q\ \text{prime},\qquad
 u=\gcd(p-1,q-1),\qquad p=us+1,\qquad q=ut+1.
$$
Thus $1\le s<t$ and $\gcd(s,t)=1$. No value on the right is supplied. Let $b$ be the bit length of $N$. Fix positive integers $C,H$ and a nonnegative integer $K$. Call a prime $r\le b^C$ eligible when every exact prime power $\ell^j\Vert r-1$ has either $j=1$ or $\ell^j\le H$. In particular 2 and all primes with squarefree predecessor qualify. Put
$$
                     B=\prod_{r\mid st,\ r\ {\rm eligible}}r.
$$

**Theorem.** There is a deterministic classical algorithm, polynomial in $b$ for fixed $C,H,K$, that splits $N$ if
$$
                            st/B\le b^K .                                \tag{1}
$$
This includes squarefree $st$ supported on eligible primes, allowing both $s$ and $t$ to grow. It does not require $p-1\mid q-1$, distinct bit lengths, a supplied ratio, or knowledge of the support of $st$. The statement gives no density estimate. It does not prove polynomial time on all smooth quotients. Condition (1) controls the total missing multiplicity and the contribution from ineligible primes.

Use $Y=b^{\max(C,K,1)}$, $F=N-1$ and the factored $W=\prod_{\ell\le Y,\ \ell\ {\rm prime}}\ell^b$. Every prime of $st$ above $b^C$ divides $st/B$ and is thus at most $Y$. Since $st<N$, we have $st\mid W$. Sections 2 and 3 below need only this last hypothesis. In particular they give measurements even on some inputs for which (1) fails.

## 2. Forcing both ordinary subgroups into the same part

The exact identities are
$$
  F=u(tp+s)=u(sq+t),\quad
  \gcd(p-1,F)=\gcd(q-1,F)=u,\quad p-1,\ q-1\mid FW.
$$
Trial divide and use as one list all ordinary prime bases through $b^A$ for a sufficiently large fixed $A$. Apply [the simultaneous descent](171-effective-exponents.md). The first gcd is $N$ because both field orders divide $FW$. At $p$ the least multiplier divides $s$, and at $q$ it divides $t$. In the absence of a split the multipliers coincide. Coprimality forces **both multipliers to be one**.

Hence the generated subgroup at $q$ has order dividing $u$. For any fixed $\delta>0$, the elementary product estimate of [note 111, section 2](111-order-agreement.md), with a smaller loss and a sufficiently large $A$, yields for all sufficiently large $b$
$$
                 u>q^{1-\delta},\qquad p>q^{1-\delta},
                 \qquad s<t<q^\delta .                                  \tag{2}
$$
Here $q>\sqrt N$ absorbs the additive logarithmic loss. The choice of $\delta$ below depends only on the fixed conductor and index bounds. Bounded input lengths can use trial division. The asymptotic polynomial has very large fixed exponents.

## 3. A simultaneous membership test

Let $R\le b^{2C}$ be coprime to $N$. For an explicit subgroup $J$ of $(\mathbb Z/R)^\times$ of index $m$ either prime or at most $H$, we can split or determine a common answer to
$$
                         p\bmod R\in J,\quad q\bmod R\in J.
$$
In particular disagreement forces a split. A gcd with $R$ is tried first. In the application $R$ is a prime or a prime square and trial division handles every nonunit case.

For each test construct a list of $J$-fixed elements below and apply its own joint descent with $F,W$. At a prime inside $J$ every component belongs to the base field, so it passes the initial test. Unless there is a split, an initial gcd of 1 therefore means both are outside. If an inside prime exists and the gcd is $N$, the final multiplier $a$ divides $s$ or $t$, hence $a\le t$. If neither prime is known to be inside, it is necessary to justify a positive answer as well. This is addressed below.

**Large prime index.** At $m\ge256$ prime use the labeled list of [note 158, sections 2–4 and 6](158-growing-periods.md) with power bound 4. When $a\le t$ and $\delta<1/4$,
$$
                     Fa+1\le Nt<q^{2+\delta}<p^4.
$$
At an outside prime the class generates the quotient, so the one-orbit root count contradicts passage of the final power equations. This rules out disagreement.

**Bounded index.** Take $h=\max(H,255)$ and $1<m\le h$. Use the separately labeled shifts of [note 115, sections 2–3](115-period-classes.md). The conjugate bound, the polynomial bound on their nonzero norms, and the counting exponent $\gamma>0$ depend only on $C,h$. Trial division handles all nonunit shifts. At an outside $v=p$ or $q$, let $d>1$ be the order of $v$ modulo $J$. Products of the ratios $\alpha/\sigma_v\alpha$ give at least $v^\gamma$ distinct elements. This count uses (2) only to keep the bit length of $v$ a fixed fraction of $b$. If all final powers passed, these ratios would have exponent dividing
$$
             \gcd(Fa,S_d(v)),\qquad S_d(X)=1+X+\cdots+X^{d-1}.
$$
The second exponent follows by telescoping under Frobenius. In the first, the shifts are units. At $p$, $\gcd(u,S_d(p))\le d$ and
$$
 \gcd(tp+s,S_d(p))\ \Bigm|\ 
 \left|\sum_{i=0}^{d-1}(-s)^i t^{d-1-i}\right|\le d t^{d-1}.
$$
Multiply by $t^{d-1}$ before substituting $tp=-s$. The integer on the right is nonzero because $s<t$. At $q$ interchange $s,t$ in the substitution, keeping the same upper bound. For $a\le t$ there are at most $(d^2 t^d)^m$ possible ratio products by evaluation at the $m$ cosets. Taking $0<\delta<\min(1/4,\gamma/(4h^2))$ makes this less than $v^\gamma$ for sufficiently large $b$, a contradiction. Index one needs no test.

**A public cutoff is essential.** Neither $t$ nor the presence of an inside prime is known. Use the following actual decision rule. Choose a fixed rational $\delta$ as above and retain a positive answer exactly for initial gcd $N$ and final $a\le N^\delta$. Every inside prime still gives a positive answer on a nonsplitting run by (2). For an outside prime, redo the bounds with this cutoff. Now $Fa+1\le N^{1+\delta}<q^{2+2\delta}<p^4$ and the bounded-index upper bound is
$$
                    (d^2 t^{d-1} N^\delta)^m
                    \ \le\ (d^2 q^{(d+1)\delta})^m < v^\gamma .
$$
The same choice of $\delta$ suffices since $h(h+1)\le2h^2$ and $\log v>(1-\delta)\log q$. The comparison can be made with integer powers. This proves the common answer in every nonsplitting case, even if the initial gcd was $N$ with both primes outside. Merely checking the initial gcd would not justify that inference.

## 4. Why two levels give a square

For each eligible $r$, work first in the cyclic group $(\mathbb Z/r)^\times$. Test the kernels of its cyclic quotients of full prime-power indices $\ell^j\Vert r-1$. All indices are covered by section 3. The intersection of the kernels is the identity. Consequently the two primes either both equal 1 modulo $r$ or both fail that condition, unless there was a split. For $r=2$ the first level is automatic.

When both are 1, test the subgroup
$$
           \{z\in(\mathbb Z/r^2)^\times:\ z^{r-1}=1\bmod r^2\}.
$$
Its index is $r$, including at $r=2$. Indeed each nonzero residue modulo $r$ has a unique lift satisfying the equation, by the nonvanishing derivative. Among the residues $1\bmod r$ the sole such lift is 1. Include $r^2$ in $g$ on a positive answer, and multiply over all such successes, starting at 1.

If $r\mid st$, at least one prime is 1 modulo $r$. Agreement forces $r\mid u$. Now the extra copy in $s$ or $t$ makes at least one prime 1 modulo $r^2$. The second agreement forces $r^2\mid u$. This is the step that obtains a second copy from the first one. For all the accepted primes the two tests certify divisibility, regardless of where the prime originated. Hence
$$
                              B^2\mid g\mid u.                              \tag{3}
$$
No enumeration of the subsets dividing $s$ and $t$ is required.

## 5. The integer recovery and its exact logarithmic cost

The required public information is any $g\mid u$ such that $g\ge(st)^2/b^{2K}$, which follows from (1) and (3). Check $g\mid N-1$ and set
$$
 D=(N-1)/g,\qquad x=(p-1)/g,\qquad
              (N,X+g^{-1}\bmod N),\qquad (D,X).
$$
In the first monic polynomial only the constant coefficient is reduced modulo $N$. The moduli are coprime. The two gcds at $x$ equal $p$ and $u/g$, respectively. The second follows from $\gcd(p-1,N-1)=u$. Use dyadic guesses for $x$ up to $N$ and omit any unit modulus.

Use base-two logarithms and set $n=\log N$, $h_p=\log p$, $\beta=h_p/n<1/2$, $a_s=\log s$, $w=\log g$, $y=\log(u/g)$. Let $\mathcal S$ denote the score of [note 30, section 2](30-mixed-residues.md). Since $\log D\le n-w$, the inequality $y^2/(n-w)\ge2\beta y-\beta^2(n-w)$ gives
$$
\begin{aligned}
 \mathcal S-\log x
 &\ge h_p^2/n+2\beta y-\beta^2(n-w)-(h_p-w)\\
 &\ge -\beta\log(q/p)-2\beta a_s+(1-\beta)^2w-O(1)\\
 &\ge -\beta\log(st)+(1-\beta)^2w-O(1)\\
 &\ge -O_K(\log b).
\end{aligned}
$$
Here $y=\log(p-1)-a_s-w$, $q/p<t/s$, and $2(1-\beta)^2\ge\beta$ on this interval. The last step uses $w\ge2\log(st)-2K\log b$. The first dyadic scale above $x$ costs at most one more bit. Note 30 handles this logarithmic deficit by polynomially many translated intervals, with a polynomial search over the two multiplicities. Every root is checked by testing $gx+1$ as a proper divisor. This proves the theorem.

## 6. Arithmetic evidence and limits

The [eight certificates](two-sided-roots.csv) exercise the last step in isolation with $g=(st)^2$ supplied by construction. Both factors have the same bit length. The products range from 164 to 331 bits. In every row $g^4<N$. The smaller quotient ranges from 455 to 312455. These are examples with two nontrivial quotients. Seven certificates use dimension 16 and one uses dimension 12. In the latter both the observed norm and the divisibility bound have bit length 893. Their ratio, bound divided by norm, lies between 1.0121 and 1.0122. The exact inequality is strict.

The independent check expands the stored polynomial at each residue to verify divisibility of every required Taylor coefficient, then verifies the strict norm bound, exact integer vanishing and the recovered factor. Recursive Lucas tests verified the sixteen primes. The ordinary base-two gcd at $N-1$ was 1 in all eight rows. Descent at base two with $W=\operatorname{lcm}(1,\ldots,97)$ already split every row, seven while removing 3 and one while removing 5. Thus these are separate checks of the two steps. They give no evidence that the intervening character construction is practical, or that a lattice was necessary on these examples. See [replay instructions](REPLAY.md).

The proof removes the growing scalar search on the promised family by using $N-1$ directly. It leaves open the case of general rough quotients, high unsupported powers and arbitrary composites. The large uniform label constructions are asymptotic. The experiments do not establish a runtime improvement for typical inputs, historical priority or a formal verification.
