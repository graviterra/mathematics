# One prime with an arbitrary cofactor

Research derivation • 14 December 2026

The ordinary order argument in [note 172](172-two-sided.md) used coprimality between two quotients. There is a stronger identity valid for every composite, including repeated prime factors. It permits a polynomial split on a family for which only one side has a smoothness condition. In particular the other side can be composite.

## 1. A universal cancellation

Let $F=N-1$ and for each prime $v\mid N$ define
$$
                  s_v=\frac{v-1}{\gcd(v-1,F)}.
$$
Then
$$
                            \boxed{\gcd_{v\mid N} s_v=1.}                \tag{1}
$$
Indeed if a prime $\ell$ divided every $s_v$, every $v$ would equal 1 modulo $\ell^{1+\nu_\ell(F)}$. Their product with multiplicities would too. That contradicts the valuation of $N-1$. This works even if the only prime divisor is repeated.

A useful consequence applies to **any** list of ordinary integer bases. In [the joint descent](171-effective-exponents.md) with this $F$ and any positive factored $W$, the local minimal multiplier at $v$ divides $s_v$ because all nonzero values are in the prime field. Thus on a run starting at gcd $N$ without a proper split, the final multiplier must be 1. In particular, if $s_p\mid W$ at even one prime divisor $p$, the initial gcd contains $p$. Either there is a proper split or the entire list passes at exponent $F$ itself modulo $N$, including repeated factors. For unit bases the equation is $z^F=1$.

This gives an unconditional alternative for an arbitrary composite. If a unit base fails at $F$, descent either gives a proper factor or certifies that **no** $s_v$ divides the chosen $W$. For $W$ containing all prime powers through a smoothness bound with exponent $b=\operatorname{bitlength}(N)$ per prime, the latter outcome excludes smoothness of every $s_v$ at that bound. It is not a proof that an efficient choice of $W$ always covers one of them. For example $N=47\cdot59$ has $s_{47}=23$ and $s_{59}=29$. A bound of 13 misses both even though their gcd is 1.

## 2. An integer recovery estimate using just one side

Write $N=pq$ with $p$ prime, $q>1$ arbitrary. Set
$$
   u=\gcd(p-1,F)=\gcd(p-1,q-1),\qquad s=(p-1)/u,\qquad t=(q-1)/u.
$$
The order of $p$ and $q$ by size is irrelevant. Suppose we know $A\mid p-1$. Compute
$$
         g=\gcd(A,F),\quad h=A/g,\quad D=F/g,\quad x=(p-1)/A.
$$
We have $g\mid u$ and $\gcd(x,D)=u/g$. For the second assertion use
$$
            \gcd(hx,D)=\gcd((p-1)/g,F/g)=u/g,\qquad \gcd(h,D)=1.
$$
A nonunit $A$ modulo $N$ gives a proper divisor since $A<N$. Otherwise the two monic tests $(N,X+A^{-1}\bmod N)$ and $(D,X)$ give gcds $p$ and $u/g$. Omit a unit modulus.

Let $n=\log_2 N$ and $z=\log_2 p$. With all other logarithms also binary, $y=\log(u/g)$ satisfies
$$
            y=\tfrac12(n-\log(st))-\log g+O(1)
$$
by $u^2st=(p-1)(q-1)$. Applying $y^2/\log D\ge y-(\log D)/4$ in [note 30](30-mixed-residues.md), we obtain
$$
\begin{aligned}
  \mathcal S-\log x
  &\ge z^2/n-z+\log A+y-(n-\log g)/4\\
  &\ge \frac{(z-n/2)^2}{n}+
              \tfrac14\log g+\log h-\tfrac12\log(st)-O(1).
\end{aligned}
$$
The zero contribution at $D=1$ obeys the same bound since then $y=0$. Therefore polynomial recovery follows whenever
$$
                        \boxed{\sqrt g\, h^2\ge st/b^K}                 \tag{2}
$$
for fixed $K$. Try dyadic scales up to $N$, apply the polynomial-slack result of note 30 and verify every proposed $Ax+1$. This calculation distinguishes a prime power known to divide both shifted factors from one that is known at the chosen prime and is coprime to the remaining modulus. Their logarithmic contributions in this score differ by a factor of four. Identity (2) is sufficient and leaves a further nonnegative term for unequal sizes.

## 3. A polynomial-time supplier for (2)

Fix positive integers $C,H$ and a nonnegative integer $K$. Call a prime $r\le b^C$ eligible if every odd exact prime power $\ell^j\Vert r-1$ has $j=1$ or $\ell^j\le H$. The 2-part is unrestricted. Define
$$
 B_1=\prod_{\substack{r\mid s,\ r\nmid u\\r\ {\rm eligible}}}r,
 \qquad
 B_2=\prod_{\substack{r\mid s,\ r\mid u\\r\ {\rm eligible}}}r .
$$

**Theorem.** A deterministic polynomial-time algorithm given $N$ alone finds a proper divisor if at least one prime $p\mid N$ satisfies
$$
           s\text{ is supported on primes through }b^C,\qquad
                          st\le b^K B_1^2 B_2 .                         \tag{3}
$$
There is no primality condition on $q=N/p$ and no smoothness condition on $t$. For instance a squarefree $s$ on eligible primes coprime to $u$ suffices when $t\le b^K s$. This includes $p$ larger than the cofactor. No density assertion is intended.

**Proof.** Handle even inputs, squares and bounded inputs directly. Set $W=\prod_{\ell\le b^C,\ \ell\ {\rm prime}}\ell^b$. Then $s\mid W$ and $p-1\mid FW$. By (3), $t\le b^K s$ and hence $q\le b^K p$. In particular $\log p$ is at least a fixed positive fraction of $b$ for sufficiently large inputs. Apply section 1 to the ordinary prime bases through $b^{A_0}$ with trial division. If no split occurs, their subgroup at $p$ has order dividing $u$. The product count of [note 111](111-order-agreement.md) gives $u>p^{1-\delta}$, hence $s<p^\delta$ and $t<p^{2\delta}$ for sufficiently large inputs, by choosing $A_0$ sufficiently large for any desired fixed $\delta>0$.

We can now determine membership **at $p$ alone** in every prime-index or bounded-index subgroup needed in note 172. To specify the changes precisely, apply a joint descent to each labeled list. If the initial gcd is 1, report outside. On a proper split return that divisor. Otherwise report inside exactly if the final multiplier $a\le N^\delta$. For an inside $p$ the local minimum divides $s$, so the rule is correct. To check the converse, take $\delta<1/4$. Then $N\le b^K p^2$ implies $N^\delta\le p^{3\delta}$ for large lengths and $Fa+1\le N^{1+\delta}<p^4$. At prime index at least 256 the single-orbit count of [note 158](158-growing-periods.md) rules out an outside $p$. For $1<m\le h_0=\max(H,255)$ use [note 115](115-period-classes.md) with its fixed product exponent $\gamma>0$. For outside order $d>1$ the bound in note 172 at $p$ becomes
$$
 \left(d^2\max(s,t)^{d-1} a\right)^m
                 \ \le\ \left(d^2p^{(2d+1)\delta}\right)^m<p^\gamma
$$
on taking $0<\delta<\min(1/4,\gamma/(4h_0^2))$ and sufficiently large $b$. The nonzero sum used in that bound requires $s\ne t$, automatic after squares. This argument does not test a field at $q$ or require its existence.

To recognize $p=1\bmod r$ at an eligible prime, intersect the kernels of the odd prime-power characters just handled with the 2-power kernel of [note 173, section 1](173-calibrated-layers.md). For the latter, try $\nu_2(p-1)$ through $b$ once globally with $E=FW$. The remaining construction is on the correct branch. When the residue is 1, use the index-$r$ lift of note 172 to test equality to 1 modulo $r^2$ at $p$ only. Include $r$ in $A$ once if the first test passes, twice if both pass. The product therefore divides $p-1$.

For $r\mid B_1$, $r\nmid F$ by $F=u(tp+s)$ and $p=1\bmod r$, so $r\mid h$. For $r\mid B_2$, $r^2\mid p-1$ and $r^2\mid A$. If $r^2\mid g$ it contributes at least $r$ to $\sqrt g$. Otherwise it contributes at least $r^2$ to $h^2$. All other contributions are nonnegative in logarithms. It follows that $\sqrt g\,h^2\ge B_1^2 B_2$, proving (2). All branches run in polynomial time for fixed parameters. Only directly verified proper divisors are accepted.

## 4. Census and boundary

[The census](joint-denominators.csv) covers all 82,016 odd composites through 200000 and their 210,613 distinct prime incidences. For a finite check use cutoff 13 and $W=(2\cdot3\cdot5\cdot7\cdot11\cdot13)^{18}$. At base two, 56,736 inputs split at the initial gcd and 22,382 split during descent. On 106 inputs the whole power passed at multiplier one. On 2,792 the initial gcd was 1. Every one of the 79,192 inputs with at least one $s_v\mid W$ avoided that last outcome.

For the stronger condition $st\le B_1^2 B_2$ with this cutoff, 4,751 prime incidences qualified after excluding $p=q$. There were 2,320 with composite $q$, of which 637 had $t$ containing a prime greater than 13. For example $1505=43\cdot35$ has $(u,s,t)=(2,21,17)$. Ordinary descent already splits this example. On 35 qualifying incidences the base-two descent ended in agreement, including 11 with composite $q$. For example $30121=331\cdot91$ has $(u,s,t)=(30,11,3)$ and the cutoff gives $A=330$, $g=30$, $h=11$.

In this census the prime factors supply ground truth for the conditions, $A$ and the score check. The actual descent uses only the input. Independent order calculations reproduced the table. This does not benchmark the large character lists or the full recovery algorithm. See [the replay record](REPLAY.md).

The universal conclusion is the cancellation (1) and its split-or-exclusion consequence. The supplier theorem still needs (3). In particular it neither forces smooth shifted quotients nor completes a factorization recursively if a composite cofactor fails all available conditions. No unconditional polynomial-time algorithm for the universal decision problem follows.
