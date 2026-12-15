# Reading a chosen prime through a calibrated exponent

Research derivation • 14 December 2026

[Note 172](172-two-sided.md) used a measurement giving the same answer at both primes unless the gcd split them. A second kind of measurement is possible. **Two different exponents can read the two primes separately even if neither gcd gives a factor.** These readings also give a quadratic interpolation condition when the identity of the prime is discarded.

## 1. A test that targets one prime of a general composite

Let $v$ be a prime divisor of $N$ with $v-1\mid E$. The public positive integer $E$ may have any polynomial bit length. Let $r$ be a prime of polynomial magnitude coprime to $N$ and let $\ell^j\mid r-1$ for a prime $\ell\mid v-1$. Check $\gcd(N,\ell)$ first. For now assume we know only the calibration $a=\nu_\ell(v-1)$ in addition to the public inputs. Define
$$
             E_a=E\,\ell^{a-\nu_\ell(E)}.
$$
Then $v-1\mid E_a$ and $E_a/(v-1)$ is a unit modulo $\ell$. Use integer division when reducing the exponent. An invalid guess with $a>\nu_\ell(E)$ can be skipped.

Choose a generator modulo $r$ and let $f$ denote the discrete logarithm modulo $\ell^j$ in that generator. A table through $r-1$ suffices. The aim is to decide $f(v)=0$. Test the successive reductions of $f$, beginning with the quotient of size $\ell$. At step $i$ write $f_i=f\bmod\ell^i$ and suppose $f_{i-1}(v)=0$, vacuously at $i=1$. Use the free algebra
$$
             A_N=(\mathbb Z/N)[X,Y]/(\Phi_r(X),\Phi_\ell(Y)).
$$
With $z$ running over nonzero residues modulo $r$ put
$$
 \theta_c=\sum_{f_i(z)=c} X^z,\qquad
 \alpha_i=\sum_{k=0}^{\ell-1}Y^{-k}\theta_{k\ell^{i-1}}.
$$
Use $Y^\ell=1$ for the negative exponents. Write $f_i(v)=d\ell^{i-1}$ modulo $\ell^i$. Since $v=1\bmod\ell$, Frobenius fixes $Y$ and shifts the indicated cosets by $d$ places. Consequently
$$
                   \alpha_i^v=Y^d\alpha_i\quad\text{in }A_v.
$$
The element $\alpha_i$ is nonzero. The powers $X,X^2,\ldots,X^{r-1}$ are a basis since $X$ is a unit and the unshifted powers are a basis. Each displayed term has a disjoint support in this basis with unit coefficients. For $d\ne0$ the element $Y^{d E_a/(v-1)}-1$ is a unit in $A_v$, since every primitive $\ell$th root has order $\ell$ there. Thus, without cancelling $\alpha_i$,
$$
 \alpha_i^{E_a+1}-\alpha_i
   =(Y^{d E_a/(v-1)}-1)\alpha_i=0
                 \quad\Longleftrightarrow\quad f_i(v)=0.                 \tag{1}
$$
A gcd with all coefficients and $N$ gives a factor, or it is $N$ for yes and 1 for no. On the first no stop the test for that prime and character. The calculation at another prime does not have to satisfy the induction hypothesis. That observation is what permits a separate measurement for each chosen prime.

This is a resolvent for a cyclic group, with the root of unity carried symbolically. The calibration makes every nontrivial shift visible. The index $\ell^j$ can grow all the way to $r-1$. The number of steps is logarithmic in $r$, and the dimension of the displayed algebra is $(r-1)(\ell-1)$. The case $\ell=2$ uses $Y=-1$ and works for every odd $v$. For a fixed finite set of primes $\ell$ dividing $v-1$, try their valuations from 1 to $b$, where $b$ is the bit length of $N$. The same tuple is used at every conductor. This is polynomial for a fixed set, even across polynomially many tests.

If an ensemble of the relevant characters is used to identify a divisor $A$ of $v-1$, [note 30](30-mixed-residues.md) immediately gives a recovery criterion using $N$ and the linear condition $v=1\bmod A$. Section 2 below uses less information from each side. A supplied exponent alone does not guarantee enough useful readings.

## 2. Turning a one-sided answer into a quadratic condition

Keep $N=pq$, $p=us+1$, $q=ut+1$, $s<t$, $\gcd(s,t)=1$ as in note 172. Set $F=N-1$. Suppose we have $g\mid u$ and $J\mid st$ with $\gcd(J,NF/g)=1$, writing the second argument as $N(F/g)$. Use $x=(p-1)/g$ and $D=F/g$. The identities are
$$
     gx+1=p,\qquad \gcd(x,D)=u/g,\qquad
     \boxed{x(x-D)=-p(u/g)^2st.}                                      \tag{2}
$$
The last one follows from $p-N=-p(q-1)$. Consequently the three coprime tests are
$$
          (N,X+g^{-1}\bmod N),\qquad (D,X),\qquad (J,X(X-D)).
$$
Omit a unit modulus. The last agreement is the whole of $J$, so the extra score is $(\log J)/2$. Each prime power of $J$ can use either root of the quadratic independently. The algorithm can insert the product as a single modulus with no expansion of the root choices.

In the notation of [note 172, section 5](172-two-sided.md), the resulting lower bound for the score minus $\log x$ is
$$
        -\beta\log(st)+(1-\beta)^2\log g+\tfrac12\log J-O(1).
$$
Since $\beta<1/2$, the sufficient condition becomes
$$
                         \sqrt g\, J\ \ge\ st/b^K.                      \tag{3}
$$
The polynomial-slack endpoint of note 30 applies for any fixed $K$. A contribution $r^2\mid g$ or a contribution $r\mid J$ each pays for one factor $r$ in $st$. This explains why a weaker reading can still close the same estimate.

## 3. Expanded polynomial-time family from $N$ alone

Fix $C,H,K$ as in note 172. In the definition of an eligible prime $r\le b^C$, **allow every power of two dividing $r-1$**, retaining the prior restriction on odd powers. More generally, fix a finite set $\mathcal P$ of calibration primes including 2. Allow arbitrary powers for all $\ell\in\mathcal P$ provided $\ell\mid u$. It suffices to require this divisibility for the members actually used. Their support can be tested by note 172 at bounded index or guessed among a constant number of subsets. Take the set $\{2\}$ for the extension without an extra promise.

There is a further option for repeated odd powers outside the fixed set. Use any publicly selected set of primes $\ell\le b^C$ for which the promise
$$
                   \ell\mid u,\qquad \ell\nmid st(s+t)                 \tag{4}
$$
holds. They need no guesses since $F=u(ust+s+t)$ gives $\nu_\ell(F)=\nu_\ell(p-1)=\nu_\ell(q-1)$ there. The empty set is always available. No efficient way of identifying every qualifying $\ell$ is assumed.

Write $B$ for the product of the eligible primes dividing $st$ under the expanded rule. If $st/B\le b^K$, the conclusion of note 172 still holds.

**Proof.** Use the same $W$ and $E=FW$. Apply the ordinary descent and the common tests of note 172. For each fixed calibration prime guess the ordered pair of valuations at $p,q$ once, globally. For (4) use the public value. On the correct branch apply section 1 at each chosen prime separately for these prime powers of $r-1$. Use note 172 for the remaining prime or bounded indices. Intersecting the kernels determines whether each prime equals 1 modulo $r$. There are three outcomes after taking any proper splits.

* If both are 1, use the common index-$r$ test at $r^2$ of note 172. On success put $r^2$ in $g$. This happens whenever $r\mid st$ and both primes are 1 modulo $r$.
* If just one is 1, then $r\nmid F$ because $N$ reduces to the other residue. Thus $r\nmid u$ and $r\mid st$. Put $r$ in $J$.
* If neither is 1 then $r\nmid st$. No contribution is required.

This proves $B\mid\sqrt g\,J$ in this construction with $g$ a square. Each stored prime was checked coprime to $N$. Section 2 applies. False calibration branches can be discarded on any inconsistency and every candidate divisor is verified directly. The number of calibration branches is at most a constant times $b^{2|\mathcal P|}$. In particular the result no longer has a fixed bound on the 2-part of $r-1$.

## 4. Arbitrarily high multiplicities on a fixed support

There is an independent use of (2). Suppose $st$ is supported through $b^C$, or through any other fixed polynomial used in forming $W$. Allow a polynomial list of candidate integers $L$, one of which divides $st$. Run the preceding tests on the eligible primes **not dividing $L$**, producing $g_0,J_0$. Define
$$
                A=\gcd(F,L^b),\qquad g=A g_0,\qquad J=L J_0.
$$
For a prime $r\mid L$ we have $r\mid st$. If $r\mid s$ then $tp+s=t\bmod r$, and if $r\mid t$ the same expression is $s\bmod r$. Coprimality of $s,t$ makes the result nonzero. Thus $\nu_r(F)=\nu_r(u)$ and $A$ takes precisely the full part of $u$ on this support. This proves $g\mid u$ and $\gcd(J,D)=1$. A nonunit $L$ modulo $N$ is handled by a gcd since $L\le st<N$ on the correct branch.

If $B_0$ denotes the eligible radical outside $L$, it suffices that $st/(LB_0)\le b^K$. In particular the algorithm can guess the complete part of $st$ on any fixed finite set of primes by trying each exponent through $b$. This admits unbounded powers in the quotients on that set. The two choices of exponent tuples, for calibration and for multiplicities, have different roles. A growing independent set of guesses would reintroduce a growing exponent.

The special case $J=L$, $g=A$ of section 2 does not need smoothness at all if $L$ already satisfies (3) with this $g$. Its proof uses only integer identities. This is a conditional supplier for the integer step, and does not establish a universal short list.

## 5. Two separate experimental checks

[The layer data](calibrated-layers.csv) contain 82 levels on 18 synthetic pairs at conductors 5, 17, 97 and 257. We tested the 2-part of the character group, through depth eight at 257. The two target calibrations gave different gcds on 21 levels. A separate cyclic convolution at each prime checked all 328 local decisions, including the untargeted side of each gcd. Eight pairs had a proper split somewhere, eight had matching directions throughout with no split, and two gave different final answers with neither gcd splitting the input anywhere on this ladder.

One instructive case is $N=783053=101\cdot7753$. Here $101=-1\bmod17$ and $7753=1\bmod17$. The valuations of $100$ and $7752$ at 2 are 2 and 3. Take $E=(N-1)\operatorname{lcm}(1,\ldots,257)$. At the first three levels both gcds are $N$. At the fourth level the resolvent is $X-X^{-1}$. The exponent with valuation 2 gives gcd 1 and the one with valuation 3 gives gcd $N$. Thus on the corresponding branch one residue is outside and the other inside. In particular $17\mid st$ and $17\nmid F$ so it belongs in $J$. The same effect occurs at $15109=29\cdot521$ modulo 5. These are targeted examples. They do not imply that other measurements failed to split the inputs.

[The eight quadratic certificates](quadratic-shifts.csv) test (2) and (3) with constructed $g,J$. The inputs have 164 to 331 bits. Each satisfies $\sqrt g\,J=st$. Every row uses **both** roots at different primes of $J$. In the last row $J=666655$, $\gcd(x,J)=1265$ and $\gcd(x-D,J)=527$. We verified the Taylor divisibilities at both 0 and $D$ modulo powers of $J$, the two other moduli, the norm bound, the exact integer root and all sixteen prime certificates. Four rows used dimension 40 and four used 48. On row eight the initial dyadic scale did not give a short enough polynomial through dimension 48. The tighter public bound $\lfloor\sqrt N\rfloor$ divided by $g$ and rounded down succeeded at that same dimension. The base-two gcd at $N-1$ was 1 on every row.

The quadratic certificates use the supplied auxiliary data in isolation. They do not show that the full algorithm reached the lattice on those instances. The construction and control details are in [the replay record](REPLAY.md). These are mathematical derivations and finite checks. The existence of a sufficient polynomial set of measurements for every composite remains open.
