# When equal reciprocal digits force a factor

Research derivation • 14 December 2026

An unknown divisor and its complementary divisor have reciprocal expansions that move in opposite directions. At certain scales they almost add to an even integer. **If their two bits agree, both divisors must lie near multiples of one public integer.** The quotients need not be searched. Two successive remainders of the product give a cubic for the sum of the divisors.

This is a direct decision procedure on a promise family. It uses no divisor-count or coefficient oracle. [Note 123](123-carry-curve.md) widens its range by leaving one carry undetermined.

## 1. Statement

Let $P=2^a$, $U=2^t$, $32\le U\le P$, $L=P/U$, $G=\gcd(U,L)$, and
$$
                   i=2a-t,\qquad A=2^i=P^2/U .
$$
Let $M=pq$ for two distinct odd primes, with
$$
 |p-P|,\ |q-P|\le H,\qquad |M-P^2|\le H^2,\qquad H\le P/4.
                                                               \tag{1}
$$
For this note take any integer $H$ satisfying
$$
                H^4\le P^2 U,\qquad H^3\le P U G .               \tag{2}
$$
Use the greatest permitted $H$ if none is specified. Everything except the individual prime bounds can be tested using the public data. The powers $P$ can be tried from the bit length, or by trying all $a$ up to that length. The closeness of the individual primes remains a promise.

In deterministic polynomial time from $M,a,t$ one can either factor $M$ or prove under these hypotheses that
$$
          \lfloor A/p\rfloor\bmod2 \ne \lfloor A/q\rfloor\bmod2 .
$$
In particular this decides both of the following instances for legal indices.

* For $N=M$, decide $N\mid C_i^2$.
* For $N=M^2$, decide $N\mid C_i C_j$ for **any** $j$ with $2^j<(P-H)^2$, including $j=i+1$. The base $M$ is obtained by an integer square root.

Indeed $2^i<(P-H)^2$. Only the first prime-power level contributes. In the second case each prime requires two contributions, so both primes must occur in the first coefficient. Unequal bits therefore imply a negative answer in both cases. A split permits all decisions by [note 01](01-signatures.md). With two distinct indices and a squarefree modulus, the other coefficient might cover the missing prime. That case requires a separate argument.

## 2. Confining both divisors

Put $x=p-P$, $z=q-P$, $S=x+z$, $F=H^2/P$. Since $M=P^2+PS+xz$,
$$
 |S|\le2F,\qquad
 \frac A p=L-\frac{x}{U}+\frac{x^2}{pU},\qquad
 \frac A q=L-\frac{z}{U}+\frac{z^2}{qU}.
$$
Write $e_p=x^2/p$ and $e_q=z^2/q$. Both are at most $4F/3$. Thus
$$
 \delta=\frac A p+\frac A q-2L=(e_p+e_q-S)/U,\qquad
                 |\delta|\le \frac{14F}{3U}<1.
$$
Here $F\le\sqrt U$ and $U\ge32$. Neither argument is integral. If the quotient parities agree the sum of the two floors is even. For $\delta>0$ the floors must sum to $2L$. For $\delta<0$ the ceilings must sum to $2L$. At $\delta=0$ equal parities are impossible. In the applicable case write the two chosen integers $L+m,L-m$ and set
$$
              p=P-mU+r,\qquad q=P+mU+s .
$$
For floors $r\le e_p$ and $s\le e_q$ by the reciprocal identities. For ceilings the inequalities reverse and both remainders are nonnegative. Since $r+s=S$, in all cases
$$
             |r|,|s|\le 10F/3\le4F,\qquad |m|\le2H/U.           \tag{3}
$$
This step uses the answer being tested as a necessary condition. The algorithm does not receive the answer.

## 3. Two remainders and one cubic

Define $W=rs$, $T=m(r-s)$. Multiplication gives the exact identity
$$
                M=P^2+PS-m^2 U^2+UT+W.                          \tag{4}
$$
The cross term left at the second digit is multiplied by $m$, even though the individual factor quotients can be much larger. From (2) and (3),
$$
             |W|\le16U,\qquad |T|\le16G.
$$
First enumerate the at most 33 lifts of $M\bmod U$ in the first interval. For each $W$ enumerate the at most 33 lifts of $(M-W)/U\bmod G$ in the second interval. For a candidate pair put
$$
    c=L/G,\qquad d=U/G,\qquad K=(M-P^2-W-UT)/(UG)=cS-dm^2 .
$$
Now $T^2=m^2(S^2-4W)$, giving
$$
             \boxed{(cS-K)(S^2-4W)-dT^2=0.}                    \tag{5}
$$
The leading coefficient is $c>0$. Find every integer root in $|S|\le 2F$ and check whether $(2P+S)^2-4M$ is a square giving two proper integral factors. This also handles $m=0$, repeated polynomial roots, and $r=s$. Every true candidate with equal parities appears. An empty search proves the parities differ. Factoring a cubic over the rationals is polynomial time. Alternatively split the integer range at the two possible changes of sign of its quadratic first difference and bisect on each monotone interval. All numbers have polynomial bit length.

For the finite runs the bounds were tightened to $S_0=\lfloor(|M-P^2|+H^2)/P\rfloor$, $R=S_0+\lfloor H^2/(P-H)\rfloor$, $m_0=\lfloor(H+R)/U\rfloor$. Use $|W|\le R^2$, $|T|\le2m_0R$ and $|S|\le S_0$. These follow from the same inequalities.

## 4. Size and examples

For $P=2^{8v}$, $U=2^{4v}$, $H=2^{5v}$, (2) holds. The permitted gap is of order $M^{5/16}$, and the possible values of $m$ range over a scale $2^v$. The allowed remainders have scale $2^{2v}$. The cubic enumerates neither range. In contrast, [note 97](97-signed-suffixes.md) uses $qr+ps$ in a range of size proportional to $U^2$. In (4) the large term $PS$ is retained algebraically. It can have order $H^2$, exponentially larger than $U^2$ in this example. This comparison concerns the displayed bounds for a fixed cutoff.

For a positive example take $P=2^{60}$, $U=2^{24}$, $m=2048$, $r=2415$, $s=1543$. Then $M=1329227995784919255575531538464955401$. The first lifts give $W=3726345$ and $T=1785856$. The cubic yields $S=3958$. Both prime quotients are odd at indices 96 and 97. Thus $M^2\mid C_{96}C_{97}$. The algorithm starts with $M$ alone and the chosen index.

* [Census](paired-cubic.csv) covers 27,291 parameter and prime pairs. There were 220 double zeros, 223 double ones and 26,848 disagreements. All 443 agreements split, as did 5,261 disagreements. There were 56 positive squared-modulus tests at the two consecutive indices. The search examined 1,022,075 cubics.
* [Selected prime pairs](paired-primes.csv) include eight double ones, eight double zeros and nine disagreements on which the search returned no split. They are constructed examples, with individual primality checked separately. Every pair has $\operatorname{odd}(q-p)^4>M$, outside the unit-constant guarantee in [note 94](94-odd-gap.md).
* [Eleven counterexamples](paired-outside.csv) meet the public near-square test but violate the individual bounds in (1). The bounded algorithm misses both one-bits in each. For instance $P=512$, $U=32$, $H=53$, $M=259361=419\cdot619$ has two odd first quotients at $i=13$. The public test alone would give an incorrect negative decision.

The closeness hypothesis, the scale alignment and the need for both first-level bits are genuine restrictions of this argument. No general algorithm for the original predicate follows here.
