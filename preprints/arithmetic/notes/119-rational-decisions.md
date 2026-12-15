# Direct decisions near rational ratios, including forced negative answers

Research derivation with Astra Ultra • 14 December 2026

For $N=pq$ with two distinct odd primes the two local quotients cannot be independently prescribed. Their complementary factors multiply to $N$. Here this observation gives **negative** answers to the original two-coefficient question with no residue of either prime supplied. The proof also classifies all constant decisions in a precise residue model. A further computation partitions the possible sizes of the smaller prime to accommodate errors in the model.

## 1. Three families

Let $g\in\{1,2,3\}$, $R=2^g$, $d=R+1$, $A=2^i$, and suppose
$$
 N=dA+\delta=pq,\qquad p<q,\qquad Rq<dp,\qquad
     0<R\delta<\sqrt{RN/d},\qquad N\equiv2\bmod d .
$$
Then $i+g=b-1$ and
$$
                        N\nmid C_iC_{i+g}.
$$

Indeed $p>\sqrt{RN/d}>R\delta$ and $p^2>RN/d>RA$. Only the first power of each prime can contribute. For $v=p$ or $q$ write $y=N/v$. At $s=1,R$ we have
$$
                 \left\lfloor s A/v\right\rfloor
                    =\left\lfloor s y/d\right\rfloor .
$$
The subtracted error $s\delta/v$ in the numerator is less than one and $sy$ is a unit modulo $d$. For the bit length, $RA<N<2RA$ follows from $N=dA+\delta$ and the error bound. More explicitly $\delta^2<N/(Rd)$ implies $\delta<A$ for $A\ge2$, since $Rd A^2>dA+A$ and the left side grows faster thereafter.

Both floor parities equal one when the least positive residue of $y$ modulo $d$ is even, and zero when it is odd. For $d=3,5,9$, the map $z\mapsto 2/z\bmod d$ interchanges the even and odd units in $[1,d)$. Thus the two coefficients cover the same one of the two primes. [Note 01](01-signatures.md) gives the valuation rule. The ratio bound is a promise, not something checked by knowing $N\bmod d$ alone.

For example $N=12317=109\cdot113$ gives $A=4096$, $g=1$, $\delta=29$. The quotients at 109 are 37 and 75. Those at 113 are 36 and 72. Only 109 occurs. The rule obtains the negative answer without knowing this factorization.

## 2. Classifying the ideal residue test

Take a reduced fraction $a/d$ with $d>1$, $0<aR<2d$ and $R=2^g$, $g\ge1$. Fix a unit $n$ modulo $2d$. For each unit $x$ there are two bits
$$
       \left\lfloor ax/d\right\rfloor\bmod2,\qquad
       \left\lfloor Rax/d\right\rfloor\bmod2 .
$$
Call $x$ covered when at least one bit is one. Pair $x$ with $n/x\bmod 2d$ and require both covered. In this model the answer is constant over all units precisely as follows, subject to the reduced fraction and range conditions.

| Decision | $(a,d)$ | Additional condition |
|---|---|---|
| Always yes | $(1,R-1),(2,R+1),(1,R)$ | None |
| Always no | $(1,R+1)$ | $R+1\in\{3,5,9\}$ and $n\equiv2\bmod d$ |

All other models admit both answers. An abstract pair of residues need not arise from the prime divisors of a specific integer. The classification says what follows from these two bits and the product constraint alone. The positive centers include the endpoint relations in [note 03](03-interval-test.md) and [note 08](08-two-intervals-and-small-roots.md).

### Even denominator

Here $a$ is odd. Translation by $d$ preserves units, flips the first bit and preserves the second. If $d\nmid Ra$, negation exchanges the two possible second bits and the covered fraction is $3/4$. A set larger than half meets its image under $x\mapsto n/x$, so some pair succeeds. Some $x$ is uncovered as well. If $d\mid Ra$, then $Ra=d$ and the second bit is always one. Reduction forces $a=1,d=R$.

### Odd denominator

Identify each unit with its unique odd lift modulo $2d$. For $z=[ax]_d$ in $[1,d)$ the bits are $a-z$ and $[Rz]_d$ modulo two. Each covers half of the units, by pairing a residue with its negative. Always yes means they are complementary. Always no requires the two covered sets to coincide, since a larger union would meet its image under the pairing.

A multiplier $u$ preserving parity of all least positive unit residues modulo odd $d$ must equal one modulo $d$. Indeed testing $2^j$ for all $j\ge1$ compares the parities of $[2^ju]_d$ and $[2^j]_d$. These are exactly the binary fractional digits of $[u]_d/d$ and $1/d$, since $d$ is odd. The numbers are therefore equal. A parity-reversing multiplier must be $-1$.

For odd $a$, complementarity forces $R\equiv1\bmod d$ and equality forces $R\equiv-1\bmod d$. For even $a$ these are reversed. The range $aR<2d$ and the parity of $R$ leave the two positive cases $(1,R-1),(2,R+1)$ and the possible negative case $(1,R+1)$.

### The last obstruction

In this last case $d=2^g+1$ and the paired covered sets are disjoint exactly when $T(x)=[-n/x]_d$ preserves the parity of every least positive unit. Put $u=T(1)$. It is odd. The values $T(2^j)$ for $1\le j\le g$ are even. Each step halves the preceding value after adding $d$ if it was odd. Thus $T(2^g)=(u+d)/2^g$ is even, forcing $u=d-2$, or $n\equiv2\bmod d$.

For $1\le m<g$ with $x=1+2^m$ a unit, the residues $[2^j x]_d$ for $1\le j\le g$ are even except at $j=g-m$. Before that index the residue is $2^j+2^{j+m}$, at it the residue is $2^j-1$, and afterwards it is $2^j-2^{j+m-g}$. For $y_j=T(2^jx)$ the same parity pattern holds, with $y_0$ odd. Iterating the halving rule gives
$$
                   2^g y_g=y_0+d(1+2^{g-m}).
$$
Since $y_g$ is even this fixes $y_0=2^g-1-2^{g-m}$ by reduction modulo $2^{g+1}$. For even $g$ choose $m=1$. Then 3 is a unit and $2(3y_0+2)\equiv-5\bmod d$, so $d\mid5$. For odd $g\ge3$ choose $m=2$. Then 5 is a unit and $4(5y_0+2)\equiv-27\bmod d$, so $d\mid27$. This leaves 5 and 9 respectively. Include $g=1$ separately and check the three surviving involutions directly.

## 3. Exact correction when the approximation crosses an integer

Here is a direct polynomial-time partial solver for arbitrary two indices under $N=pq$, $p<q<2p$. A stronger lower bound on $p$ may be used if explicitly promised. For each $V=2^i,2^j$ choose integers $a_V,d_V$ with $1\le d_V\le b^C$, $\gcd(d_V,N)=1$ and
$$
                 E_V=d_V V-a_V N,\qquad |E_V|\le b^C\sqrt N
$$
for fixed $C$. One may search denominators in order and round the numerator. A nontrivial denominator gcd itself splits $N$. If a fraction is unavailable, return undecided. The following method never needs a prime as an input.

For the integer variable $x$ in $(\sqrt{N/2},\sqrt N]$ partition into consecutive intervals where, for each $V$, the following four floors are constant.
$$
 \left\lfloor E_V/x\right\rfloor,\qquad
 \left\lfloor E_V x/N\right\rfloor,\qquad
 \left\lfloor V/x^2\right\rfloor,\qquad
 \left\lfloor Vx^2/N^2\right\rfloor .
$$
All are monotone separately with polynomially many values, since $V\le2N$. Binary search for the next change in any component. For $N$ large, $p^3>2N$, so the last two floors account for all possible higher levels. Tiny inputs can be handled separately.

Let $D=2\operatorname{lcm}(d_{2^i},d_{2^j})$. Within an interval try every unit residue $z\bmod D$ represented by at least one integer of that interval. Put $w=N/z\bmod D$ using the modular inverse. At the true $x=p$, $z=p\bmod D$, the two first-level floors for $V$ have the parities of
$$
       \left\lfloor\frac{a_V w+\lfloor E_V/x\rfloor}{d_V}\right\rfloor,
       \quad
       \left\lfloor\frac{a_V z+\lfloor E_Vx/N\rfloor}{d_V}\right\rfloor .
$$
This holds for signed errors as well, by division with remainder. The second levels are read directly from the other two floors. Apply the original criterion for the two primes and both indices. A unanimous result over the represented cases is correct. Mixed results mean the solver abstains. The true pair is guaranteed to be among the cases even though many others need not be actual factors. The order of computation is polynomial because $D\le2b^{2C}$.

## 4. Checks

* [Ideal models](rational-models.csv) includes 9,808 reduced fraction and gap choices through denominator 127 and gap seven, with 706,654 product classes. There were 430 always positive, three always negative and 706,221 mixed classes. All matched section 2.
* [Forced misses](rational-misses.csv) contains 27 progression examples through 120 bits. Independent base-prime doubling gave the same single covered prime at both indices every time.
* [The wider interval](rational-bands.csv) includes 4,024 eligible input and gap pairs under $q<2p$. The direct interval method certified 286 positive decisions. [The tighter promise](rational-tight.csv) includes 1,697 of those pairs under $Rq<dp$. It certified 259 positive and 94 negative decisions. Of the 353, 337 were outside the elementary sufficient conditions of section 1. The two samples overlap. These controls used prime labels only to select cases and compare the decisions. All abstentions are retained.
