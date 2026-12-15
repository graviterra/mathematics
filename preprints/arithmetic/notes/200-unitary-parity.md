# One bit per residue class suffices for exact grouped products

Research derivation • 15 December 2026

The marked logarithm of [note 198](198-unitary-moments.md) can be removed entirely. Order two of the slots, keep only the parity, and use the product of those two slots as the argument. This change also gives a short period for the weight. It shifts the remaining difficulty to counting an unweighted set modulo two.

## 1. Parity projects onto maximal prime powers

For $N>1$ and any bit function $f$ on the positive integers, put
$$
 \mathcal U_N(f)=\sum_{\substack{xyz=N,\ y<z\\
             \gcd(x,y)=\gcd(x,z)=\gcd(y,z)=1}} f(yz)\pmod2 .
$$
Writing $P_i=p_i^{e_i}$ for the maximal prime powers,
$$
                  \boxed{\mathcal U_N(f)=\bigoplus_i f(P_i).}             \tag{1}
$$
Indeed $d=yz$ consists of some subset of the $P_i$, and $x=N/d$ is then fixed. A nonempty subset of size $a$ admits $2^a$ ordered assignments to $y,z$. None has $y=z$, so the inequality keeps $2^{a-1}$. Only $a=1$ survives. The empty subset has no accepted assignment. This is related to [note 25](25-prime-traces.md), where a squarefree condition and unordered ordinary factors isolated primes. Here no squarefree condition or recursion is needed. Maximal prime powers are the desired objects.

Equivalently, take the ordered table of note 198 with label $L(yz)=L(N)-L(x)$ and no mark. Remove the single contribution at $yz=1$, divide by two, and keep parity. Only the two low bits of the ordered table matter.

## 2. Reconstruct the products without matching factors

Let $L$ be a small periodic label of period $m$, including any combination of the coordinates of [note 196](196-interval-masses.md). The label need not respect multiplication for (1). Use an upper bound $w\ge t=\omega(N)$, for example the largest $w$ with $\prod_{j=1}^w(2j+1)\le N$ for odd $N$. Take successive odd auxiliary primes $r\nmid N$ until their product exceeds $N^w$. For each $r$ compute only the bits
$$
 U_r(v,a)=\mathcal U_N\big([L(d)=v][d\bmod r=a]\big).
$$
Here $d$ denotes the argument of the bit function. Each weight has period dividing $mr$. Count the ones over the joint labels $(v,a)$ and keep the tables of maximum weight.

A table has weight at most $t$, with equality exactly when there is no joint-label collision. Every prime causing a collision divides the nonzero integer
$$
 E=\prod_{\substack{i<j\\L(P_i)=L(P_j)}} |P_i-P_j|
 \ \le\ \prod_{i<j}P_iP_j=N^{t-1}.
$$
The product of all good auxiliary primes thus exceeds $N$. In particular at least one good table exists and the maximum-weight rule identifies precisely the good tables. A public cutoff polynomial in $b$ suffices by the primorial argument in [note 65](65-small-grid-factoring.md), with $b$ the bit length.

Within each good table form $q_{v,r}=\prod_{a:U_r(v,a)=1}a\bmod r$. By (1) this is the residue of the **entire product** $Q_v=\prod_{i:L(P_i)=v}P_i$. Chinese remainder reconstruction gives that integer uniquely in $[1,N]$. No correspondence across tables is needed. This argument works even if all labels coincide. With a linear test and exponents not divisible by the label order, two labels indicating a hit and a miss already suffice for one $H_z$. The full label gives all $H_z$ simultaneously.

There is a stronger cutoff for the product than one based on the maximum possible size of a polynomial with $t$ arbitrary roots. Here each $P_i$ appears in at most $t-1$ differences and their total product is $N$. If one instead wants the individual powers, even the constant label suffices. On each good table form the monic polynomial with roots the occupied residues. Its integer coefficients have magnitudes bounded by $\prod_i(1+P_i)\le 2^w N$. Increase the original auxiliary product bound to $2^{w+1}N^w$ so that the good part exceeds twice the coefficient bound. Apply signed CRT, then isolate the positive integer roots as in note 65. Extract the prime bases and multiplicities. This also handles the exceptional case $\ell\mid e_i$ for prime labels. The argument is unconditional.

## 3. A variant using just one coprimality constraint

Drop the constraints on $x$, retaining $\gcd(y,z)=1$ and $y<z$. Then $d=yz$ is any divisor of $N$, with the same multiplicity $2^{\omega(d)-1}$ for $d>1$. Equation (1) now returns the XOR over **all** positive powers $p^j\mid N$ with $j\ge1$. For odd $N$ the multiplicity at $d$ is also half the number of roots of $u^2=1\bmod d$. Each odd prime power gives precisely the two signs because $u-1$ and $u+1$ cannot both be divisible by its prime. One can therefore count the solutions $1\le u<d/2$, with $d>1$ and $d\mid N$, instead of the pair.

There are at most $b$ such powers and their product is bounded by $N^b$, since each is at most $N$. The preceding CRT proof works with this larger bound in place of $N$ and $w=b$. If $\ell$ is above the multiplicities, the product of all selected powers is $\prod_{p:\,z\cdot L(p)=0}p^{e_p(e_p+1)/2}$. Taking its gcd with $N$ gives exactly $H_z$. In particular this variant needs no coprimality condition between a tested divisor and its complementary factor.

For odd $N$ the root description has a further consequence. For every odd $d>1$ dividing $N$, the number of $x$ in $1\le x<N/2$ with $x^2=1\bmod d$ is $(N/d)2^{\omega(d)-1}$, by pairing $x$ with $N-x$. Its parity is unchanged by the extra odd factor. With constant weight the all-powers bit is therefore
$$
 \Omega(N)\equiv\sum_{1\le x<N/2}
       \left(1+[\gcd(N,x^2-1)\text{ is a square}]\right)\pmod2 .
$$
Indeed the number of divisors $d>1$ of that gcd is odd exactly when the gcd is not a square. This equality only gives the constant-weight case. It does not compute a weighted residue table for free.

## 4. Tests and limits

[The direct calculation](unitary-parity.csv) used 254 unordered triples on the 14 controls of note 196. It built 472 auxiliary tables from $N$ and the public labels. All 434 answers agreed with both earlier methods. There were no joint collisions in this set, so these inputs alone do not test the rejection rule.

[The larger check](unitary-census.csv) used every odd integer from 3 through 32,767 coprime to $11\cdot31\cdot41$. The 14,061 inputs included 117 with equal full labels on two or more maximal powers. Among 209,519 auxiliary tables the rule rejected 170. All 125 reconstructed class products on each input agreed with a separate reference calculation. The last numeric field counts which directions would meet the multiplicity condition. The actual census comparison was on the class products, including the exceptional exponents.

In these tests the supplier enumerated potential factorizations by division. In the $x=1$ branch alone it scans through $\lfloor\sqrt N\rfloor$. The parity identity, the existence of polynomially short periods and the polynomial CRT decoder do not establish a polynomial-time implementation of the sum. The network construction of note 198 also applies directly to (1) over the binary field, without the logarithm blocks.

[The unweighted square test](square-gcd-parity.csv) gave the correct parity of $\Omega(N)$ for all 2,047 odd inputs from 3 through 4,095 by direct calculation at 2,096,128 positions. This tested the consequence of section 3 separately from the unitary tables.
