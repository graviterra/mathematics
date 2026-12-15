# Cofactor digits from an alternating product of gcds

Research derivation • 15 December 2026

The original [central binomial signature](01-signatures.md) combined a digit from every power of a prime. There is a way to choose exactly which levels enter the calculation. With one level per prime, only $\lceil\log_2 f\rceil$ endpoint values suffice to recover **all** [directional masses](196-interval-masses.md) for any coordinates of conductor $f$, with no restriction on the number of distinct primes or their multiplicities. An endpoint value is a divisor of the original integer. The expensive step is reaching it. [Note 210](210-majority-crossing.md) proves that just a comparison for a related product suffices for general factoring.

## 1. An exact recurrence with a small state

Let $N>1$ be odd of bit length $b$. At integer $k>0$ set
$$
          S(k)=\gcd(N,k^b),\qquad
          D(T)=\prod_{k=1}^T S(k)^{(-1)^{k+1}},\qquad D(0)=1 .
$$
No fraction needs to be stored. Write $P=p^e\parallel N$. The contribution of $P$ to $S(k)$ occurs precisely at multiples of $p$. Their signs start positive and alternate because $p$ is odd. This proves
$$
         \boxed{\displaystyle D(T)=
                 \prod_{p^e\parallel N} (p^e)^{\,\lfloor T/p\rfloor\bmod2}.}       \tag{1}
$$
Each even division is exact, and every state is a unitary divisor of $N$, meaning it is coprime to its complement. Equivalently the operation at each index toggles the selected prime powers. For unitary divisors $A,B$ this is the operation $AB/\gcd(A,B)^2$.

An arithmetic circuit for a single update uses polynomial time and the state occupies $b$ bits. The direct iteration to an endpoint of order $N$ has exponential cost. Even the first nontrivial update can expose a factor. The distinction of interest is whether one can evaluate a remote state directly.

## 2. A few public endpoints for an entire system of labels

Let $f>1$ be odd and coprime to $N$. Put $s=\lceil\log_2 f\rceil$. For a prime $p\mid N$ write $c=N/p$, an odd integer. For any $a\ge0$,
$$
 \left\lfloor\frac{\lfloor aN/f\rfloor}{p}\right\rfloor
              =\left\lfloor\frac{a c}{f}\right\rfloor .
$$
Thus using $a=2^i$ for $1\le i\le s$ gives the first $s$ fractional binary digits of $c/f$ at once for every prime. We can make all the endpoints smaller than $N/2$. Write $2^i=q f+t$, $0<t<f$. Since $c$ is odd, reducing to $t$ changes the digit by $q\bmod 2$. Reflection $t\mapsto f-t$ does not change it, since the two floors add to $c-1$ by coprimality. Consequently use
$$
 T_i=\left\lfloor\frac{\min(t,f-t)N}{f}\right\rfloor,\qquad
 V_i=\begin{cases}D(T_i)&q\ {\rm even},\\N/D(T_i)&q\ {\rm odd}.\end{cases}
$$
Begin with the single block $N$. At step $i$, divide each current block $B$ into $\gcd(B,V_i)$ and its complement in $B$. Append one to the first block's word and zero to the second. Discard ones as numerical blocks. There are at most $b$ nonempty blocks at any stage.

At the end, an occupied word $u$ represents exactly the primes with
$$
 u=\left\lfloor 2^s[c]_f/f\right\rfloor,\qquad
           [c]_f=\left\lceil uf/2^s\right\rceil .
$$
The interval for the residue has length $f/2^s<1$. Hence the prime label is obtained from $p\equiv N[c]_f^{-1}\bmod f$. Multiplying the blocks with the specified labels gives every $H_z$ and hence the desired means by note 196, section 1. The calculation uses the prime's residue even if its multiplicity is divisible by the label group order. The interpretation in terms of log weights on prime-power labels still requires the original multiplicity hypothesis.

The same calculation even works with $f>N$ odd and coprime to $N$, for example $f=2N+1$. Each recovered cofactor then gives the exact prime by division. So a polynomial-time arbitrary endpoint algorithm would solve general factoring. Conversely, a factorization gives any endpoint by (1). This does not imply that a fixed small conductor alone is equally powerful.

## 3. Tests

[The direct scan](alternating-masses.csv) used $f=11\cdot31\cdot41=13981$. All endpoints were obtained by the alternating recurrence from $N$ without supplying any factors. Across 11 inputs the scan performed 9,336,144 index visits and supplied 148 distinct per-input endpoint requests. We checked every endpoint against (1) and all 341 masses against the prime labels. Of these, 149 were proper divisors. The nine overlapping cases give the same mass digests as [note 203](aligned-masses.csv).

Two extra controls separate issues in the labeling. At $7\cdot17^5$ the fifth power would erase the order-five label of 17. The scan correctly assigns its whole weight to 17's label. At $7\cdot55931$ the two primes are congruent modulo 13,981. The single block contains both, as required. For $79523$ there are two blocks but all 31 directions still give either one or the whole input because the projective labels coincide.

This supplies a different exact characterization of the missing averages and a bounded state at every index. Its scan is slower than the direct method of note 203. No fast jump to a prescribed endpoint has been established.
