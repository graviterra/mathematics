# Two low bits of a product carry determine a sum or difference

Research derivation • 14 December 2026

Let $N=pq$ with distinct odd primes, with $b$ bits in $N$. Write $[x]_m$ for the least nonnegative residue. At cutoff $U=2^t$ let
$$
 W_t=[p]_U[q]_U,\qquad K_t=\lfloor W_t/U\rfloor .
$$
This carry comes from multiplying **whole low blocks** of the factors. It differs from a single column of long multiplication and from the carry count for a binomial valuation.

**Result.** The answers $[K_t]_4$ for $2\le t\le b$ determine the factors by elementary integer arithmetic. The shorter range through $2\lceil b/4\rceil$ suffices with the lattice step in [note 93](93-binomial-lifts.md). Obtaining those answers from $N$ alone in polynomial time is unresolved.

## 1. A finite difference eliminates all previous columns

Since $W_t\equiv N\bmod U$, the reported carry gives $W_t\bmod 4U$. Let $p_t$ and $q_t$ denote the binary digits at weight $U$. For $t\ge2$ one obtains
$$
 d_t=\left[\frac{W_{t+1}-W_t}{U}\right]_4
     =[q p_t+p q_t]_4.
$$
Indeed the two cross terms retain only the bottom two bits of the multiplying factors, and $U^2p_tq_t$ disappears. Representatives of both products suffice because changes in the numerator are multiples of $4U$.

* If $N\equiv1\bmod4$, the primes agree modulo four. Then $p_t+q_t=\min(d_t,4-d_t)$ whether the common residue is 1 or 3. The low two blocks sum to 2 or 6 according as $W_2=1$ or 9.
* If $N\equiv3\bmod4$, orient $p\equiv3$ and $q\equiv1\bmod4$. Then $p_t-q_t$ is the representative of $d_t$ in $\{-1,0,1\}$. Here $W_2=3$ and the low blocks have difference 2.

In both cases $W_2$ is known exactly since it is less than 16. Starting with the indicated low value, add the digit contributions times $2^t$ through $t=h-1$. The result $a$ is the ordinary sum or oriented difference of the two low $h$-bit blocks, without reduction. For $h=b$ it equals $p+q$ or $p-q$. In the first case use the roots of $X^2-aX+N$, and in the second take $p=(a+\sqrt{a^2+4N})/2$.

## 2. Where one may stop

Set $T=\lceil b/4\rceil$. For $T=1$ the desired odd residue is known. Otherwise use successive $h=T,\ldots,2T$. In the sum case form $Z=(a/2)^2-N$, and in the difference case form $Z=(a/2)^2+N$. The true half sum or difference agrees with $a/2$ modulo $2^{h-1}$. Squaring preserves agreement modulo $2^h$ for $h\ge2$. Thus the missing half difference or half sum is a square root of $Z$ modulo $2^h$.

As in [note 95](95-gap-progressions.md), if $Z=0\bmod2^h$ all roots are zero modulo $2^{\lceil h/2\rceil}$. Otherwise $v=\nu_2(Z)<h$ must be even. Lift the odd square roots of $Z/2^v$ one bit at a time modulo $2^{h-v}$ and multiply them by $2^{v/2}$. This gives at most four classes at depth $h-v/2$. For odd targets the bound follows because the product of the sum and difference of two odd roots vanishes modulo the required power, and one of those two terms has valuation one unless the modulus is already tiny.

Stop as soon as this root description has depth at least $T$ and $h-1\ge T$. This occurs by $2T$. The second condition is automatic here when the first holds, since the missing half is even. Add $a/2$ to each class and reduce modulo $2^T$. One class contains $p$. [The uniform small-root calculation](93-binomial-lifts.md) recovers a proper factor in polynomial time, with no balance assumption. The [local valuation formula](01-signatures.md) then gives every requested decision on this input.

## 3. Measurement and scope

[The table](carry-pairs.csv) covers all 18,181 distinct odd semiprimes through 100,000. The 9,085 sum cases and 9,096 difference cases passed both full reconstruction and the short residue check. The short calculation used 92,159 distinct two-bit answers across inputs and returned 52,786 residue candidates in total. The full calculation used 266,329 answers. Factors supplied the simulated carry values. These tests stop before any lattice work on the short path.

The block equality is stronger than its two-bit shadow when the carry is itself small. [Note 97](97-signed-suffixes.md) exploits that case from the input alone. [Note 98](98-carry-lift.md) instead varies the multiplier to ask a single yes/no question per digit.
