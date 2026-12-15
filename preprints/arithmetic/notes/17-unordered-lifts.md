# Two lifts of unordered factor pairs collapse to two root bits

The full symmetric product parity counts only squares, because $(x,y)$ and $(y,x)$ cancel. Here we count each distinct pair once. That is the orientation required when searching for a factor. There is still a gap between lifting twice and enforcing exact multiplication.

## The formula

Let $h\ge4$, $B=2^h$, $N$ odd. Write
$$
 U_s(h,N)=\#\{0<x<y<B:xy\equiv N\bmod 2^{h+s}\}\bmod2 .
$$
The congruence forces both numbers to be odd. The parameter $s$ counts how many bits of the product are tested beyond the bit length of the operands.

For one extra bit, $U_1(h,N)=[N\equiv7\bmod8]$. For two extra bits, write $r_j$ for bit $j$ of $r$, with the units bit indexed by zero. XOR is addition modulo two.

| $N\bmod8$ | $U_2(h,N)$ | Choice of $r$ if used |
|---:|---|---|
| 1 | $1\oplus r_2\oplus r_{h-1}$ | $r^2\equiv N\bmod4B$, $r\equiv1\bmod4$ |
| 3 | 0 | |
| 5 | $[N\equiv5\bmod16]$ | |
| 7 | $1\oplus r_{h-1}\oplus r_h$ | $r^2\equiv-N\bmod4B$ |

All permitted roots give the same answer. In the first case the two roots congruent to 1 modulo 4 differ by $2B$. In the last case negation of an odd integer flips every bit above the units bit in a fixed-width word, leaving the indicated XOR unchanged. The four roots exist for an odd right side congruent to 1 modulo 8. Modulo 8 this is direct, and at each higher precision a root and its translate by half the old modulus have squares differing by the old modulus modulo twice that modulus. Thus one of them supplies the next required bit. The bit lifting procedure of [note 16](16-deep-coefficients.md) suffices in polynomial time.

## 1. Reflection across the centre

Use the involution $(x,y)\mapsto(B-y,B-x)$, preserving $x<y$. It changes the product by $B(B-x-y)$. Modulo $2B$ this always vanishes. Only $x+y=B$ can contribute to parity. Put $L=B/2$. At those fixed pairs
$$
                   (L-x)^2=L^2-xy .
$$
Since $L^2$ is divisible by $2B$ for $h\ge3$, the required root of $-N$ must lie in $(0,L)$. Modulo $2B$ exactly one of the four roots lies there when $-N$ is a square. This proves the one-bit statement, also for $h=3$.

Modulo $4B$ and $N\equiv3\bmod4$, the two odd factors have opposite residues modulo 4, so reflection again preserves solutions. Now $L^2$ is divisible by $4B$ for $h\ge4$. If $N\equiv3\bmod8$ there are no roots. For $N\equiv7\bmod8$, among the four roots of $-N$ modulo $4B$ exactly one lies in $(0,B)$. It is in $(0,B/2)$ precisely when bits $h$ and $h-1$ of an arbitrary root agree. This gives the last row of the table.

## 2. Reflection when it changes the answer

For $N\equiv1\bmod4$, work first at modulus $2B$. The factors have the same residue modulo 4, so the reflection changes the product by $2B$ modulo $4B$. There are no fixed pairs. Exactly one element of each reflection orbit gives the desired lift to modulus $4B$.

We need the parity of the **number of orbits**. Taking the parity of the number of solutions at the lower modulus would lose this information.

* Pairs with both entries below $L$ are paired with those both above $L$. Their orbit count contributes $U_2(h-1,N)$ since $2B=4L$.
* For a pair crossing $L$, write $x=u$ and $y=L+v$ with $0<u,v<L$. Reflection sends $(u,v)$ to $(L-v,L-u)$. A second involution sends $(u,v)$ to $(v,u)$. It preserves the equation modulo $4L$ since the product changes by $L(v-u)$ and $u\equiv v\bmod4$. The two involutions commute.

The second involution descends to the set of reflection orbits. Its fixed orbits require either $u=v$ or $u=v=L/2$ from equality with the reflected pair after swapping. The latter is impossible for odd entries. With $u=v$ the reflection acts by $u\mapsto L-u$. Each fixed orbit has exactly one representative $0<u<L/2$. Consequently
$$
 U_2(h,N)=U_2(h-1,N)\oplus
      \left(\#\{0<u<L/2:u(u+L)\equiv N\bmod4L\}\bmod2\right).
$$

## 3. The recurrence telescopes

For $h\ge5$, $(L/2)^2$ is divisible by $4L$. Completing the square turns the extra count into a root of $N$ modulo $4L$ in the interval $(L/2,L)$. For $N\equiv5\bmod8$ there are none. For $N\equiv1\bmod8$ the root in $(0,L)$ lands in its upper half precisely when $r_{h-1}\oplus r_{h-2}=1$. Any root at the final precision reduces to a root at every earlier step.

At $h=4$ and $N\equiv1\bmod4$, direct enumeration of $0<x<y<16$ gives parity one exactly at residues $1,5,9,21,33,37,41,53$ modulo 64. For $N\equiv5\bmod8$ this is $[N\equiv5\bmod16]$. For $N\equiv1\bmod8$ it is $1\oplus r_2\oplus r_3$ with $r\equiv1\bmod4$. The remaining increments cancel in pairs, leaving bit $h-1$ in place of bit 3. This proves the table.

## 4. One more class and the unresolved depth

At $s=3$ and $N\equiv7\bmod8$, every solution has $x+y\equiv0\bmod8$, since $x^{-1}=x\bmod8$. Reflection works unchanged. The answer is the parity of roots of $L^2-N$ modulo $8B$ lying in $(0,L)$, still computable by lifting at most four roots.

The sum of the operands need not be fixed modulo higher powers of two. For example the pairs $(1,15)$ and $(3,5)$ have the same product 15, but their sums differ modulo 16. An obstruction already appears at $s=3$ in the other target classes.

At $N=33$, the pairs $(1,33)$ and $(3,11)$ both have admissible distinct entries when $B=64$. Their sums are 34 and 14. The reflection moves their products by different amounts modulo $8B$. There is no single offset for the whole target class in that example.

For $s=h$ the modulus is $B^2$ and all candidate products are smaller. That case directly counts unordered integer factorizations within the bound. Neither of the two lifts above reaches that general precision.

## 5. Verification

[The lift table](unordered-lifts.csv) records direct comparisons for $3\le h\le12$. Both one-bit and two-bit orbit counts matched exhaustive enumeration for all 8,184 and 16,368 targets, respectively. The $h=3$ two-bit comparison uses the recurrence with a directly evaluated smaller base. The closed two-bit formula was checked independently for all 16,352 odd targets across $4\le h\le12$. The test counts terms of a finite product table, without computing any dyadic central binomial coefficient.
