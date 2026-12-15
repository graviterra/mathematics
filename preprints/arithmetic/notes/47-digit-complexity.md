# Binary digits of a rational number with a squared or cubed denominator

## 1. A complexity distinction

For an integer $w\ge2$ write $R=2^w-1$. Consider
$$
        H_e(c,w,T)=s_2\left(\left\lfloor\frac{2^T c}{R^e}\right\rfloor\right),
              \qquad 0<c<R^e.
$$
Use an explicit denominator, or equivalently charge $w$ in the input length. The prefix length $T$ is given in binary. Cancellation of common factors is allowed, and no coprimality promise is made on $c$.

* For $e=1,2$ the **exact** value is computable in deterministic time polynomial in $w+\log(T+2)$.
* For $e=3$ deciding the parity of $H_3$ is **$\oplus\mathrm P$-complete under polynomial-time many-one reductions**. Computing $H_3$ is **$\#\mathrm P$-complete under polynomial-time metric reductions**. The latter reduction uses one answer and subtracts a known offset. Both hardness statements hold even when $w$ and $T$ are powers of two.
* The restricted numerator giving square roots of **one** in [note 46](46-quadratic-digits.md) already suffices for deterministic factoring. The hardness proof here varies several additional parameters. It gives no completeness assertion about that restricted numerator or about the original binomial predicate.

Here $\#\mathrm P$ counts the accepting witnesses of a polynomial-time test over polynomial-length binary strings, and $\oplus\mathrm P$ asks whether that count is odd. Completeness is a reduction statement, no separation of complexity classes is assumed. The derivation makes no priority claim.

## 2. A polynomial-time evaluation for the square

Put $D=R^2$. The $j$th block of $w$ bits starts after multiplication by $(1+R)^j$. The congruence
$$
               c(1+R)^j\equiv c+cRj\pmod D
$$
makes the starting state affine modulo $D$. For bit position $1\le t\le w$ inside that block the bit equals
$$
 \left\lfloor\frac{2^t(c+cRj)}D\right\rfloor
   -2\left\lfloor\frac{2^{t-1}(c+cRj)}D\right\rfloor .
$$
Adding any multiple of $D$ to the numerator before the shifts leaves this expression unchanged. Sum for $0\le j<\lfloor(T+w-t)/w\rfloor$ and then over $t$. For $e=1$ the same formula uses just $c$ with $D=R$.

For completeness put $F(n,m,a,d)=\sum_{j=0}^{n-1}\lfloor(aj+d)/m\rfloor$. Remove the integer quotients of $a,d$ on division by $m$, adding the corresponding multiples of $n(n-1)/2,n$. The residual is zero for $n=0$ or $a=0$. Otherwise put $Y=\lfloor(a(n-1)+d)/m\rfloor$ and count the terms at least $i$ for $1\le i\le Y$. This gives
$$
                F(n,m,a,d)=nY-F(Y,a,m,m-d+a-1).
$$
The formula here uses reduced $0<a<m$, $0\le d<m$. The next normalization performs a Euclidean step. There are $O(\log m)$ such steps, all with polynomial bit lengths. This proves the first result even for exponentially long prefixes.

## 3. How many witnesses does one prefix have?

A witness is a binary position $i$, $1\le i\le T$, in a unique fixed-width encoding. Check whether $\lfloor 2^i c/R^e\rfloor$ is odd. Compute $2^i c$ modulo $2R^e$ by modular powering and compare the residue with $R^e$. This takes polynomial time in the input length. Thus the exact count is in $\#\mathrm P$ and its parity is in $\oplus\mathrm P$.

For the opposite direction we will preserve the number of solutions down to a final, explicit additive offset. The use of signs for quadratic congruences relates to [Manders and Adleman, *NP-Complete Decision Problems for Binary Quadratics* (1978)](https://doi.org/10.1016/0022-0000%2878%2990044-2). A decision reduction alone would not justify parity. The interval construction, error bounds and bijection below give the counting argument used here.

### From a verifier to subsets

For any polynomial-time witness verifier construct its polynomial-size Boolean circuit on the witness bits, with the instance fixed. Introduce one additional variable per gate, impose equivalence to that gate and force the output true. For instance $z=x\land y$ uses $(\neg x\lor\neg y\lor z)$, $(x\lor\neg z)$ and $(y\lor\neg z)$. Negations use two clauses. Every accepted witness has exactly one extension and every rejected witness has none. See also [Trevisan's notes on counting and parsimonious reductions](https://theory.stanford.edu/~trevisan/cs254-14/lecture06.pdf#page=2).

Use one base-ten column per variable and clause. For each variable create two numbers for its truth values, each with a 1 in its variable column and the number of satisfied literal occurrences in each clause column. In each clause column add two separate slack items of values 1 and 2. Target 1 in variable columns and 4 in clause columns. No column can carry even if all items are chosen. Each clause with 1, 2 or 3 satisfied occurrences has exactly one completion to 4. A clause with zero has none. This is a bijection with subsets of **indexed** positive integers, including when item values repeat. Constant or empty cases can be decided directly and mapped to fixed instances.

### From subsets to one interval of modular square roots

Let the original weights sum to $W\ge1$, with target $0\le t\le W$. Append the item $2W+1$ and raise the target by the same amount. The new item is forced. Write $n$ for the new number of items $w_i$, $W'=3W+1$ for their sum, and put
$$
             V=2t+W+1,\qquad Q=8(W'+1).
$$
The desired sign sum is $V$, using $+1$ for selected items and $-1$ for the rest. Importantly $0<V\le W'<Q/8$.

Choose $n$ different odd primes $p_i$ and the least powers $q_i=p_i^{k_i}>64nQ$. These can be generated deterministically with polynomial bit cost. For an elementary size bound, $\binom{2h}h\ge 2^{2h}/(2h+1)$ and each prime contributes a power at most $2h$ by the floor formula in [note 01](01-signatures.md), applied to $h+h$. Thus $(2h)^{\pi(2h)}\ge 2^{2h}/(2h+1)$. Taking $h=16(n+1)^2$ suffices for a polynomial sieve since $\log_2(2h)\le 5+2n$.

Set $a_i=\lfloor q_i w_i/Q\rfloor$, subtracting one if the result is a multiple of $p_i$. Then $a_i$ is positive, is a unit modulo $q_i$ and differs from $q_i w_i/Q$ by less than two. Form
$$
   N=\prod_i q_i,\qquad E_i=a_i N/q_i,\qquad
   m=\left(\sum_i E_i\right)^2\bmod N .
$$
Modulo $q_i$ every term except $E_i$ vanishes, and $E_i$ is a unit. Exactly two square roots occur there, namely $\pm E_i$, because the two differences of a putative root from $\pm E_i$ cannot both be divisible by $p_i$. The Chinese remainder theorem identifies all roots bijectively with
$$
               y_\sigma=\left[\sum_i\sigma_i E_i\right]_N,
                     \qquad \sigma_i\in\{-1,1\}.
$$
Brackets mean least nonnegative residue. Before reducing modulo one, the normalized signed sum obeys
$$
          \left|\sum_i\sigma_i a_i/q_i
                    -\frac{\sum_i\sigma_i w_i}{Q}\right|<\frac{1}{32Q}.
$$
Use
$$
        x=\left\lceil\frac{N(4V-1)}{4Q}\right\rceil,\qquad
        L=2^{\lfloor\log_2\lfloor N/Q\rfloor\rfloor}.
$$
We have $L\le N/Q<2L$. Since $1/N<1/(64Q)$, the normalized half-open interval $[x/N,(x+L)/N)$ contains the whole error band around $V/Q$. Its lower endpoint is at least $(V-1/4)/Q$ and its upper endpoint is at most $(V+3/4+1/64)/Q$. It misses every other integer band of radius $1/(32Q)$ in these units. Signed sums have absolute value below $Q/8$, so distinct sums cannot agree modulo $Q$. The interval lies strictly inside $(0,1)$. Wraparound of negative sums introduces no extra roots. We have proved
$$
        \#\{y\in[x,x+L): y^2\equiv m\bmod N\}
           =\#\{\text{original subsets summing to }t\}.
$$

### From the interval to a single binary prefix

Apply [equation (1) of note 46](46-quadratic-digits.md) with $d=1$. Both $w$ and $L$ are powers of two. Thus $T=wL$ is a power of two and
$$
               H_3(c,w,T)=T/2+\#\{\text{accepting witnesses}\}.
$$
All integers used to specify this instance have polynomial bit length. The offset is even, which gives a many-one parity reduction. Subtracting it gives the exact count with one oracle answer. Together with section 3's membership argument this proves the two stated completeness results.

## 4. Tests and interpretation

[The square table](square-digits.csv) covers 67,689 direct comparisons at 14 widths through 256. The additional large test uses numerator one, $2^w$ repetitions of $wR$ bits and a final $w+1$ bits. One full period in base $2^w$ has digits $0,1,\ldots,R-2,R$. Indeed the states are $1+jR$ for $0\le j<R$, and the extra quotient unit occurs at $j=R-1$. Its weight is $w2^{w-1}-w+1$. An earlier check incorrectly predicted $Rw/2$ rounded down and failed at $w=4$ with a computed value of 464 over 965 bits. The corrected period gives $16\cdot29=464$. All widths passed the corrected check. The largest $T$ exceeds $2^{519}$, and the floor algorithm uses no string of that length.

[The subset table](subset-digits.csv) checks 508 targets on ten lists, testing exact equality of the sets of selected masks. Across the ten lists 11,140 sign choices were examined and 5,570 original subsets were matched over all targets. The constructed binary prefixes have lengths from $2^{30}$ through $2^{302}$. Only their short descriptions and the corresponding root sets were computed. The separate small-modulus table in note 46 verifies the actual quotient and popcount step on manageable lengths. See [the replay specifications](REPLAY.md).

For the goal, an unrestricted answer to the cubic problem would already handle arbitrary parity computations. This result gives no such algorithm, and it does not imply that the target problem is $\oplus\mathrm P$-hard. [Note 48](48-stride-roots.md) fixes the target at one and varies the stride. The unit-step prefix used for factoring lacks that extra freedom.
