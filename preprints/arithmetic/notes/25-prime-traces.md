# One binary polynomial recovers every distinct prime

## Result

There is a single parity calculation with a linear-length binary output that determines the complete factorization of any odd $b$-bit integer $N>1$. All selection rules are fixed before any answer is seen. The witness uses multiplication, squaring, an inequality and a binary weight described below. There is no test of primality in the witness.

The decoder uses deterministic polynomial time. Computing the initial parity calculation in polynomial time remains open here. This is a different starting point from the precision-based [divisor moment theorem](24-divisor-moments.md). [Note 26](26-contraction.md) gives its size as a Boolean tensor network.

The construction needs two properties. Composite candidates must contribute even multiplicity. Distinct primes must remain individually recoverable when their binary contributions are added by XOR. Recursive square divisibility gives the first property. A field trace and a uniquely recognizable binary rotation give the second.

## 1. A parity filter for primality

Let $C(1)=1$ and for $d>1$ set
$$
                   C(d)=\sum_{z^2\mid d}C(z).
$$
Unroll this by writing $d=d_0$, $d_i=a_i d_{i+1}^2$ with positive integers, stopping when $d_i=1$. Equivalently use a fixed number of levels $J=\lceil\log_2 b\rceil$ for $d<2^b$, requiring $d_J=1$. If $d_i=1$ earlier there is just one continuation. The inequality $d_J^{2^J}\le d<2^b$ forces this terminal value. Each list has a unique list of quotients $a_i$.

**Squarefree count.** $C(d)$ is odd exactly when $d$ is squarefree. Induct on $d$. The parity is the number of squarefree $z$ with $z^2\mid d$. Those $z$ are the products of arbitrary subsets of the primes whose exponent in $d$ is at least two. This number is odd exactly for the empty set of such primes.

There is also a generating-series explanation. Modulo two the factor for one prime is
$$
       \prod_{i\ge0}(1+X^{2^i})^{-1}=1+X.
$$
The product of the first $j$ uninverted factors is $1+X+\cdots+X^{2^j-1}$. Taking the formal limit gives the identity. A related classical parity statement, for the number of **ordered** factorizations, appears in [Pollack, section 3, crediting F. Luca](https://www.pollack-math.net/facts.pdf#page=7). The nested square construction uses geometrically decreasing operand lengths. It counts a different set of witnesses.

Now set
$$
         W(d)=C(d)\,\#\{(u,v):1\le u<v,\ uv=d\}.
$$
If $d>1$ is squarefree with $s$ prime factors the second factor is $2^{s-1}$. For $d=1$ it is zero. Thus
$$
                       W(d)\bmod2=[d\text{ prime}]. \tag{1}
$$

In a weighted sum over $dq=N$ every candidate divisor has exactly one cofactor $q$. Requiring the chain and the ordered inequality independently gives exactly $W(d)$ witnesses for that candidate, even if primes repeat in $N$. The sum of the allowed bit lengths $\lceil b/2^i\rceil$ for $d_i$ and $a_i$ is $O(b)$. No list of divisors is supplied to the filter.

## 2. Encoding a prime by a full orbit

Use binary fields of dimension $m$ a power of two, all in one tower. Write $K_1=\mathbb F_2$, $\gamma_1=1$, and
$$
 K_{2m}=K_m[t]/(t^2+t+\gamma_m),\qquad
                  \gamma_{2m}=\gamma_m t .
$$
Write $\operatorname{Tr}_m(z)=\sum_{i=0}^{m-1}z^{2^i}$ for the absolute trace. Inductively $\operatorname{Tr}_m(\gamma_m)=1$. The quadratic is irreducible because $\operatorname{Tr}_m(z^2+z)=0$. Its two roots differ by one, so the relative trace of $\gamma_m t$ equals $\gamma_m$. This proves the induction. Arithmetic in the tower has polynomial bit cost by recursive quadratic multiplication.

The list
$$
          \gamma_m,\gamma_m^2,\gamma_m^{2^2},\ldots,
                     \gamma_m^{2^{m-1}}
$$
is a basis. Indeed for the Frobenius operator $S(x)=x^2$ one has $(S+1)^m=0$ and $(S+1)^{m-1}\gamma_m=\operatorname{Tr}_m(\gamma_m)=1$. Thus the successive powers of $S+1$ applied to $\gamma_m$ are independent, as is the equivalent list of powers of $S$. In this basis squaring rotates the coordinates by one place.

For any odd $d\ge3$ of bit length $h$ choose $m=m(h)$ the smallest power of two at least $2h$. Encode
$$
                  \alpha_d=\sum_{i=0}^{h-1}d_i'\gamma_m^{2^i},
$$
where $d_i'$ is binary digit $i$ of $d$. The coordinates are the digits in order from low to high followed by $m-h$ zeros. The first and last digits of the word are 1. The padding is therefore the unique longest cyclic run of zeros, longer than any run inside the word. No nontrivial rotation fixes the string. The orbit under squaring has length exactly $m$, and the original $d$ is recovered by rotating the longest run to the high end. Different integers in the same field give disjoint orbits. Different values of $m$ give disjoint orbits by their different lengths.

The general relation of binary rotation classes and irreducible polynomials is established background. See [Kopparty, Kumar and Saks](https://arxiv.org/abs/1504.00572). Here the padding gives a direct reversible encoding without indexing the set of all rotation classes.

## 3. The observed string

For $1\le k\le16b$ let
$$
       s_k=\sum_{\substack{d\mid N\\d>1}} W(d)
                   \operatorname{Tr}_{m(h)}(\alpha_d^k)
                         \quad\text{in }\mathbb F_2,\qquad
       h=\operatorname{bitlength}(d).
$$
Equivalently, sum the binary polynomial $\sum_k\operatorname{Tr}(\alpha_d^k)V^{k-1}$ over the witnesses in section 1. Hence this is a **single** weighted sum modulo $(2,V^{16b})$. Since $s_{2k}=s_k$, keeping just the odd indices takes $8b$ bits.

Let $A$ be the union of the complete Frobenius orbits of the encodings of all distinct primes dividing $N$. Inside $K_{m(b)}$, (1) gives
$$
              s_k=\sum_{\alpha\in A}\alpha^k,\qquad
        |A|=\sum_{p\mid N}m(\operatorname{bitlength}(p))<8b .
$$
For the last inequality use $m(h)<4h$ and $\sum_{p\mid N}\operatorname{bitlength}(p)\le\log_2 N+\omega(N)<2b$. All the elements of $A$ are nonzero and distinct. The following rational series is therefore reduced:
$$
       \sum_{k\ge1}s_kV^{k-1}
         =\sum_{\alpha\in A}\frac{\alpha}{1+\alpha V}
         =\frac{F'(V)}{F(V)},\qquad
       F(V)=\prod_{\alpha\in A}(1+\alpha V).
$$
Frobenius invariance gives binary coefficients. The distinct roots prevent common factors with $F'$. In particular global parity cancellation cannot hide a prime's entire orbit. This is why the weighted sum carries more information than the parity of the number of divisors.

## 4. Decoding without a search over possible primes

Recover the reduced rational series by solving the linear equations for numerator degree below $8b$ and denominator degree at most $8b$, with denominator constant 1, modulo $V^{16b}$. Two solutions agree as rational functions since their cross difference has degree below $16b$ and vanishes to that order. Cancel common factors. Equivalently find the shortest linear recurrence of the samples. The reversed denominator is
$$
                   P(Z)=\prod_{\alpha\in A}(Z+\alpha).
$$
This step can be done by ordinary binary elimination. In the experiments we used the Berlekamp–Massey recurrence algorithm.

Here is a direct way to split the orbits using only recurrence arithmetic, without a general polynomial factorization algorithm. Let $D=\deg P$ and $m_*=m(b)$. A subset $B$ of $A$ is represented by the vector
$$
               v(B)_i=\sum_{\alpha\in B}\alpha^i,\quad 1\le i\le D,
$$
with entries now allowed in $K_{m_*}$. Initially $B=A$ and the vector is known from the samples. It is zero exactly for an empty subset. Indeed the columns $(\alpha^i)_{i=1}^D$ are independent by the Vandermonde determinant and nonzero roots.

For each basis element $\eta$ of $K_{m_*}$ separate $B$ into the two trace classes of $\operatorname{Tr}_{m_*}(\eta\alpha)$. Compute the polynomial
$$
 L_\eta(Z)=\sum_{j=0}^{m_*-1}\eta^{2^j} Z^{2^j}\pmod{P(Z)}
$$
by successive squarings. It is the required bit at every root. If
$$
           Z^{i-1}L_\eta(Z)\bmod P(Z)
                    =\sum_{j=0}^{D-1}a_{ij}Z^j ,
$$
then the vector of the trace-one subset is the matrix $(a_{ij})$ times $v(B)$, with column $j$ acting on $v(B)_{j+1}$. This follows after multiplying the identity at a root by that root. The remaining vector is obtained by addition. Discard zero vectors.

The trace pairing separates distinct elements. For a nonzero difference $\delta$ the multiplier $\gamma_{m_*}/\delta$ gives trace 1, so some basis element also separates the pair. After all basis elements have been used every retained subset is a singleton. Its first entry is the root itself. There are never more than $D$ retained subsets. The exponents $2^j$ in $L_\eta$ do not require polynomials of that degree.

Group the recovered roots by squaring. Read each orbit in its field $K_m$, where $m$ is the orbit size. This is possible by the explicit tower embeddings. Change from the tower basis to the normal basis by binary elimination and undo the padding. Repeatedly divide $N$ by each decoded prime to recover its full exponent. All operations here use polynomial time. The procedure treats the input number as an integer for the final divisions and as a size bound during recovery. It needs no guesses of residue classes or prime locations.

## 5. Computing each weight with few selector bits

This observation is important when the sum is expressed by local constraints. For a fixed positive $k$ let $J$ be the positions of its one-bits. Then
$$
 \operatorname{Tr}_m(\alpha_d^k)
   =\bigoplus_{\ (j_i)_{i\in J}\in[0,h)^{J}}
       \left(\prod_{i\in J}d'_{j_i}\right)
       \operatorname{Tr}_m\left(
              \prod_{i\in J}\gamma_m^{\,2^{(i+j_i)\bmod m}}
                          \right).
$$
This is just the distributive law after squaring in characteristic two. For $k\le16b$ there are $O(\log b)$ selected positions, each specified in $O(\log b)$ bits. The trace of the product of basis elements depends only on the selectors, $h$ and $k$. It can be checked in polynomial time.

One can sum over selectors by placing their bits inside the parity calculation. Listing all selectors outside the sum may take superpolynomial time. The number of specified bits and the time to sum over all assignments to those bits are different costs.

## 6. Evidence and scope

* Direct integer counts verified (1) on every odd integer from 3 through 65,535.
* The full encoding, recurrence and trace splitting were tested on every odd integer from 3 through 511. The 255 inputs contained 420 occurrences of distinct primes across inputs and 5,340 orbit elements in all. All 9,471 dyadic decisions agreed with explicit binomial products.
* Direct expansion of the selector identity covered 1,953 choices of $d,k$ and 2,327,022 selector tuples.
* [Saved examples](prime-traces.csv) include repeated factors, the five distinct primes in $45045$ and the degree-60 polynomial for $65535$. For 45 the 96-bit sequence written as an integer with $s_1$ least significant is hexadecimal 37e08c6126e75ca45d2c2650. It agrees through the shorter observed length with the sequence for 15, as it must because their prime sets agree. Dividing the original input restores the multiplicities.

[The replay guide](REPLAY.md) distinguishes simulation of the sum from polynomial-time decoding. The calculation is a way to make individual primes recoverable from one linear-length parity output. It does not show that the output can be formed in polynomial time.
