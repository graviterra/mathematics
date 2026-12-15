# Recovering every prime from parity on the ordinary divisors of the input

Research derivation and finite checks • 15 December 2026

**Theorem.** For odd $N>1$, consider the following parity question with an auxiliary prime $q\ge7$, $q=3\bmod4$, $q\nmid N$, a nonzero residue $c$ and up to two units $a_j\bmod N$.
$$
 \boxed{\quad
 \sum_{\substack{d\mid N\\d=\pm c\bmod q}}
                   \prod_{j\in J}[(a_j/d)=-1]\pmod2,\qquad |J|\le2 .
 \quad}                                                            \tag{1}
$$
The empty product is allowed. There is a randomized reduction with verified answers from factorization to these bits using expected polynomial time and auxiliary primes of polynomial magnitude in the bit length $b$. Conversely a supplied factorization gives all the bits deterministically in polynomial time. This handles arbitrary multiplicities. Removing twos first and using the recovered powers in [note 196](196-interval-masses.md) gives the requested averages.

These are ordinary divisors of $N$ itself, with no squarefree or pairwise coprimality condition. Each observation is a bit. The marks are Jacobi symbols with the candidate divisor as denominator. This result does not replace the marked parities by unmarked ones. The moduli in the marks can be as large as $N$. An efficient public evaluation of (1) is the remaining problem here.

## 1. Decoder

Sample $k=b+2$ independent uniform units and use every subset of at most two positions among them in (1). By [note 272](272-binary-moments.md) the hidden columns at the primes of $N$ are independent except with probability at most $1/4$. The same list must be used at every auxiliary prime in a trial. Form the coefficient lists of [note 273](273-two-markers.md) using a log to a primitive root of $q$, reduced modulo $m=(q-1)/2$. This is precisely the grouping up to sign in (1).

Discard a modulus on failure of either unit test, a tied active subspace or an inconsistent linear solve. For independent marks, the output at any accepted modulus is correct for each active column. A binary column identifies the same hidden prime across all accepted moduli. Missing entries for inactive primes are omitted. Section 3 proves a polynomial supply on which **all** columns are active and separated.

For a prime $p^e\parallel N$ write
$$
               x=p^2+p^{-2},\qquad y=p^{2(e+1)}+p^{-2(e+1)} .
$$
For odd $e$ recover the integer $N^2x$ by CRT once the product for that column exceeds $2N^4$. For even $e$ recover both $N^4(x+y)$ and $N^4xy$ once the product exceeds $4N^8$. These quantities are integral because $2(e+2)\le4e$ when $e\ge2$. Their magnitudes obey the stated bounds by $p^e\le N$. The local decoder already distinguishes the two cases by its output length. In the second case solve the monic quadratic with the indicated sum and product after scaling both roots by $N^4$. Explicitly the constant term is $N^4$ times the second recovered integer. The smaller root is $N^4 x$ since $y>x$.

In either case write the result as $T=Jx$, $J=N^2$ or $N^4$. The larger root of $Z^2-TZ+J^2$ is $Jp^2$. Divide by $J$ and take an integer square root. Verify all primes by primality testing, remove their full powers from $N$ and require remainder one. A partial collection of columns never suffices for acceptance unless it in fact accounts for the entire input. Reject inconsistent trials, including any nonintegral or invalid root. All linear algebra, CRT, integer root and verification steps cost polynomial time. No attempt to solve an arbitrary discrete logarithm is involved since the entire auxiliary group is small.

## 2. Two facts about sparse powers

For a positive odd $m>1$ with least prime factor $r$, a nonzero binary polynomial of degree below $m$ and weight less than $r$ cannot vanish modulo $\Phi_m$. For $m=p^a$ any multiple of $\Phi_{p^a}$ of degree below $p^a$ has $p$ identical blocks of length $p^{a-1}$. This proves the assertion and the independence of any fewer than $p$ distinct monomials on the set of primitive roots. For general $m$ work over the algebraic closure of $\mathbb F_2$. The primitive roots correspond to all products of primitive roots in the coprime prime-power coordinates. Each monomial evaluates as the tensor product of the evaluation vectors of its exponent reduced on these coordinates. On each coordinate fewer than $r$ different vectors occur, so they are independent by the prime-power case. All distinct tuples of these independent vectors are independent. This proves the assertion. Equivalently one can use evaluation matrices and their left inverses.

For a hidden prime define the rational function over $\mathbb F_2$
$$
      F_e(Z)=\frac1{Z+Z^{-1}}
             +[e\ {\rm even}]\frac1{Z^{e+1}+Z^{-(e+1)}}.
$$
It is nonconstant. For even $e$ the second term has a pole at a primitive $(e+1)$st root away from one and the first does not. For odd $e$ this is immediate from the first term. In particular $F_e(X)+F_f(Y)$ is a nonzero rational function in independent variables for all positive $e,f$.

Clear denominators in the last expression using the product of at most four Laurent binomials. The resulting nonzero numerator has at most $4\cdot 2^3=32$ terms before cancellation. The degrees in each direction have absolute values at most $b+2$, because at a single prime the two possible exponents are 1 and $e+1$. At a modulus with both unit tests passed and the local denominators nonzero, the binary covariance weights of note 273 are precisely $F_e(T^{v(p)})$.

## 3. A public polynomial stopping rule

For the proof let $J_0=4(b+2)$. Remove from the auxiliary list all primes that divide any of the following nonzero differences. Here $p_i$ range over the unknown distinct primes, $i\ne j$, and $h^+=\max(h,0)$, $h^-=\max(-h,0)$.
$$
 \begin{split}
   &p_i^{2a}-1,\qquad 1\le a\le J_0,\\
   &p_i^{2a^+}p_j^{2c^+}-p_i^{2a^-}p_j^{2c^-},
         \qquad |a|,|c|\le J_0,\quad(a,c)\ne(0,0).
 \end{split}                                                       \tag{2}
$$
Uniqueness of prime factorization gives nonvanishing. The first line forces the reduced label at $p_i$ to have order above $J_0$, since zero label means residue $\pm1$ modulo $q$. This ensures both unit tests and activity for every prime. In particular it covers $3(e_i+1)$ and $e_i+2$. The second line forces distinct terms of each nonzero numerator of section 2 to remain distinct after substitution and reduction of the exponents modulo $m$. Indeed a collision would make one of the indicated products equal up to sign before squaring. Exponent differences are bounded by $2(b+2)$.

Restrict the guaranteed supply to $m$ with no prime divisor through 32. The sparse polynomial fact in section 2 proves the substituted numerator cannot vanish modulo $\Phi_m$. Thus **the entire list of covariance weights is pairwise distinct**. There is no rank tie in the splitting method when the marks are independent. This is a sufficient test on the supply for the proof, while the algorithm can try all eligible primes and stop early upon verification.

The algorithm never needs the numbers in (2). The total base-two log of their absolute product is bounded, for example, by the public integer
$$
        U=4J_0 b\left(bJ_0+b^2(2J_0+1)^2\right).
$$
There are at most the parenthesized number of terms and each absolute difference is below $2^{4J_0 b}$. Enumerate eligible primes in order until the product of the restricted primes coprime to $N$ exceeds $2^{U+8b+4}$. Deleting every possible bad prime in (2) still leaves product exceeding the larger CRT bound. This is a very loose bound.

To justify polynomial magnitude it suffices to use the [prime number theorem for a fixed arithmetic progression, Theorem 2.1](https://academic.csuohio.edu/soprunov-ivan/wp-content/uploads/sites/93/2023/02/primes.pdf). Take the progression $-1$ modulo the **fixed** integer $4\prod_{3\le p\le32,\ p\ {\rm prime}}p$. Each such prime $q$ has $q=3\bmod4$ and $(q-1)/2$ coprime to every prime through 32. In $[X/2,X]$ their total log weight is bounded below by a positive constant times $X$ for sufficiently large $X$. Omitting prime factors of $N$ costs at most $b$ bits. Thus the stopping magnitude is polynomial in $b$, with no assumption about primes in progressions of growing modulus or a zero-free region beyond this classical theorem.

For independent marks every prime of $N$ is recovered by that cutoff. Repeating with fresh marks upon failure gives the claimed expected polynomial cost **outside evaluation of (1)**. The public cutoff includes an enormous fixed constant in its existence proof. The experimental stopping points were much smaller and do not test that asymptotic constant.

## 4. Reverse direction

With the prime powers known, for a fixed requested $J$ use the group $\mathbb Z/m\times\mathbb F_2^{|J|}$. Begin at the identity and convolve modulo two with one list per prime. For $p^e$ put one contribution at $(jv(p),j\boldsymbol\lambda(p)|_J)$ for each $0\le j\le e$. Read the target residue with the selected bits all one. The group has size at most $4m$. This proves polynomial cost even when $N$ has too many divisors to list.

## 5. Tests, including discarded information

The [direct census](original-parity.csv) used 878 odd inputs through 2,047 coprime to the three mass conductors. A square-root scan generated ordinary divisors before reference factorization. The decoder used only the parity lists, public parameters and the input for verification. Across successful trials it visited 10,316 auxiliary primes, rejected 861 first unit failures, 1,286 cubed unit failures, 621 ties and 12 inconsistent first moments. The other 7,536 yielded 13,397 valid local prime readings. The recovered lists contained 1,539 distinct-prime entries, 134 at even exponent. All 27,218 masses matched. Six earlier mark lists failed and were checked for dependence. The operational totals refer to the accepted trials.

The [additional controls](parity-controls.csv) used supplied factorizations to generate divisor lists for 35 inputs through 191 bits, including twelve-prime and all-even cases. Of 1,238 auxiliary moduli, 1,000 were usable. The decoder recovered 115 prime entries including 15 at even exponent, with 3,109 local readings and 1,085 exact mass comparisons. These are checks of the reconstruction. The 191-bit case does not constitute a factorization from the product alone.

For example, at $N=91$ the auxiliary prime 23 assigns the same binary covariance value to the two prime columns. That modulus is discarded. At 11 the two columns give $x_p$ residues 3 and 7. At 31 they give 6 and 3. The binary columns keep these readings associated with their primes even when the numerical ordering changes.

The direct implementation of (1) still scans possible divisors. The point of this reduction is that the open measurement has a fixed number of Jacobi tests per bit and uses only the original input. It does not require obtaining data on any power of $N$, a high-precision sum or a third-order array.
