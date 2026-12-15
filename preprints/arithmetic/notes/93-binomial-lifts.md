# A single path through the counts of roots of binomial polynomials

Research derivation • 14 December 2026

Suppose $N=pq$ for distinct odd primes $p<q$, with $b$ bits. Neither factor nor a bound on their ratio is supplied. Define the ordinary integer count
$$
    R_N(k)=\#\left\{0\le x<N^2:\ N^2\mid x\binom{x}{k+1}\right\}.
$$

**Theorem.** A deterministic polynomial-time decoder factors $N$ using at most $\lceil b/4\rceil-1$ questions of the form
$$
                            [2^s\mid R_N(k)] .
$$
Every queried $k$ is odd, $k+1<p$, $k<2^{\lceil b/4\rceil-1}$ and $s\le2\lceil b/4\rceil-1$. There is at most one question per depth. The decoder can also save any fixed multiple of $\log b$ questions at the cost of a higher polynomial in the final search.

This is a reduction to a new count. The requested decision $[N\mid C_i C_j]$ follows from the factors by [note 01](01-signatures.md). Conversely [note 02](02-linear-reduction.md) supplies the factors on this promise from an oracle for that original decision. No call equating a count bit with an individual dyadic binomial test is assumed.

## 1. What one repeated root buys

Whenever $k+1$ is below every prime dividing $N$, even with arbitrary multiplicities,
$$
      \boxed{R_N(k)=\sum_{\substack{0\le y<N\\N\mid\binom{y}{k+1}}}
                               \gcd(N,y)=\prod_{P\parallel N}^{*}(P+k).} \tag{1}
$$
The star means one factor for each full prime power $P=p^e$. Indeed $(k+1)!$ is a unit modulo $N^2$, and the polynomial after clearing the denominator is
$$
                       X^2(X-1)\cdots(X-k).
$$
No prime under consideration divides two distinct linear factors evaluated at the same integer. Modulo $P^2$ there are $P$ solutions at the double root, namely the multiples of $P$, and one solution at each of the other $k$ roots. Reducing to $P$ gives precisely the solutions of $\binom y{k+1}=0\bmod P$. Their numbers of lifts are $P$ at zero and one elsewhere. Combining over primes gives (1), including the gcd weight. The corresponding simple-root count without the extra $X$ would just be $(k+1)^{\omega(N)}$.

In the two-prime case the entire answer is
$$
                    R_N(k)=N+k(p+q)+k^2.                         \tag{2}
$$
The question about a large set of lifts is now a test of a particular residue of the unknown sum $p+q$. This identity explains the remaining computational problem. Substitution of the unknown sum is not a public evaluation.

## 2. One question per binary digit

Start at $t=1,r=1$. Maintain that $r$ is the least residue of **one** prime modulo $U=2^t$. We need not know which. The other residue is $z=[Nr^{-1}]_U$. If either residue exceeds one and divides $N$, it gives a factor immediately. In the stated depth range both residues are below $N$. Otherwise $p,q>U$, since a smaller prime would have appeared as its own residue and both primes are odd.

Take
$$
             k=U-r,\qquad
             h=\begin{cases}t&r=z,\\ \nu_2(|z-r|)&r\ne z,\end{cases}
             \qquad s=t+h+1 .
$$
Here $1\le k<U$ and $k+1\le U<p$. Thus the decoder establishes the promise of (1) **before** it needs that formula.

One factor in $(p+k)(q+k)$ has valuation at least $t$. If $z\ne r$, the other has valuation exactly $h<t$. If $z=r$, both have valuation at least $t$. In either case the sum reaches $s$ exactly when a prime in the selected residue has the next digit one. On yes replace $r$ by $r+U$. On no keep $r$. Then increase $t$ by one. This proves the invariant even when the two paths separate after a long common part.

For example take $N=77$. At $t=1$, $r=z=1$, $k=1$, $s=3$ and the count is 96. The next residue is 3 modulo 4. If continuing through all digits, $r=z=3$, $k=1$, $s=5$ and 96 still passes. At depth three the two residues are 7 and 3. With $r=7$ the divisibility check on $r$ itself has already found the factor. This example illustrates the path without truncating it at the earlier lattice bound.

A full traversal until a divisor appears takes at most $\operatorname{bitlength}(p)-1$ questions. For the shorter theorem stop at $T=\lceil b/4\rceil$ and use the following integer calculation.

## 3. Uniform termination for every size of factor

One can try **both** final residues but the argument works with just $r$. For any divisor $D>1$ of $N$ with $D\equiv r\bmod U$, set
$$
                 D=r+Ux,\qquad A=[rU^{-1}]_N.
$$
Then $D\mid A+x$. Try $m=1,\ldots,b-1$ for the dyadic size $2^m\le D<2^{m+1}$. The correct guess has
$$
       0\le x<2^{m+1-T}\le2^{1+m^2/b}
$$
by $(m-b/2)^2\ge0$. If $\lfloor m^2/b\rfloor<3$ enumerate this bounded interval. Otherwise take $Y=2^{\lfloor m^2/b\rfloor-3}$. The interval has length less than $32Y$, and can be covered by a bounded number of translates of $[-Y,Y]$.

For a center $a$ use the triangular lattice of [note 08](08-two-intervals-and-small-roots.md) with dimension $b$, exponent $m$, lower bound $2^m$, and linear form $A+a+Z$. Column $j$ is scaled by $Y^j$. Its determinant is $N^{m(m+1)/2}Y^{b(b-1)/2}$. The base-two logarithm of the bound for the first reduced vector's 1-norm, divided by $(2^m)^m$, is at most
$$
 \begin{aligned}
 &\tfrac12\log_2 b+\tfrac{b-1}4+\tfrac{m(m+1)}2
                         +\tfrac{b-1}2(m^2/b-3)-m^2\\
 &\qquad=\tfrac12\log_2 b-\tfrac54(b-1)+\tfrac m2-\tfrac{m^2}{2b}\\
 &\qquad\le\tfrac12\log_2 b-\tfrac54(b-1)+\tfrac b8<0
 \end{aligned}
$$
for $b\ge4$. The reduction parameter is $3/4$. Consequently after undoing column scaling the nonzero integer polynomial $H$ has $|H(x-a)|<D^m$ and $D^m\mid H(x-a)$. Its integer roots include $x-a$. Use [Lenstra, Lenstra and Lovász](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) for lattice reduction and polynomial factorization, then verify each reconstructed divisor by ordinary division. The entries have polynomial bit length. No independence assumption on multiple polynomials is needed.

For a fixed integer $K\ge0$ one may instead take $T=\max(1,\lceil b/4\rceil-K\lfloor\log_2 b\rfloor)$. This multiplies the interval length by at most $b^K$ without changing the lattice radii. The additional translated intervals or direct checks are still polynomially many.

## 4. Checks and scope

The [path census](lift-path.csv) used all 18,181 distinct odd semiprimes through 100,000. The shorter search used 46,211 questions, including 28,398 at which the residues coincided. It reached a factor by direct division at or before the target depth on 10,362 inputs. For the others a small exhaustive congruence scan verified the residue pair. A separate full traversal found both factors on all inputs with 62,789 questions in total.

For $N\le350$ all 76 short-path questions were checked by scanning the entire domain modulo $N^2$, covering 4,043,068 integers. For $N\le2000$ all 647 were checked using the middle expression of (1) over 694,817 integers. Larger counts in this census were supplied by (2).

The [12 lattice certificates](lift-certificates.csv) use earlier test semiprimes between 64 and 161 bits. A power-of-two radius and a translated interval containing the larger prime's quotient were chosen using the reference answer. Each row verifies the small-root step on that interval using a dimension-nine lattice and exponent four. This is a certificate test, separate from a blind search over all intervals. The general time guarantee uses the dimension-$b$ proof above. The installed SymPy reducer stopped at an internal assertion on the first attempt. The recorded rows use a separate exact rational reduction and admit direct integer checks.

Even if the residues currently coincide, the low bits of $N$ do not in general specify which child occurs. The cost of computing the count bit from $N,k,s$ remains unresolved.
