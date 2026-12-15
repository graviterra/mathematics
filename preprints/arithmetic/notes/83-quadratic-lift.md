# Recovering the negative powers from the answer itself

Research derivation • 14 December 2026

In the quadratic interpolation of [note 82](82-small-degrees.md), the terms with negative powers of the sampling parameter have additional structure. Their coefficients are power sums with the unknown cofactor as endpoint. The first residue already locates this endpoint modulo each prime, sufficiently well to compute the next correction. Repeating the correction reduces the number of samples.

**Theorem.** Suppose $N>1$ is squarefree, has at most $w$ prime factors, $w\ge2$, and every prime factor exceeds $2w-1$. Put $K=w-1$, $m=\max(1,w-2)$. The following $m$ complete quadratic sums of precision $N^K$ suffice to factor $N$ in deterministic polynomial additional time for $w=O(b)$:
$$
              Q(t)=\sum_{x=1}^N\frac{tN}{tN+x^2}\pmod {N^K},
                                   \quad 1\le t\le m.          \tag{1}
$$
Only one linear combination of the answers is used. In particular, for up to three primes one unmodified quadratic sum modulo $N^2$ is sufficient. No bound on the cost of evaluating (1) better than direct summation is claimed here.

The hypotheses on $w$ and prime sizes can be arranged without the factors once squarefreeness is known. For example take the least $w\ge2$ with $(2w)^{w+1}>N$, strip primes through $2w-1$ and use the same $w$ on the residual if it exceeds 1. A tighter sufficient condition is that the product of the smallest $w+1$ primes above the cutoff exceeds the residual.

## 1. Kill just the unknown part

Work first at a fixed $p\mid N$ and put $q=N/p$. Let $P_s(Y)=\sum_{y=1}^Y y^s$ for nonnegative integer $Y$. This is a polynomial of degree $s+1$ expressible in the basis $\binom{Y}{a}$ for $1\le a\le s+1$ with integer coefficients by finite differences. For $s\le2K-2$ its coefficient denominators are units modulo every prime of $N$.

The positions $x=py$ in (1) give
$$
       \sum_{y=1}^q\frac{1}{1+Ny^2/(tq^2)}
          \equiv q+\sum_{j=1}^{K-1}(-N)^j t^{-j}
                       P_{2j}(q)/q^{2j}\pmod{p^K}.              \tag{2}
$$
The other positions give the positive powers
$$
     \sum_{j=1}^{K-1}(-1)^{j-1}N^j t^j
                  \sum_{\substack{1\le x\le N\\p\nmid x}}x^{-2j}.
$$
The inner sum is zero modulo $p$ because there are $q$ complete periods modulo $p$ and $0<2j<p-1$. To prove the vanishing multiply the nonzero residues by a unit whose $2j$th power is different from one. Such a unit exists by the polynomial root bound. Thus the $j=K-1$ term, when present, is already zero modulo $p^K$.

Use the weights
$$
      a_t=(-1)^{t-1}\binom mt,\qquad U=\sum_{t=1}^m a_t Q(t),
      \qquad \lambda_j=\sum_{t=1}^m a_t t^{-j}\pmod {N^K}.
$$
The weights sum to 1 and kill degrees 1 through $m-1$ by the $m$th finite difference at zero. This removes all remaining positive powers, including when there are none. Hence
$$
 U\equiv q+\sum_{j=1}^{K-1}(-N)^j\lambda_j P_{2j}(q)/q^{2j}
                                                  \pmod{p^K}. \tag{3}
$$
A full two-sided interpolation is unnecessary. Equation (3) holds for different $q$ in the different components of the same integer $U$.

## 2. Successive corrections without the primes

Start with $Y_1=[U]_N$, using least nonnegative residues. For $h=2,\ldots,K$ take
$$
      Y_h=\left[U-\sum_{j=1}^{h-1}(-N)^j\lambda_j
                      P_{2j}(Y_{h-1})/Y_{h-1}^{2j}\right]_{N^h}. \tag{4}
$$
All denominators are units. Indeed $Y_1\equiv q\pmod p$ is a unit at each $p$. If $Y_{h-1}\equiv q\bmod p^{h-1}$, substituting it for $q$ in the rational function after $\lambda_j$ preserves the value modulo $p^{h-1}$. Multiplication by $N^j$ gains at least one power of $p$. By (3), $Y_h\equiv q\bmod p^h$, completing the induction. Every step uses just $N$, the previous approximation and the known weights.

The size of $Y_{h-1}$ in bits is $O(bw)$. To compute $P_s(Y_{h-1})$, tabulate differences of $1^s,2^s,\ldots,(s+1)^s$ and multiply their leading entries of order $a-1$ by $\binom{Y_{h-1}}a$. All binomial lower indices are $O(w)$. No loop to the integer endpoint $Y_{h-1}$ is needed.

## 3. Saving the last moment

Set $Y=Y_K$. For every $1\le j\le w-1$ compute
$$
                 s_j=[Y^j]_{N^j}=\sum_{p\mid N}(N/p)^j .
$$
The congruence follows component by component as in [note 81](81-complete-kernel.md). The first moment is also exact because $\sum_{p\mid N}1/p\le w/(2w)<1$. Use the Newton identities on all these moments to get the elementary symmetric sums $E_1,\ldots,E_{w-1}$ of the cofactors, padded with zeros. If there are $r$ distinct primes,
$$
          E_{w-1}=
          \begin{cases}
              0&r<w-1,\\
              N^{w-2}&r=w-1,\\
              N^{w-2}\sum_{p\mid N}p&r=w.
          \end{cases}
$$
Indeed the product of the $r$ cofactors is $N^{r-1}$ by squarefreeness. Thus append $E_w=N^{w-1}$ if $E_{w-1}>N^{w-2}$ and zero otherwise. The monic polynomial with coefficients $(-1)^j E_j$ has exactly the cofactor roots and possible zeros. Discard the zero roots, find the positive integer roots by the sign-variation bisection of note 81 and divide $N$ by each. Here the roots are the cofactors themselves, so no square root is taken.

## 4. A worked example

For $N=1001$ choose $w=3$ since $6^4>1001$ and trial division through 5 removes nothing. The one direct sum gives $U=356667\bmod 1001^2$. Then $Y_1=311$ and
$$
        Y_2=\left[U+N(Y_1+1)(2Y_1+1)/(6Y_1)\right]_{N^2}
            =812122.
$$
The first two power sums are 311 and 34659. Therefore $E_2=(311^2-34659)/2=31031>N$. Append $E_3=N^2$. The cubic has roots $77,91,143$, giving $13,11,7$. No factor was used to correct the measured sum.

## 5. Checks and scope

The original [two-sided interpolation with a smaller prior bound](quadratic-rough.csv) worked on four products of three or four primes. The [successive correction table](quadratic-lift.csv) then covered 503 distinct inputs. There were 307 primes, 189 products of two primes, four products of three, two products of four and one product of five. All 674 observed sums were computed by direct modular summation over 4,545,374 positions in total. All 1,159 integer moments and complete factor lists agreed. In 485 cases $Y_K$ differed from the raw combination $U$.

For $N=1062347=11\cdot13\cdot17\cdot19\cdot23$ the method used $3Q(1)-3Q(2)+Q(3)$ modulo $N^4$. The direct cost was 3,187,041 positions. The lift has polynomial bit cost, whereas the cost of obtaining this combination in general remains the central open operation. The method can be used after the repeated-prime reduction of note 82. It does not by itself test squarefreeness.
