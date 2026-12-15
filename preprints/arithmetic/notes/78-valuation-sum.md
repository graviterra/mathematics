# Exact gcd from alternating sums of one rational function

Research derivation • 14 December 2026

We return directly to the two dyadic central binomials. The construction here gives the **whole gcd**, including partial contributions to repeated prime powers, using two values of a summatory function. It is unnecessary to separate the unknown primes that have the same normalized valuation. All parameters and the summand can be computed from the input alone.

The main unresolved operation is evaluating the alternating sums at exponentially large endpoints. Every summand has polynomial bit cost. Scanning the range still takes exponentially many steps in general.

## 1. A finite table of slopes

Let $b$ be the bit length of $N\ge2$. Choose the least positive integer $w$ with
$$
                          (2w^2+1)^{w+1}\ge2^b.
$$
This parameter exists with $w\le b$. Remove every prime through $2w^2$ by trial division, including its full multiplicity. Compute its contribution to the required gcd by [the floor formula](01-signatures.md). Call the remaining modulus $M$. If $M=1$ the algorithm is finished.

For every $p^e\parallel M$ one has $1\le e\le w$ and, for $1\le x\le2^b$, $0\le\nu_p(x)\le w$. Indeed $p\ge2w^2+1$ and its power $p^{w+1}$ cannot equal a power of two. Prepare the distinct fractions
$$
 \mathcal R=\{h/e:0\le h\le w,\ 1\le e\le w\}
            =\{r_0<\cdots<r_m\},\qquad r_j=a_j/c_j
$$
in lowest terms with positive denominators. For consecutive fractions use the integer pair
$$
                 A_j=a_j+a_{j+1},\qquad B_j=c_j+c_{j+1}.
$$
Its ratio is strictly between the two fractions. Starting at $u_0=0$, $v_0=\sum_{j<m} B_j$, set
$$
               u_{j+1}=u_j+A_j,\qquad v_{j+1}=v_j-B_j .
$$
The promised rational function is
$$
 L_M(X)=\frac{\sum_{j=0}^m r_j M^{u_j} X^{v_j}}
                  {\sum_{j=0}^m     M^{u_j} X^{v_j}}.           \tag{1}
$$
There are $O(w^2)$ terms and both exponents are $O(w^3)$. Clearing the small coefficient denominators, if desired, costs at most the bit length of $w!$ in each coefficient. All integer values needed for a single evaluation have polynomial bit length in $b$.

## 2. What one evaluation measures

For every $1\le x\le 2^b$, the reduced denominator of $L_M(x)$ is coprime to $M$. For each $p^e\parallel M$,
$$
              \boxed{L_M(x)\equiv \nu_p(x)/e\pmod p.}            \tag{2}
$$
One must cancel before taking the modular inverse. The displayed denominator in (1) can be highly divisible by $p$.

**Proof.** Put $h=\nu_p(x)$ and $r=h/e$. The valuation of term $j$ in the denominator is $e u_j+h v_j$. Its change at the next term is
$$
                eB_j(A_j/B_j-r).
$$
It is negative before the position labeled $r$ and positive afterward. The term of strictly least valuation is therefore the one with that label. Divide both sums by that term in the local field. Every other ratio is a multiple of $p$, and every $r_j$ is integral at $p$ because $c_j\le w<p$. The denominator becomes one and the numerator becomes $r$ modulo $p$. This proves (2), including the label zero. Distinct primes can select different terms in the same evaluation.

For example $M=143=11\cdot13$ has $w=2$. The labels are $0,1/2,1,2$, with monomials $X^8,MX^5,M^3 X^2,M^6$ in that order. At $x=121$, the label at 11 is 2 and the label at 13 is 0. At $M=121$, the same list of exponents at $x=11$ selects $1/2$.

## 3. Dyadic endpoint calculation

For each requested $k$ set
$$
                 S_k=\sum_{x=1}^{2^k}(-1)^{x-1}L_M(x)\pmod M .
$$
Since $p$ is odd, the valuation of $2x$ equals that of $x$. Subtracting twice the even terms in the ordinary sum gives
$$
        S_k\equiv
          \frac{\nu_p((2^k)!)-2\nu_p((2^{k-1})!)}{e}
        = \frac{\nu_p(C_k)}e \pmod p.                            \tag{3}
$$
This uses all levels, including those above $e$. Only the residues modulo each prime matter. For example one may reuse the value at the odd part of $x$ for each even position. The sum can change modulo higher powers while (3) remains true.

Put $T=S_i+S_j\bmod M$ with repetition allowed. The individual valuations of $C_k$ are at most $w$ by the carry formula, so use the output list
$$
                    \mathcal T=\{a/d:0\le a\le2w,\ 1\le d\le w\}
$$
without duplicates, in lowest terms. Two distinct labels cannot agree modulo any remaining $p$. Their nonzero cross difference has absolute value at most $2w^2<p$. Hence the following integers partition $M$ into pairwise coprime full components:
$$
             M_{a/d}=\gcd\left(M,(dT-a)^w\right).
$$
Indeed the prime $p$ contributes its entire power to exactly the component indexed by $(\nu_p(C_i)+\nu_p(C_j))/e$. Consequently
$$
 \boxed{\gcd(M,C_i C_j)=
       \prod_{\substack{r\in\mathcal T\\r\ge1}} M_r
       \prod_{\substack{a/d\in\mathcal T\\a<d}}
                              (\sqrt[d]{M_{a/d}})^a.}            \tag{4}
$$
The roots are exact because the reduced denominator $d$ divides every associated exponent $e$. This includes $a=0$, with $d=1$. Use ordinary integer root algorithms, with no factorization of $M_r$. Finally multiply by the gcd contribution removed in section 1. The decision is equality to $N$.

For the decision alone, after checking the small primes, there is a single modular zero condition
$$
                  \left(\prod_{a/d\in\mathcal T,\ a\ge d}
                                    (dT-a)\right)^w=0\bmod M .
$$
Thus a polynomial-time algorithm for the indicated rational sums, even one returning arbitrary lifts of the correct residues modulo the primes of $M$, would solve the full problem. The sum endpoints are dyadic. [The endpoint degree theorem](79-endpoint-degree.md) explains a difficulty with demanding the same shortcut at every intermediate endpoint.

## 4. Size of this particular construction

There is a restricted optimality property for the monomials in (1). For adjacent labels $a/c<a'/c'$ one has $a'c-ac'=1$. On $[0,1]$ this follows by the usual construction of Farey fractions, starting from $0/1,1/1$ and inserting the mediant of each adjacent pair whenever the denominator bound permits. For a determinant-one pair any intermediate reduced vector is a positive integral combination of the endpoints by matrix inversion. Thus the first possible denominator is $c+c'$, the inserted fraction is forced and the new determinants are one. The part above 1 follows by reciprocation. The argument includes the junction at 1.

Consider any finite set of monomials with nonnegative integer exponents $M^u X^v$ such that the minimum of $u+r v$ is unique at every label $r\in\mathcal R$, with different minimizing monomials at consecutive labels. If the minimizers at $a/c,a'/c'$ have respective exponents $(u,v),(u',v')$, then $v>v'$ and
$$
                     a/c<(u'-u)/(v-v')<a'/c'.
$$
The positive-combination argument gives $u'-u\ge a+a'$ and $v-v'\ge c+c'$. Summing proves simultaneous minimality of both exponent spans in (1). This bound concerns the specified mechanism of unique minima. It gives no lower bound on general evaluation or circuit size.

## 5. Checks and costs

The [direct scan](valuation-scan.csv) verified the entire gcd on 274,430 unordered pairs over $2\le N\le4095$ against independently formed integer binomials. It found 77,401 positive decisions. There were 12,372 pairs with more than one residual output group and 911 with a strictly fractional positive label below one. Across all inputs 5,015,982 odd positions were evaluated exactly. The code reused these values at even positions and checked every accumulated dyadic result modulo the primes separately.

The [depth checks](valuation-depth.csv) evaluated (1) at 318 selected integers over 20 moduli. The 533 local comparisons included exponents through eight and 54 positions with different labels at different primes. For ten small inputs the true rational sums, including independent evaluations at the even integers, were formed before any modular reduction. All 57 dyadic endpoints agreed. The larger tests checked individual terms only.

The trial division and all work outside the two sums are polynomial in $b$. Direct evaluation of the sums costs $O(2^{\max(i,j)}\operatorname{poly}(b))$ bit operations, and the largest integer binomials were used only as external comparators in small tests. The construction does not yet give the required polynomial-time bound.
