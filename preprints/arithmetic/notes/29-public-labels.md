# Which public labels can carry the missing signal?

[Note 28](28-disagreement.md) permits a weak correlation with a quadratic label of an unknown prime, or with the squared difference of the two labels for a semiprime. A natural experiment is to generate many candidate labels cheaply from $N$, using powers, products and quotients of known integers. There is a limit on how often such a scheme can hit.

## 1. A bound that can be checked before making any predictions

Use a list of distinct auxiliary primes $q$ with $q\nmid N$, $q-1=r_q\ell_q$, $\ell_q$ prime and odd, and $r_q\le Y$. Use the same map $a$ in each field as in note 28. For a positive rational $z=A/B$, in lowest terms, put
$$
           h(z)=\operatorname{bitlength}(\max(A,B)).
$$
At primes not dividing $AB$ use $a(z)=a(A)-a(B)$. Omit undefined guesses. Put $w_q=\lfloor\log_2 q\rfloor$ and $W=\sum_q w_q$.

Let $\mathcal Z$ be any finite pool of such rationals. It can depend on $N$ and the entire batch of auxiliary moduli. The numerical bound charges for **all distinct candidates**, even when different ones are used at different moduli. We can test $\gcd(A,N)$ and $\gcd(B,N)$ for every candidate directly. If a proper factor is found that branch has already made progress.

**Semiprime bound.** Let $N=uv$ for distinct odd primes. Assume no pool element is $u/v$ or $v/u$, as is automatic after the gcd check passes without a split. Then
$$
 \boxed{\displaystyle
   \sum_{\substack{q:\ a(z)^2=D_q(N)\\
                    \text{for some }z\in\mathcal Z}} w_q
          \ \le\ Y(Y+1)\sum_{z\in\mathcal Z}(b+h(z)).}              \tag{1}
$$

Indeed equality of squares means $a(z)=\pm(a(u)-a(v))$. For each fixed $z=A/B$ and $r=r_q$ the prime $q$ must divide
$$
                  ((Av)^r-(Bu)^r)((Au)^r-(Bv)^r).
$$
Neither integer factor is zero. Each has absolute value below $2^{r(h(z)+b)}$, so the base-two logarithm of the product of all the matching primes at this $r$ is at most $2r(h(z)+b)$. Sum over $r=1,\ldots,Y$, then over the pool. Repeated counting only enlarges the bound.

**General bound.** Unless a candidate is a prime divisor or its reciprocal, the corresponding weight of matches with $a(p)^2$ for **any** prime $p\mid N$ is at most
$$
                    Y(Y+1)\sum_{z\in\mathcal Z}(b+w h(z)),        \tag{2}
$$
where $w$ is any upper bound on the number of distinct prime factors. For fixed $r,z$ use the nonzero product over distinct primes of
$$
                    (A^r-(Bp)^r)((Ap)^r-B^r).
$$
Its logarithmic absolute size is bounded by $2r(w h(z)+\sum_{p\mid N}\log_2 p)$. The rest of the proof is unchanged. The exceptions expose a proper divisor directly when $N$ is composite.

## 2. Implication for a one-bit predictor

For a single candidate $z$ the predictor that returns the inner product of the mask with the binary word for $a(z)^2$ has correlation exactly 1 at that word and zero at every other word, by binary character orthogonality. More broadly, suppose the large absolute transform coefficients of a predictor, those above some threshold $\epsilon\ge0$, all lie among its pool labels. Then in the semiprime case
$$
          \frac{1}{W}\sum_q w_q |c_q(D_q(N))|
              \ \le\ \epsilon+\frac{Y(Y+1)}{W}
                                  \sum_{z\in\mathcal Z}(b+h(z)).
$$
Outside the hit set each correlation is at most $\epsilon$. On it use the bound 1. The version for the maximum correlation over primes follows from (2).

For the batches with $W\gg X$ and $Y=\lfloor X^{1/3}\rfloor$ of notes 27 and 28 the fraction on the right is $O(X^{-1/3}\sum_z(b+h(z)))$. If a fixed pool has total charged height polynomial in $b$, a polynomially larger $X$ can force this bound below any prescribed inverse polynomial. The batch size relative to the pool matters. This does not exclude a predictor whose pool grows with $X$ sufficiently quickly, one that computes many unrelated labels locally in each field, or a method that exploits an entirely different observable. Even a polynomial-size pool may exceed the bound useful for a particular fixed batch. The theorem gives a test, not a general complexity lower bound.

The following elementary distinction matters for future work. For logarithmic labels, multiplication and division of public rational numbers just add and subtract their labels. Thus even small linear combinations with integer coefficients correspond to a rational candidate, charged at its actual height. A bitwise XOR of two **binary representations** of labels need not have any such low-height description. The preceding argument cannot silently count those operations as multiplication.

## 3. Controlled measurement

Take the 18,181 distinct odd semiprimes through 100,000 from [the original census](semiprime-census.csv.gz). Use the 24 primes $q=2\ell+1$ with $5\le\ell<520$ prime, skipping $q\mid N$. These are test parameters, without an asymptotic assumption about the supply of such pairs. Compute variance by independent divisor labels and compare (1) of note 28 to the hidden squared difference. Use that formula to reconstruct $u^2+v^2$ by Chinese remaindering, extract the factors and verify them.

All 432,784 field comparisons and 18,181 recoveries matched. The total modulus weight was 3,218,210. The public pool gave these results, with undefined guesses counted as no hit.

| Candidate $z$ | Field hits | Weight of matches |
|---|---:|---:|
| $1$ | 8,267 | 37,226 |
| $2$ | 17,569 | 81,494 |
| $N$ | 10,244 | 43,766 |
| $N+1$ | 17,036 | 80,271 |

For every input and candidate the product of all matching primes divided the displayed integer in section 1 with $r=2$. All four fixed candidates are coprime to both primes or are $N$ itself, so none is a ratio of the primes. The small sample frequencies are not asymptotic estimates. [The table](variance-checks.csv) and [replay instructions](REPLAY.md) specify which tests used known factors and which enumerated divisors.

## 4. A consequence for the next experiment

Testing a proposed bias on a single small field can give a misleading success. Even guessing zero registers exactly when $q\mid u^r-v^r$. One should vary the field size while measuring the total weight and record whether the most useful transform coefficients continue to come from a short list of small rational labels. The bound shows why that diagnostic directly affects the recovery guarantee in note 28.
