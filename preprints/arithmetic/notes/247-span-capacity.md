# Exactly how many integers can close a square relation?

Research derivation • 15 December 2026

Suppose earlier positive integers generate a space of rational square classes of dimension $r$ over $\mathbb F_2$. A new integer closes a binary dependency when its square class belongs to this space. **For every cutoff $Y$, the largest possible number of closing integers is attained by the span of the first $r$ primes.** The precise statement includes arbitrary square factors. The formula is extremal even if the earlier entries were chosen adversarially.

## Exact bound

Let $p_j$ denote the $j$th prime. The maximum over all spaces of dimension $r$ is
$$
   B_r(Y)=\sum_{S\subseteq\{1,\ldots,r\}}
        \left\lfloor\sqrt{\frac{Y}{\prod_{i\in S}p_i}}\right\rfloor .
$$
There is no assertion that the displayed sum should be evaluated by listing all subsets.

Write each positive integer uniquely as $t^2d$ with $d$ squarefree. Identify $d$ with its prime parity vector. For any given $r$-dimensional space choose $r$ prime coordinates on which projection is injective, possible by rank. Sort these primes as $q_1<\cdots<q_r$. Drop all other coordinates. Then replace $q_j$ by $p_j$, keeping $t$ unchanged. The resulting integer is no larger, since $p_j\le q_j$. It is still distinguishable from all the others because the projected vectors determine their originals and the square multiplier is recoverable by unique factorization. This gives an injection into the integers counted by $B_r(Y)$. The prime span itself attains equality. The same injection gives simultaneous domination at every cutoff.

[The finite check](square-span-capacity.csv) enumerated all 29,212 subspaces of the binary space on the first seven primes, including the zero space. For each it verified the coordinatewise injection and the counts at four cutoffs, 116,848 comparisons. The extremal formula held for every rank. This is a check of small examples in addition to the proof.

## Sharp exponent at polynomial rank

Let $C>0$ be fixed, $r=\lfloor(\log Y)^C\rfloor$ and use natural logs. Then
$$
       B_r(Y)=Y^{\alpha+o(1)},\qquad
       \alpha=\max(1/2,1-1/C).
$$
For any fixed $\alpha<\sigma<1$, summing the reciprocal $\sigma$-powers over squares and prime subsets gives
$$
 B_r(Y)\le Y^\sigma \zeta(2\sigma)
                \prod_{i\le r}(1+p_i^{-\sigma}).
$$
The log of the product is at most $\sum_{i\le r}(i+1)^{-\sigma}=O_\sigma(r^{1-\sigma})=o(\log Y)$. Let $\sigma$ approach $\alpha$ after taking the upper limit. The squares supply the exponent $1/2$. For $C>2$, take $j=\lfloor\log Y/\log p_r\rfloor$ and use all products of $j$ distinct primes from the first $r$. They are at most $Y$. By the [prime number theorem](https://dlmf.nist.gov/27.12), $\log p_r\sim C\log\log Y$. Thus $\log\binom rj\ge j\log(r/j)=(1-1/C+o(1))\log Y$, giving the remaining lower bound.

## Consequence for adaptive sources

Consider at most $(\log Y)^C$ positive integer outputs bounded by $Y$. Suppose that conditional on every prior history, each possible next integer has probability at most $Y^{-1+\eta+o(1)}$, uniformly. With $\delta=\min(1/2,1/C)$,
$$
       \Pr(\text{any nonempty square product})
          \le Y^{-\delta+\eta+o(1)} .
$$
At each step condition on the earlier outputs. The rank is bounded by the number of outputs so far and the conditional probability of a dependency involving the new column is at most $B_r(Y)$ times the largest point probability. The union bound absorbs the polynomial number of positions. No independence assumption is needed. For $\eta<\delta$ a square product is highly unlikely even before asking whether it splits the input.

This result precisely bounds the number of available values. It provides no bound on the time to search that set. A deterministic sequence of powers given its seed can be entirely predictable and need not meet the probability hypothesis. If a step yields several values of the same form, conditioning on the first can concentrate the others. [Note 248](248-random-forms.md) handles that dependence within each form directly.
