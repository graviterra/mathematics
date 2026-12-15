# Every odd binary section of the consecutive-sum parity is independent

Research derivation with Astra Ultra • 14 December 2026

[Note 120](120-consecutive-parity.md) reduces factorization to a parity $E(n)$ on odd inputs. Binary coefficient extraction often becomes fast when taking every other coefficient repeatedly leads to a fixed supply of auxiliary sequences. Here that route cannot work with a fixed finite state space.

## Theorem

For every $k\ge1$ and every odd integer $r$, consider the sequence
$$
                         E(2^k m+r)
$$
for sufficiently large positive $m$. All these sequences together are linearly independent over $\mathbb F_2$, even after ignoring arbitrary finite initial segments. In particular the $2^{k-1}$ odd residue classes at depth $k$ have full rank.

Recall that $E(n)$ counts divisors below $\sqrt{n/2}$, modulo two. For odd $n$ the number of divisors in the middle interval $(\sqrt{n/2},\sqrt{2n})$ is therefore congruent to $\tau(n)-2E(n)$ modulo four. If $4\mid\tau(n)$ and $E(n)=1$, there is a middle divisor. For every odd prime $p$, $E(p)=1$.

### Isolating one entry of any proposed relation

Choose a term of maximal $k$ in a nonempty finite relation with distinct pairs $(k,r)$. Restrict $m$ so that $p=2^k m+r$ is prime. For another pair $(k',r')$, put $t=k-k'\ge0$ and
$$
           s=2^t r'-r,\qquad 2^{k'}m+r'=(p+s)/2^t.
$$
Each $s$ is nonzero by oddness when $t>0$, and by distinctness when $t=0$.

For each different shift $s$ choose two fresh odd primes $\ell$ not dividing $s$. Impose $p\equiv-s+\ell\bmod\ell^2$ for both. These congruences and $p\equiv r\bmod2^k$ give one reduced class for a fixed modulus. Each other argument then has two primes of exact exponent one, so its divisor count is a multiple of four. The [prime number theorem for arithmetic progressions](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_pset9.pdf#page=7) gives order $X/\log X$ choices of $p\le X$.

If the other entry is one then $(p+s)/2^t=ab$ with both $a,b$ of size at most $\sqrt{2(p+s)/2^t}$. Thus $p+s=(2^t a)b$ is an entry of the multiplication table of side $\lceil C\sqrt X\rceil$ for some fixed $C$. For each fixed nonzero shift this happens for only $o(X/\log X)$ primes. Indeed [Koukoulopoulos, Corollary 1.1 and the multiplication-table estimate preceding it](https://dms.umontreal.ca/~koukoulo/documents/publications/hxyzps.pdf#page=6) bound the number of distinct shifted primes in a table of side $V$ by $O_s(A(V)/\log V)$ with $A(V)=o(V^2)$. Counting all primes is an upper bound on those in the chosen progression.

There are finitely many shifts. Deleting the exceptions leaves infinitely many arguments where the chosen entry is one and all others are zero. This contradicts the relation.

### Consequence and limitation

Extend the sequence by zero at even indices. Its binary kernel is infinite, hence it is not 2-automatic. By [Christol's theorem](https://arxiv.org/pdf/1604.08241#page=1), $\sum_{n\ {\rm odd}}E(n)z^n$ is transcendental over $\mathbb F_2(z)$. The linear independence supplies more than infinitude. It also excludes any fixed finite-dimensional linear representation of all these sections. The proof does not give a small common range of $m$ witnessing the rank as $k$ grows. It does not preclude efficient algorithms with input-dependent arithmetic or a growing state space. It is a restriction on one proposed evaluator for an auxiliary predicate.
