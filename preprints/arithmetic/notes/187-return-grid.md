# Most entries in one public list have every prescribed local period

Research derivation • 14 December 2026

There is a distinction between constructing a residue that carries the right arithmetic information and reading that information. Here the construction costs polynomial time. The missing readout may give any positive multiple of any one local period, change which prime it serves on each call and be wrong on most calls. The reduction below specifies the required success rate. It makes no claim of a new efficient algorithm for the readout.

## 1. A list for all prime factors at once

Start a fresh call on an odd composite $N$ of bit length $b$. First handle perfect powers, bounded inputs and trial factors through $b^2$. Every remaining prime exceeds that cutoff. Take $a_0,\ldots,a_{m-1}$ to be the primes through $b^2$. We assume [G of note 186](186-local-support.md) for this residual input. In fact local generation at each prime suffices for the list construction.

Choose a positive inverse polynomial error tolerance $\epsilon<1$. Take any polynomially bounded $L\ge2$ such that
$$
 J=\max\{j\ge0:(L+1)^j<2^b\},\qquad (m-1)J\le\epsilon L.
$$
One can simply take $L\ge (m-1)b/\epsilon$. Put
$$
 W=\operatorname{lcm}(1,\ldots,L)^b,\quad F=N-1,\quad U=F W,\qquad
 t_p=\frac{p-1}{\gcd(p-1,U)}\quad(p\mid N,\ p\ \text{prime}).
$$
First run [the support reader](186-local-support.md) at $U$. Any $t_p=1$ makes it succeed. On the remaining branch all $t_p>1$. All their prime divisors exceed $L$.

Compute the following list without knowing any $p$,
$$
 z_x=\prod_{i=0}^{m-1}(a_i^U)^{x^i}\bmod N,\quad 0\le x<L.
$$
Use $x^0=1$ including at zero. Modular Horner evaluation starts at 1 and processes the bases in reverse, raising the accumulator to $x$ and multiplying by the next powered base.

**Simultaneous period theorem.** At most $(m-1)J$ positions fail the following equality at even one prime.
$$
                \operatorname{ord}_p(z_x)=t_p\qquad\text{for all }p\mid N.
$$
At every position the order at $p$ divides $t_p$.

**Proof.** The powered generators at $p$ generate a cyclic group of order $t_p$. For the proof alone write their logarithms in this group as $c_{p,i}$ relative to a generator. For each prime $r\mid t_p$, at least one $c_{p,i}$ is nonzero modulo $r$. The sampled element loses part of the $r$-power in the order exactly when
$$
                 \sum_i c_{p,i}x^i=0\bmod r .
$$
There are at most $m-1$ roots among our positions because $r>L$. This detects the loss of even one power when $r^k\mid t_p$. Count the pairs $(p,r)$ with repetitions of the same $r$ across different $p$. Their product of $r$ values is at most $\prod_{p\mid N}t_p\le\prod_{p\mid N}(p-1)<2^b$. Thus there are at most $J$ pairs. A union bound proves the claim without access to logarithms, orders or factors. The bit length of $W$ is $O(b L\log L)$, and every list operation has polynomial cost.

## 2. An adversarially weak output suffices

Suppose a deterministic polynomial-time procedure, given this public list or queried on its entries, supplies positive integers $M_x$ of polynomial bit length. It can abstain or give spurious positive answers. Suppose that at **more than $(m-1)J$ positions** at least one prime $p$ satisfies
$$
                       z_x^{M_x}=1\bmod p.
$$
The prime may change, and valid answers may return to one at every prime. Success is counted by distinct positions, so a polynomial list of candidates per position is allowed. No independence is required.

At least one hit has $t_p\mid M_x$. Thus $p-1\mid U M_x$. Run the reader at these exponents or just once at $U$ times the product of all the positive answers. A multiple preserves coverage, and even a full answer can be decoded. Spurious values therefore cannot erase a good answer. If the claimed procedure works on the remaining branch of every input, recursively splitting gives complete deterministic polynomial-time factorization under G. There are at most $b$ leaves. Conversely factoring trivially suffices, by outputting $p-1$ for one factor. This equivalence holds for the promised list problem. A success rate on a different distribution would require a separate reduction.

There is a useful test even for an isolated answer. A proper $\gcd(N,z_x^{M_x}-1)$ splits immediately. On a good position any nonunit gcd forces success of the support reader, including a gcd of $N$. On a bad position the direct gcd can still succeed.

## 3. A first-return decision

For a fixed public residue $z$ define the monotone bit
$$
 Q(N,z,T)=\left[\exists\,1\le j\le T:\ \gcd(N,z^j-1)>1\right].
$$
Its transition is exactly the least of the local orders. On every good position it is the same number $\min_{p\mid N}t_p$. Thus even the majority of the bits for a threshold, with $\epsilon<1/2$, suffices for binary search on $1,\ldots,N$. This yields a positive multiple for the reader. This observation says nothing about the cost of computing that majority.

There is also a direct split. By [the cancellation identity](174-one-sided.md), the gcd of all $t_p$ is 1 because each divides $(p-1)/\gcd(p-1,N-1)$. All are greater than one on the remaining branch. They cannot all equal the minimum. At a good position the gcd at the first return contains precisely the primes attaining this minimum, possibly with partial multiplicities, hence is proper. More generally **at any position** where $\gcd(N,z_x-1)=1$, the same proof works with the actual local orders since these divide the $t_p$. Checking the initial gcd needs no oracle or G. For two distinct primes with coprime periods, equality between returns at the two primes occurs only at multiples of their product.

## 4. Finite tests and an exception

[The 15 cases](return-grid.csv) test safe primes, a repeated factor, equal periods at two of three primes, a period with two large prime factors, and a squared large prime period. At $\epsilon=1/4$ there were **28 exceptional positions out of 24,688**. The exact first return split all 24,688. Of 55,904 supplied local multiples, 26 failed divisibility by the full target period for the selected prime. All 26 came from exceptional positions. The witnesses in these checks were computed using the known factors. This verifies the reduction and does not implement the missing supplier.

For $2063\cdot2099$, at $x=774$ one period is lost. This demonstrates why a single answer concentrated at an arbitrary position cannot simply be called a multiple of the full target. The first-return gcd still splits in this example. For $16487\cdot49459\cdot16547$ the target periods are $8243,8243,8273$. On good entries a first return can identify a composite block. The support reader or recursion deals with the block.

[Note 188](188-polynomial-periods.md) rules out a large class of candidate suppliers on almost all balanced prime pairs. The theorem here leaves unrestricted arithmetic programs open.
