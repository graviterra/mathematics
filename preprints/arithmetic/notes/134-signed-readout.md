# A choice of decoding gates tests whether one prime matches a pattern

Research derivation • 14 December 2026

Can we use only one bit? Yes, for a richer choice of measurements on the state in [note 129](129-loss-and-deficit.md). Fix both losses once and for all. On each surviving left flag there are three possible decoding operations. The binary question is whether the terminal coherence vanishes. A logarithmic number of nondefault flag choices per query suffices to factor any integer by a deterministic polynomial-time reduction. The change in allowed decoding gates matters. Efficiently answering this new binary question by classical arithmetic is itself equivalent to deterministic polynomial-time factorization.

## 1. Reading a required one as well as a required zero

Remove powers of two by division, and suppose $N>1$ odd. Write $w=\omega(N)$ for its number of **distinct** prime factors and $u_p(i)=[p\mid C_i]$. The normalized state of note 129 has $Q=2^{b+\lceil\log_2 b\rceil}$ labels $(x,h)$. For a terminal bit $z$, an active flag is $|z\rangle$ and an inactive flag is $|+\rangle$. The branch definition, including all invalid labels, is unchanged.

* Lose $L_1,R_1$. Both are inactive for every valid label because $C_1=2$. Every invalid label loses an active left flag. It therefore contributes zero coherence.
* Retain the $h$ register until after one additional operation. Copy the terminal bit to a clean environment qubit only when $h\ne0$, then trace that qubit out. This dephases exactly those branches. Equivalently, two orthogonal environment states have replaced their off-diagonal factor by zero. No inspection of the candidate prime label $x$ is required.
* Decode every remaining right flag in the ordinary way with $X$ controlled by the second terminal. For a left flag, let the branch with terminal zero undergo the identity and choose the following operation on the branch with terminal one. Here $X$ interchanges the basis states and $Z$ changes the sign of $|1\rangle$.

| Desired condition | Operator on branch one | Active overlap | Inactive overlap |
|---|---|---:|---:|
| Ignore the position | $X$ | 1 | 1 |
| Require bit zero | $I$ | 0 | 1 |
| Require bit one | $ZX$ | 1 | 0 |

The last line uses $ZX|1\rangle=|0\rangle$ and $ZX|+\rangle=|-\rangle$. The two signs of the condition arise from the same local flag. There is no postselection or subtraction of measured intensities. Tracing out all flags and labels multiplies the overlaps within a branch and then adds the contributions of distinct labels. On $h=0$, left activity is exactly $u_p(i)$.

Consequently, for disjoint sets $Z_0,O_1$ of positions in $2,\dots,b$, the terminal $X\otimes X$ expectation is
$$
 \frac{1}{Q}\#\{p\mid N:\ u_p(i)=0\ (i\in Z_0),\
                                      u_p(i)=1\ (i\in O_1)\}.      \tag{1}
$$
The count ranges over distinct primes. The split between zero and positive can also be phrased as separability versus entanglement of the decoded pair by the partial transpose calculation of note 129. This is a theoretical readout. Distinguishing zero from $1/Q$ on copies of the output remains expensive.

## 2. Why a short pattern always isolates some prime

Use only the bit telling whether (1) is positive. Each consistent partial pattern represents a nonempty set of prime words. Starting at the empty pattern, inspect unspecified positions in increasing order, testing both extensions of the current pattern by one bit. If both are possible, split the node into those children at the first such position. If just one is possible, record the forced bit locally and keep scanning. Forced bits need never be included in subsequent tests on that node.

Process the nodes breadth first. Stop at the first node with no split. Every position there is known, including the fixed zero at position one. By the [decoder of note 01](01-signatures.md) distinct primes dividing $N$ have distinct words. This leaf therefore gives one prime exactly.

A full binary tree with $w$ leaves has a leaf at depth at most $\lfloor\log_2 w\rfloor$, since having no leaf through that depth would require at least $2^{1+\lfloor\log_2 w\rfloor}$ leaves. Breadth-first processing visits no deeper node before that leaf. Each trial uses at most **one more literal** than the depth of its node, so each query specifies at most $1+\lfloor\log_2 w\rfloor$ positions. The algorithm never needs to know $w$. At most $2b(2w-1)$ tests suffice for a prime. Verify by division, remove every copy, and restart on the new odd residual. This yields $O(bw^2)$ tests overall. Factoring also suffices to answer the tests by the digit identity, giving the reverse reduction.

For arbitrary sets of binary words the logarithm cannot be removed by a cleverer search. The two disjoint parity classes of $r$ bits have identical answers for every pattern fixing fewer than $r$ bits. Each class has $2^{r-1}$ words. Even returning a single valid word requires distinguishing these two classes. This lower bound concerns the abstract pattern oracle, with no arithmetic side information.

## 3. Exactly what has changed

For a squarefree modulus a test with only two required zeros asks the complement of the original divisibility question. For general $N$ it asks the corresponding question for the distinct prime factors, because of the $h=0$ operation. The new ability to require a one means asking whether **the same prime** is present at some chosen positions and absent at others. Knowing separately that a prime avoids the zero set and that a prime meets the one set is insufficient.

For example, the three prime signatures at $N=315$ are $010111110$, $001110110$ and $001001011$. Requiring position two to be one selects 3. Requiring position two to be zero and position four to be one selects 5. Requiring both to be zero selects 7. Without the $h=0$ operation the second label of 3 has another threshold word and may change the answers.

Consider also the first nonisolating triple in the [earlier census](triple-failures.csv), $N=5{,}605{,}027$.

| Prime | Word, starting at position one |
|---:|---|
| 173 | 00000001011110101111001 |
| 179 | 00000001011011100001111 |
| 181 | 00000001011010100001001 |

No single column contains exactly one zero. Thus every nonempty set of candidates from a single zero constraint contains at least two of the three primes. Any two such sets intersect. The ordinary pair's existence bit can therefore be predicted from the individual zero tests alone. Requiring a one at position 12 selects 173. Fixing this one and varying one more position reads out that prime's entire word. Discovery of the position can use the breadth-first procedure above. This example concerns the original modulus and positions. It says nothing about other moduli such as powers of $N$.

Algebraically set $G=\gcd(N,\gcd_{i\in O_1}C_i^b)$ with $G=N$ for an empty one set. Then (1) is positive precisely when
$$
                      G\nmid \prod_{i\in Z_0} C_i^b.
$$
This expresses the required information but does not compute $G$ cheaply. The signed test differs from the unrestricted ordinary zero constraints in [note 01](01-signatures.md) in both its arity bound and its use of positive conditions. No reduction of (1) to the original two positions is established here.

## 4. Controls

[Direct local overlaps](loss-controls.csv) on all 63 odd inputs from 3 through 127 matched the arithmetic test on all 27,993 partial patterns. There were 3,912 positive patterns. These are exact local inner products, with all invalid labels represented by their common zero contribution.

[The search experiment](signed-readout.csv) used a simulated existence bit on every odd composite below 65,536, all 907 earlier nonisolating triples, and six products of successive odd primes. All 27,139 runs returned complete verified factorizations over 68,281 stages and 1,854,022 bit requests. On the 999-bit product of the first 128 odd primes the maximum number of specified positions used in any one request was five. That simulation used known labels only inside the oracle and for independent checks. Its timing is no evidence for a fast classical generator of those answers.
