# Reading all primary factors one low binary digit at a time

Research derivation • 14 December 2026

The aim is to decide $N\mid C_i C_j$ with the original dyadic coefficients of [note 01](01-signatures.md). This note gives an intermediate decision problem with few questions, a short description, and a completely specified generator of its bits by exhaustive computation. Its polynomial-time evaluation is open here. The distinction matters because supplying those bits solves **full factorization**, including repeated primes.

Strip powers of two and use $N>1$ for the odd part, $b$ for its bit length and $W$ for the largest integer with $(W+1)!\le N$. A primary factor or block is $P=p^e$ for $p^e\parallel N$. There are $w\le W$ blocks, since the $i$th smallest is at least $i+1$.

## 1. A count over the original residue ring

Here are two integers defined by short systems of equations over $R=\mathbb Z/N\mathbb Z$. The formulas on the right will be proved from the systems.

$$
 L_N(c)=\prod_P(P+c),\qquad
 Q_N(t,c)=\prod_P\big((P+c)^2+2^{2t-1}\big),\qquad 0<c<2^t .
$$

**Theorem.** All blocks can be recovered deterministically in polynomial time with at most
$$
           b-1+\lceil\log_2 W\rceil
$$
adaptive questions of the form $[2^s\mid Q_N(t,c)]$. One can always use $1\le s\le4b$, $1\le t\le b$ and odd $c$. All questions use the same $N$. Conversely, knowing the factors suffices to generate any of these bits in polynomial time. [Note 92](92-linear-counts.md) removes the quadratic expression at the expense of more questions. [Note 93](93-binomial-lifts.md) needs only a single sequence of binomial counts on distinct odd semiprimes.

**Construction of the equations.** Write the $t$ digits of $c$ from high to low, allowing leading zeros. Call a variable Boolean when constrained by $u^2=u$ in $R$. Each such variable has independent ordinary bit choices in the local rings $\mathbb Z/P\mathbb Z$, since $P\mid u(u-1)$ implies $P\mid u$ or $P\mid u-1$. This statement does not assert that there are only two idempotents modulo $N$.

For $L$, start a state $q=1$. For each successive digit $d$ introduce a fresh Boolean $u$ and the next state $q'$.

* For $d=0$ impose $qu=0$ and $q'=q$.
* For $d=1$ impose $q'=qu$.

At the end impose $(1-q)x=0$ on one unrestricted variable $x$. All states are determined uniquely by the input bits. Locally the selected word must be at most $c$. The state remains one precisely for an equal prefix. Each of $c$ strictly smaller words permits just $x=0$, and the equal word permits all $P$ choices. This gives $P+c$ solutions.

For $Q$, introduce one Boolean $z$, use two copies of the chain, and initialize each to $1-z$. Impose also $z u=0$ for the **first bit of the first copy only**. At $z=0$ the two ordinary chains are independent. At $z=1$ both states stay zero, both final variables vanish, and exactly $2t-1$ bits are free. The choices of branch can differ at each prime. The Chinese remainder theorem gives exactly the two products above. There are $O(t)$ variables and equations of degree at most two, with small coefficients. For a direct computation the chains need only a bounded number of live ring elements at once.

A related single integer illustrates the encoding. Take $c=2^b-1$ and use $L$. Then $L_N(c)=\prod_P(2^b+(P-1))$. The sum of the nonnegative coefficients of $\prod_P(X+(P-1))$ is $N<2^b$. Its base-$2^b$ digits are therefore exactly those coefficients. The roots give all the blocks. The next sections use only divisibility tests and avoid storing that whole integer.

## 2. An exact cutoff with no cancellation

Write $m_j(r)$ for the number of blocks congruent to $r$ modulo $2^j$. Choose an odd residue $0<r<2^t$, take $c=2^t-r$ and set $B=\sum_{j=1}^{t-1}m_j(r)$. Then
$$
             \boxed{\nu_2 Q_N(t,c)=2B+m_t(r).}                 \tag{1}
$$

Indeed the exponents of two of the two summands in a local factor are respectively even and odd. They differ, so the exponent of their sum is the smaller. If $v=\nu_2(P+c)$, this minimum is $2\min(v,t-1)+[v\ge t]$. The event $v\ge j$ for $j\le t$ is precisely $P\equiv r\bmod 2^j$. Sum over the blocks. In particular a block with an arbitrarily long matching suffix cannot imitate several blocks at the cutoff. This is why the exponent $2t-1$ is used.

For example, $N=3\cdot11\cdot19=627$. All three blocks are $3\bmod4$. At depth three take $r=3,c=5$. The ordinary valuations of $P+c$ are $3,4,3$. The cut expression contributes $5+5+5=15=2(3+3)+3$. At depth four take $r=11,c=5$. The very same three valuations now give $6+7+6=19=2(3+3+3)+1$. Only 11 remains in the selected class.

## 3. Search and complexity

Start at $(t,r)=(1,1)$. Equation (1) gives $w$ by binary search in $[1,W]$. Maintain the true multiplicity of each visited class and the sum of its strict ancestors' multiplicities. A block already identified as an integer stays in the background sums.

At a node of depth $t$, the representative $r$ itself is a block exactly if $r>1$, $r\mid N$, $\gcd(r,N/r)=1$, and $r$ is a prime power. This is testable with integer roots and [deterministic primality testing](https://www.cse.iitk.ac.in/users/manindra/algebra/primality_v6.pdf). Record it once. All other blocks at this node are greater than $2^t$. Let $k$ be their count, obtained by subtracting the possible representative from the node's full count. Stop this branch when $k=0$.

For $k>0$ request the count of the child $r+2^t\bmod 2^{t+1}$ by binary search in $[0,k]$. Use (1) with the known background including the parent. The representative, if present, belongs to the other child. Subtract the answer from the parent count to get the other child's **full** multiplicity. Visit just the children with unresolved blocks. This proves by induction that all backgrounds are known exactly. A block $P$ is found at depth $d(P)=\operatorname{bitlength}(P)$.

Each node costs at most $\lceil\log_2(k+1)\rceil\le k$ comparisons. Charging one to each unresolved block gives
$$
              \sum_P(d(P)-1)\le\lfloor\log_2 N\rfloor=b-1 .
$$
This also bounds the number of internal nodes. The initial search for $w$ is extra.

For a query at depth $t$ split the terms in $B$ according to whether the depth $j$ is below $d(P)$. The former have total at most $b-1$. At each other depth at most one such block can contribute, since a block below $2^j$ matching $r$ equals the least residue of $r$. This contributes at most $t-1$ more.

For each unresolved block $P$ of the parent, $P\ge 2^{t-1}$, so for $t\ge2$ the first part of $B$ includes $(t-1)k$. Thus $k\le(b-1)/(t-1)\le b-t+1$, where the second inequality follows from $(t-2)(b-t)\ge0$. A trial count $a\le k$ needs $s=2B+a\le4b$. The initial search has $s\le W$. This proves the claimed precision.

## 4. Tests and unresolved evaluation

The [factor-supplied simulation](binary-counts.csv) for mode Q used 237,509 questions on all 16,383 odd inputs from 3 through 32,767. Every recovered list agreed with the full primary decomposition. Of those inputs, 3,105 have a repeated prime. The 30,273 extra unresolved block visits beyond one per internal node measure shared paths.

The [direct computation](binary-direct.csv) enumerated idempotents by a scan of $R$ for the 511 odd inputs through 1,023. Within each chain it propagated integer state counts, weighting a terminal state by $\gcd(N,1-q)$. The two copies were combined separately for every $z$. This tested 3,891 distinct Q counts used in the searches, with caching within each input. Additional fixed-width checks covered both modes. A [separate run](binary-gcds.csv) supplied the decoder with ring counts only and compared all 42,494 ordered original gcds against explicit binomial arithmetic, including 13,188 positive decisions. Trial division was used to recognize candidate prime powers at these small sizes.

The scan for idempotents uses $N$ iterations. A nontrivial idempotent already gives a proper factor by a gcd. A bounded number of live variables and the short systems do not imply polynomial cost in $b$ for this scan. The resulting bits are sufficient and the tests check the construction, with no efficient general generator established.
