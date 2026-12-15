# A universal random family of external characters for odd squarefree inputs

Research derivation and finite audit • 15 December 2026

One part of the separation problem has a polynomial-time randomized solution. **A single list of reference integers sampled from $N$ can distinguish every possible whole-factor split of an odd squarefree $N$ simultaneously, up to complement.** This applies even to a split chosen after seeing the list. No prime search or reference factorization is needed. Producing a useful split to observe remains a separate problem.

The list can be incorporated into one discriminant even when references overlap. [Note 222](222-detached-references.md) instead attaches the observations to a relation obtained independently. We use the Jacobi symbol $J(a,b)$ with $J(a,1)=1$ and the [quadratic reciprocity law](https://crypto.stanford.edu/pbc/notes/numbertheory/quadrecip.html). A negative Jacobi symbol is informative even for a composite denominator. We do not use a positive Jacobi symbol to infer the existence of a square root.

## 1. Sampling and the simultaneous guarantee

For an odd integer $N>1$, draw $t$ uniformly from $0,\ldots,N-1$, set $r=1+8t$ and accept exactly when $J(N,r)=1$. Repeat independently. A nonunit draw can simply be rejected. No knowledge of the prime factors is used. For each whole factor $G$ let the observation at $r$ be $J(G,r)$.

For the proof only, write $N=\prod_{j=1}^k p_j^{e_j}$ and let $s$ count the odd exponents. Before the Jacobi test, the residue $r\bmod N$ is uniform because 8 is a unit. Condition on being a unit. By CRT the Legendre signs at the distinct primes are independent fair signs. Since $r\equiv1\bmod4$, reciprocity gives
$$
      J(p_j^{e_j},r)=J(r,p_j)^{e_j}.
$$
Even exponents therefore give constant positive signs. On the $s$ odd positions, acceptance imposes just the condition that their product is one. The accepted bit vectors are uniform on the even-parity space of dimension $d=\max(0,s-1)$. The chance of acceptance is at least $\varphi(N)/(2N)$. Ordering the primes increasingly gives $p_j\ge j+1$ and hence $N/\varphi(N)\le\prod_{j=1}^k (j+1)/j=k+1$. This bounds the expected work in the input length, including rejection.

With $m$ independent accepted references the probability that they fail to span that entire space is at most
$$
                        (2^d-1)2^{-m}.
$$
Each nonzero linear functional on that space vanishes on all observations with probability $2^{-m}$. Take the union over the $2^d-1$ choices. For $b$ the bit length, $m=b+\lambda$ suffices for failure probability at most $2^{-\lambda}$ without knowing $s$. This is expected polynomial time in $b$ and $\lambda$. One can also cap the rejection loops. With at most $\lceil 2(b+1)(\lambda\log2+\log m)\rceil$ independent proposals per accepted value, the probability of any timeout is at most another $2^{-\lambda}$. The time bound here counts uniform draws from a finite interval, implementable by ordinary bit rejection with constant expected trials.

For squarefree $N$ the kernel of this full observation on block selections consists precisely of the empty selection and the full selection. Indeed the orthogonal complement of the even-parity space is the span of the all-ones vector. Thus distinct selections have the same signature exactly when complementary or equal. For repeated powers the kernel also allows arbitrary choices of the even-exponent blocks. The guarantee is about observing a selection. It does not enumerate the blocks or provide the value of a prescribed hidden factor from its signature.

## 2. A common discriminant with no factoring of the references

Take $M=\operatorname{lcm}(r_1,\ldots,r_m)$, $D=NM$. This has $O(mb)$ bits. Include repetitions, squares and the reference one without special treatment. Use the primitive norm rows of [note 218](218-external-character.md), now coprime to $D$. For a positive square product $T^2$ form
$$
  A+B\sqrt D=\prod_{i\in J}(x_i+y_i\sqrt D),\quad
  G=\gcd(A-T,N),\quad a=\gcd(A-T,M),\quad b'=M/a .
$$
The residues $x_i\bmod M$ suffice for $A\bmod M$ since $M\mid D$. The two factors $a,b'$ are coprime because $T$ is a unit and $M$ is odd. At each reference $r\mid M$ put $a_r=\gcd(a,r)$ and $b_r=r/a_r$.

Use a row sign
$$
 F_{ir}=J(x_i,r)\prod_{p\mid q_i,\ p\ {\rm odd}}J(p,r)^{b_{ip}v_p(|q_i|)}
$$
with the same root orientation convention as note 218. The gcd refinement there works unchanged using the Jacobi symbol of each opposite-root component. For every accepted reference,
$$
      \boxed{\ J(G,r)=\left(\prod_{i\in J}F_{ir}\right)
                  J(Nb',a_r)\,J(a,b_r)\ }.                         \tag{1}
$$
In fact the equality needs only $r\equiv1\bmod8$ and coprimality with $N$. Acceptance is used to identify complements.

To prove (1), divide $A,B,T$ by their content $c=\gcd(A,B)$ as in note 218, obtaining $U,V,w$. That proof gives $\prod F_{ir}=J(U,r)$ since $J(2,r)=1$. When $V\ne0$, the prime powers selected by $U-w$ are $aG$, and those selected by $U+w$ are $b'N/G$. Away from 2 each expression is its indicated block times a square up to sign. Their signs agree and their 2-adic valuations have equal parity because their product is $D V^2$ with $D$ odd. Evaluate $2U$ using $U+w$ at $a_r$ and $U-w$ at $b_r$. The sign and power of two cancel in the combined Jacobi symbol at $r$. This yields
$$
       J(U,r)=J(b'N/G,a_r)J(aG,b_r)
             =J(G,r)J(Nb',a_r)J(a,b_r).
$$
If $V=0$, then $U=\pm1$ and all signs agree. Substitution gives the same formula. No pairwise coprimality of the references is used.

Compute (1) on a kernel basis. It is linear as a bit-valued map on the kernel, since multiplying two square relations multiplies their local signs and all repeated rows cancel. Any uniform change of sign has trivial accepted character. Thus the rank guarantee of [note 219](219-reference-matrix.md) applies without the small-prime log tables. For a squarefree input and a spanning sample, **this observed rank equals the dimension of the actual sign image modulo global sign**, simultaneously for every possible row list with this $D$. In particular rank zero then certifies that no combination in the list splits. The probability concerns the sampling event, which is generally unknown to the search.

## 3. Exact enumeration and a failure with perfect visibility

[The distribution check](reference-uniformity.csv) enumerated all 31,301 proposals on 15 small inputs, accepting 6,874. At each input every permitted pattern occurred equally often. The deterministic five-reference samples attained full possible rank on 14 inputs. The samples of length $b+16$ attained it on all 15. The probability theorem uses independent uniform randomness. Deterministic replays illustrate its mechanism.

[The common-discriminant search](composite-references.csv) used the first five samples, a fixed 4,096 continued-fraction steps and the gcd calculation for the full square kernel. All 11,404 basis predictions agreed with direct labels. Omitting the last two symbols of (1) would have changed 6,026. There were 4,580 nonzero predictions and 4,721 proper gcds. Nine inputs yielded complete prime-power partitions by taking just a basis of the nonzero predictions.

The most informative failure is $N=23,205=3\cdot5\cdot7\cdot13\cdot17$. The five references gave the full four-dimensional observation space. The signed parity kernel on the tested rows was empty. At $N=15$ the references also had full capacity, and there were 1,704 basis relations, but every one gave a uniform sign. These are different failures. Neither can be repaired by choosing a different linear combination inside that same kernel.

The cost of including all references in $D$ can be substantial. The following note avoids changing the row source. Neither approach proves that any bounded row search produces a separating sign.
