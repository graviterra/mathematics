# A pair of erasures measures the exact prime deficit

Research derivation • 14 December 2026

The question was whether the paper [Gonçalo M. Quinta and Rui André, *Genuinely multipartite entangled qudits: one rule to link them all*](https://arxiv.org/abs/2610.33160) could help reveal a hidden pair. It suggests an exact construction for this problem. A single state specified by $N$ works for every choice of indices. Remove two of its qubits and apply a fixed decoding operation to the survivors. Two output qubits are entangled exactly when $N$ fails to divide $C_iC_j$. The amount of residual coherence also has an integer meaning.

This gives an encoding of the universal predicate, including repeated primes. Its preparation is efficient as a quantum circuit. Obtaining the exact coherence from its succinct description in classical polynomial time is still open. The distinction is material even for direct experimental readout.

## 1. What the paper supplies

In [sections III–V and Appendix A](https://arxiv.org/pdf/2610.33160#page=3) a link polynomial specifies a hypergraph. After vertices are removed, a hyperedge survives only if every one of its vertices remains. The authors use mutually orthogonal labels for different edges and a coherent two-branch state on each edge. Their first theorem relates bipartition entanglement to surviving crossing edges. Their second distinguishes a whole surviving hyperedge from connectivity assembled from smaller edges. The construction starts with the edge system. Recovering the edge system from an ordinary numerical product is a different problem.

Here only one designated output pair matters. We can share the two output labels across all edges, discard the edge register, and use one qubit per potential loss. The proof uses the same positive phase for every intact branch. It makes no claim to implement the full multipartite link classification on qubits.

## 2. The arithmetic hypergraph

Write $C_i=\binom{2^i}{2^{i-1}}$, $e_p=\nu_p(N)$ and $v_p(i)=\nu_p(C_i)$. Use the valuation formula of [note 01](01-signatures.md). Include two terminal vertices $A,B$ and two banks of vertices $L_1,\ldots,L_b$ and $R_1,\ldots,R_b$. For every $p\mid N$ and $0\le h<e_p$ take an edge containing the terminals and
$$
      \{L_i:v_p(i)>h\}\ \cup\
      \{R_j:v_p(j)\ge e_p-h\}.                                   \tag{1}
$$
Edges with coincident supports retain multiplicity. Remove $L_i$ and $R_j$, including two distinct physical positions when $i=j$. A label survives precisely for
$$
                       v_p(i)\le h<e_p-v_p(j).
$$
The number surviving is therefore
$$
  D_{ij}=\sum_{p\mid N}\max(0,e_p-v_p(i)-v_p(j))
        =\Omega\left(N/\gcd(N,C_i C_j)\right).                    \tag{2}
$$
Here $\Omega$ counts prime factors with multiplicity. A positive result must be witnessed by **one and the same prime** at the two positions. Taking projections of the two banks separately would lose this information. The two banks and the integer $h$ implement addition of valuations using ordinary set deletion.

## 3. Preparing it without receiving a factorization

Use $b=\operatorname{bitlength}(N)$, $a=\lceil\log_2 b\rceil$ and $Q=2^{b+a}$. Take a uniform superposition on labels $\lambda=(x,h)$ with $0\le x<2^b$, $0\le h<2^a$. On each branch check primality of $x$ and compute $e_x$ by repeated division for prime $x$. Reject $x<2$ before division. A valid branch has $h<e_x$. Compute its active set $F_\lambda$ from (1). On every invalid branch activate all left flags, so at least one deleted site is active in every query.

Every branch test is classical polynomial-time arithmetic including [deterministic primality testing](https://doi.org/10.4007/annals.2004.160.781). These functions have uniform polynomial-size reversible implementations by retaining and then uncomputing Boolean gate results. The controlled operations act on the superposed label. A classical loop over all those labels would take exponential time.

Prepare a Bell pair $(|00\rangle+|11\rangle)/\sqrt2$ on the terminals. For each flag use the terminal bit in the computational basis if the flag is active, and $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ otherwise. This uses controlled gates, with no measurement of the terminal bit. Return all workspace to zero. For a terminal bit $z$ write the product of these flag states as $|\phi_\lambda(z)\rangle$. The prepared state is
$$
  \frac1{\sqrt{2Q}}\sum_{\lambda}\sum_{z=0}^1
         |\lambda\rangle |zz\rangle |\phi_\lambda(z)\rangle ,
$$
where the sum runs over all $Q$ labels and both values of $z$. Only $b+a$ label qubits and $2b+2$ nonworkspace qubits are needed. Discard the label and the two selected flags. Apply a controlled bit flip from terminal $B$ to every remaining flag. Discard those flags.

The final operation maps each surviving active flag to zero on both branches and leaves every inactive flag in $|+\rangle$. A deleted active flag has already made the two branches orthogonal in the environment. Thus each label contributes an intact Bell pair or its completely dephased version. No postselection or knowledge of the label is used in decoding. In the order $00,01,10,11$, the output is
$$
     \rho_{ij}=\frac12
       \begin{pmatrix}
        1&0&0&D_{ij}/Q\\
        0&0&0&0\\
        0&0&0&0\\
        D_{ij}/Q&0&0&1
       \end{pmatrix}.                                             \tag{3}
$$
The partial transpose has eigenvalues $1/2,1/2,\pm D_{ij}/(2Q)$. For $D_{ij}=0$ the output is an explicit mixture of product states. For $D_{ij}>0$ a negative partial-transpose eigenvalue excludes separability, since every separable state's partial transpose is positive. This proves the equivalence. The decoding acts before testing entanglement of the pair. Simply discarding the surviving flags could erase the signal.

## 4. What can actually be read

The contrast $\operatorname{Tr}(\rho_{ij} X\otimes X)$ equals $D_{ij}/Q$, with $X$ the Pauli bit flip. For $N=45=3^2\cdot5$, $i=2$, $j=3$, the coefficients are 6 and 70. The product misses one power of 3. Thus $D_{23}=1$, $Q=64\cdot8=512$, and the negative eigenvalue is $-1/1024$.

The states in (3) commute in a common Bell basis. Distinguishing the two possible outputs with deficits zero and one using copies of the **decoded pair alone** takes order $Q^2$ copies at constant error. Indeed the corresponding distributions are unbiased signs and signs of mean $1/Q$. For $s$ copies the likelihood ratio under the unbiased law has second moment $(1+Q^{-2})^s$. Cauchy–Schwarz bounds total variation by $\frac12\sqrt{(1+Q^{-2})^s-1}$. For $s=o(Q^2)$ this tends to zero. A sample mean attains constant error with $O(Q^2)$ copies by the variance bound. Since the states are diagonal together, any joint measurement is classical postprocessing of the common-basis samples. This is a copy bound for that readout, with no restriction on algorithms inspecting the preparation circuit itself. It does not address the complexity of quantum factoring.

There is a concrete test for proposed amplification. If a classical polynomial-time sampler assigns inverse-polynomial probability to a surviving valid label on every negative input, sampling itself reveals a deficient prime with that probability. On odd composite $N$ at $i=j=1$, **every** prime divisor is deficient because $C_1^2=4$. The sampler would give a zero-error expected polynomial-time split by testing its output and repeating. This explains the cost of concentrating this particular positive mixture. It does not exclude interference-based calculations or symbolic methods.

## 5. Finite controls

[The arithmetic census](link-deficits.csv) includes all 503,804 ordered index pairs on $2\le N\le4095$, including 1,604 inputs with repeated primes. There were 147,658 affirmative decisions, 250,324 unit deficits and 105,822 larger deficits. Explicit surviving edge counts matched an independent prime-base doubling check.

[The local-state simulation](link-qubits.csv) checked all 1,724 ordered pairs on $2\le N\le63$. It evaluated 701,632 individual label and erasure combinations by local inner products before and after the controlled flips. All agreed with (2). The simulations explicitly iterate labels or prime divisors. They are finite checks of the encoding only.

The original paper does not propose an arithmetic factoring algorithm. Equations (1)–(3) and the sample-cost analysis are applications developed in this research record. No novelty claim has been established.
