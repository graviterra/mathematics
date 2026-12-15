# What do the arithmetic readings determine?

[39 selected theorems](../lean/TetraStereo/Combinatorics/ArithmeticResults.lean) · [Index by family](../THEOREMS.md) · [Notebook](../../preprints/arithmetic/) · [Build plan](../../verification/records/arithmetic.plan) · [Recorded run](../../verification/records/arithmetic.log)

**Two inverse problems have exact answers.** A binary signature recovers an odd divisor. A table of mixed products recovers the product on every direction, even when no single reading isolates that direction. The open algorithmic question is how to obtain enough information efficiently from an arbitrary integer.

## The same divisor from different words

Let $N>0$, let $d>1$ be an odd divisor, and take **any** integer $M>N$. For every $k\ge1$ let

$$
D_k=\bigvee_{h=1}^k\lfloor M/d^h\rfloor
$$

use bitwise OR. Let $A$ be the smallest odd integer at least $M/(D_k+1)$, and let $B=\lfloor N/\lceil ND_k/M\rceil\rfloor$. The [exact decoder](../lean/TetraStereo/Combinatorics/ArithmeticSignature.lean#L120) gives $d=\max(A,B)$. Even if the length $k$ is unknown, two distinct odd divisors of the same $N$ cannot give the same word at the same scale.

For example take $N=315$, $M=512$ and $d=7$. The first word is $73$, the next is $73\lor10=75$, and including the next term $1$ leaves it at $75$. Both $73$ and $75$ decode to $7$.

**Why truncation works.** The first term gives $M<d(D_k+1)$. Bounding OR by addition gives $(d-1)D_k\le M$ by induction. The first inequality implies $A\le d$. Multiply it by $N/d$ and use $N<M$ to get $\lceil ND_k/M\rceil\ge N/d$, hence $B\le d$. If $M<d^2$ then only the first term can be nonzero, so $B=d$. Otherwise $D_k\ge d$ and

$$
(d-2)(D_k+1)<(d-1)D_k\le M.
$$

The previous odd candidate is too small, so $A=d$. This generalizes the decoding step of [note 01](../../preprints/arithmetic/notes/01-signatures.md).

### Which words do binomial coefficients supply?

Set $M=2^b>N$. Position $j$ in the Lean file represents $C_{j+1}=\binom{2^{j+1}}{2^j}$. For primes $p$, [divisibility](../lean/TetraStereo/Combinatorics/ArithmeticSignature.lean#L159) identifies the bit of $D_b$ at position $b-1-j$ with $[p\mid C_{j+1}]$. The proof uses Mathlib's Kummer theorem and the parity of each quotient. It makes no claim that the oracle supplies the shorter words.

For $N=pq$ with distinct odd primes, their full words differ. At a differing position, the row of answers $[N\mid C_i C_j]$ as $j$ varies reproduces the other prime's word. The [row theorem](../lean/TetraStereo/Combinatorics/ArithmeticSignature.lean#L240) proves that some row decodes to $p$ or $q$. Scanning the whole symmetric table uses at most $b(b+1)/2$ distinct entries. The sharper [two-batch, $9b$ bound](../../preprints/arithmetic/notes/02-linear-reduction.md) and the bit complexity are written arguments outside this proof.

## Exactly what survives in a table of products

Let $E$ be a finite vector space over a field of size $q$. Each label $v_i$ is a linear form and carries a weight $a_i$. Define $H_z$ as the product of weights with $v_i(z)=0$, and $T_w$ as the product whose labels are nonzero scalar multiples of $w\ne0$. The zero label contributes to every $H_z$ and to no $T_w$.

[The integer identity](../lean/TetraStereo/Combinatorics/ArithmeticContrast.lean#L172) of [note 196](../../preprints/arithmetic/notes/196-interval-masses.md) holds in every commutative monoid. With $P=\ker w$,

$$
\left(\prod_{z\in P}H_z\right)^q
=\left(\prod_{z\in E}H_z\right)T_w^{\lvert P\rvert(q-1)} .
$$

For positive integer weights this determines $T_w$ uniquely. The [base-two logarithm version](../lean/TetraStereo/Combinatorics/ArithmeticMeans.lean#L121) subtracts the full mean from the mean on $P$, leaving $(1-1/q)\log_2 T_w$. [Cancellation](../lean/TetraStereo/Combinatorics/ArithmeticContrast.lean#L107) also covers arbitrary additive functions independent of a coordinate where the target has a nonzero coefficient. For the prime-power sum the proof requires each multiplicity below the field characteristic. The [threshold lemma](../lean/TetraStereo/Combinatorics/ArithmeticMeans.lean#L153) assumes the score bounds in [note 194](../../preprints/arithmetic/notes/194-direction-contrast.md).

**Converse.** Fix the query $z$. Each missed label has a unique representative $w=v_i/v_i(z)$ with $w(z)=1$. Hence

$$
H_z\prod_{w(z)=1}T_w=H_0=\prod_i a_i .
$$

The [product equality](../lean/TetraStereo/Combinatorics/ArithmeticInverse.lean#L65) needs no division of weights. For positive integers, [table_iff](../lean/TetraStereo/Combinatorics/ArithmeticInverse.lean#L75) proves that equal complete tables are equivalent to equal totals and equal products on every nonzero direction. The lists can have different lengths. Arithmetic weights such as prime powers are positive.

Zero **weights** change the answer. Take labels $0,w$ with weights $(1,0)$ in one experiment and $(2,0)$ in another. Both have total zero and the same line products. A query with $w(z)=1$ reads 1 or 2. This [counterexample](../lean/TetraStereo/Combinatorics/ArithmeticInverse.lean#L108) explains the positivity condition.

[Seven.all_targets](../lean/TetraStereo/Combinatorics/ArithmeticSeven.lean#L36) checks the [seven-prime example](../../families/020/) by evaluating square tests and integer products in the kernel. All seven targets satisfy their fourth-power identities.

## Three connections and their limits

| Study | Lean result | Separate evidence |
|---|---|---|
| [008 · Music and shifts](../../families/008/ARITHMETIC.md) | [Pair correlations](../lean/TetraStereo/Combinatorics/ArithmeticCorrelation.lean#L118) give $(q-1)a^2/q^2$ for one shifted stripe of weight $a$ plus arbitrary functions of other directions. | The relation criterion for recovering offsets and the minimum of three stencils for 17 shifts are written results. |
| [011 · One witness](../../families/011/ARITHMETIC.md) | [Three coordinates](../lean/TetraStereo/Combinatorics/ArithmeticSparse.lean#L99) are determined up to a common nonzero scale by two full lists of ratios and one omitting 1, provided at least two nonzero ratios other than 1 exist. | Refining by gcd keeps prime powers together. The general sharp probe count has a written proof and finite checks. |
| [018 · Counts on rings](../../families/018/ARITHMETIC.md) | Under the original trace law, [pooled_iff](../lean/TetraStereo/Combinatorics/ArithmeticGauge.lean#L112) characterizes equal tables at fixed word count by equality of directional multiplicities. Each word supplies an independent comparison. The [AND gate](../lean/TetraStereo/Combinatorics/ArithmeticGate.lean#L32) has a unique extension with a fixed palette. | The margin search has a numerical replay. The circuit-to-ring counting reduction and factor decoder are written arguments. |

## Replay the 39 entry checks

Use a trusted Lean 4.28.0 project with the same three Lake descriptors and prepared dependency cache. The [script](replay.sh) needs Bash, Git, unzip, Python 3.11 or later and a Linux user manager with enforceable cgroup v2 memory and swap limits. Set `PROJECT` to the path of that project. Run these from the mathematics repository root.

```bash
bash formalizations/arithmetic/replay.sh --check "$PROJECT"
bash formalizations/arithmetic/replay.sh --run "$PROJECT"
```

Each invocation stages a fresh project under the ignored tmp directory. It compares all pinned dependency revisions and checks tracked changes. The package cache is shared and writable. Its compiled artifacts and untracked files are trusted. The ten arithmetic sources are local. The 18 supporting modules are the dependency closure of UniversalGaugeProbe from the [pinned archive](../../verification/packages/universal-gauge.zip), including the local [assertion command](../lean/TetraStereo/KernelOnly.lean) checked for byte equality.

The run compares the plan with the recorded 28 modules and invokes only the bounded helper under a 4 GiB aggregate limit with swap disabled. It records the peak in the staged build log. The 39 [entry assertions](../lean/TetraStereo/Combinatorics/ArithmeticResults.lean) check that transitive axiom dependencies are limited to Lean's propositional extensionality, classical choice and quotient soundness. Counts exclude repeated checks inside the modules. This run does not certify all 293 notes or an efficient method for producing the measurements.
