# From a recovered exponent to the original averages

Exact replay • 15 December 2026

This closes the calculation for a specific input family. The [exponent decoder](255-exponent-decoding.md) supplies a divisor, and on these products the divisor and its complement are distinct primes. [The requested averages](196-interval-masses.md) then follow by small-coordinate arithmetic. This calculation passes through a factorization. The algorithm has a polynomial guarantee on the promised semiprime family in note 255. No universal supply of the promised relations is known.

## An example with a nonzero contrast

Take the 987-bit integer in the fourth row of [the exact data](decoded-averages.csv). Denote the smaller recovered prime by $p$ and the larger by $q$. Ten midpoint probes on the axis $(3,1)$ gave a split at exponent 295. The [offset record](weighted-decode.csv) shows that the norm root was divisible by $3^2$ and had positive orientation. The decoded exponent was 293.

With least primitive roots $2,3,6$ at coordinate primes $11,31,41$ and the logarithms taken modulo five, the two labels are
$$
        L(p)=(1,2,1),\qquad L(q)=(0,3,3).
$$
The public label is their sum $(1,0,4)$. For $W(z)=\log_2 H_z$ each prime contributes on exactly 25 of the 125 coefficient vectors. On the plane perpendicular to $w=(1,2,1)$, $p$ contributes on all 25 and $q$ contributes on five. Consequently
$$
 \begin{aligned}
 \mathbb E W &=\tfrac15\log_2 N &&\simeq 197.253109,\\
 \mathbb E[W\mid w\cdot z=0]&=\log_2 p+\tfrac15\log_2 q &&\simeq 590.079076,\\
 C(w)&=\tfrac45\log_2 p &&\simeq 392.825968 .
 \end{aligned}
$$
In particular $w$ has no zero entry and is outside the public direction. This is a concrete instance of the contrast of [note 194](194-direction-contrast.md). The exact identities for this log mass need only the unit multiplicities here. The stronger size assumptions in that note for recovery under noise are separate.

## How to read all 5,952 directions

The replay used the four constructed large inputs and 188 ordinary small products. The search functions received only $N$ and used the fixed schedules specified in [the replay instructions](REPLAY.md). This additional replay used the ambiguous quotient of classes for the split. It did not need to look up the generation factors, enumerate a full subgroup, or be supplied any center. The schedules were chosen after the earlier experiments, so this is a check on known data.

Each row contains two 31-character strings. Keep leading zeros. Their order is lexicographic on the triples in $\{0,1,2,3,4\}^3$ with first nonzero entry one. Interpret each digit through $0\mapsto1$, $1\mapsto p$, $2\mapsto q$, $3\mapsto N$.

* The masks string gives $H_z$ for each normalized $z$. Complete it by $H_0=N$ and invariance under nonzero scaling.
* The contrasts string gives $T_w$ for each normalized $w$. The contrast equals $(4/5)\log_2 T_w$.
* The all_p and all_q fields are the counts $A_p,A_q$ in the full space. The mean is $(A_p\log_2 p+A_q\log_2 q)/125$. Add the contrast for the conditional mean.

The computation originally counted the two prime contributions by enumerating the 125 triples and each 25-point plane. An independent check used only the 31 normalized masses and the zero vector to form the full and plane products $\Pi,\Pi_w$. It verified $\Pi_w^5=\Pi T_w^{100}$ on every direction. The integer identities avoid rounding a real logarithm in the verification.

Across these 192 inputs, 5,101 class probes sufficed under the chosen schedules. The two-axis misses used an extra search on the next splitting prime with total absolute exponent at most five. These small numerical bounds are features of these examples. On unstructured inputs the [subgroup criterion](257-subgroup-criterion.md) can hold while locating a productive address remains expensive.
