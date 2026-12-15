# Replaying the deterministic choice of experiment

Research record • 14 December 2026

For the parity decoder in [note 59](59-gauss-lift.md) the most important check is the prediction before seeing the answer. At every nontrivial branch the two proposed sums must be different. The branch computation uses only the input, a candidate prefix, modular inverses and Euclidean floor sums. The data record the costs separately from the cost of the response.

| Check | Instances | Queries | How the answer was obtained |
|---|---:|---:|---|
| [Parity, small](gauss-direct.csv) | 116 | 673 | Directly inspected 3,610,043 odd positions |
| [Parity, census](gauss-census.csv) | 18,181 | 269,129 | Simulated from the supplied primes |
| [Second bit, small](flip-direct.csv) | 116 | 813 | Directly inspected 8,463,680 positions |
| [Second bit, census](flip-census.csv) | 18,181 | 338,906 | Simulated from the supplied primes |

Every instance was split. The smaller population consists of distinct odd semiprimes through 600 and is included in the census through 100,000. Each direct response was checked against the separate formula using factors. These direct scans can have exponential length. The large census verifies the decoder only.

## 1. The earlier modulo-four version

The count $F_m(s)$ in [note 60](60-primitive-rank.md) gives the original version of the experiment. Its shift identities for powers $s\ge8$ are

$$
 F_{m+2s}(s)=F_m(s)\pmod4,\quad
 F_{-m}(s)=-F_m(s)\pmod4,\quad
 F_{m+s}(s)-F_m(s)=2\epsilon(m)\pmod4.
$$

Here negative arguments are interpreted by periodic extension. To verify them use

$$
 F_m(s)=\frac{m-1}2 - \sum_{j=1}^{s-1}(-1)^{j+1}
                    \left\lfloor\frac{mj}{2s}\right\rfloor .
$$

This counts successive changes between upper and lower halves. The expression at $-m$ is its negative since the interior fractions are nonintegral. The change at $m+2s$ equals $s/2$, zero modulo four. At $m+s$ the terms $\lfloor j/2\rfloor$ cancel in adjacent pairs. The change is $s/2$ minus the number of odd $j<s$ with $[mj]_{2s}\ge s$. Pair $j,s-j$ to get twice the parity of the count with $j<s/2$, already proved to be $\epsilon(m)$ in note 59.

The prediction now uses $F_{Ax}(s)+F_{Ay}(s)\bmod4$. The observed count $B_s$ from note 60 is even and $F_{AN}(s)+F_A(s)-B_s$ gives that prediction. In the different-character case preserve the actual positive orientation in the correct trial. In the equal-character case the sum is even, so negating both leaves it unchanged modulo four. In the bisection replace $D(z)$ by $(F_{z+H}(s)-F_z(s))/2\bmod2$. Differences here are even by the Gauss lemma. Replacing a partner by its negative reverses a sign but has no effect on a difference of zero or two modulo four. This proves the same branch rule for the earlier implementation. The parity version makes a single correction bit sufficient.

An early test stopped at $319=11\cdot29$ because the final check used the integer $-x$ where the positive representative $2^b-x$ was required. After correction both experiments recovered 29 on this instance. The files contain the corrected runs.

## 2. More than two prime factors and the scale

[The rank table](gauss-rank.csv) covers every odd $3\le N<1024$ at the seven scales $s=8,16,\ldots,512$ in powers of two. We computed 259,588 entries by squarefree divisor inclusion-exclusion, with 2,520 also compared to literal enumeration. The number of differences before the cyclic vector became zero matched the dimension formula on all 3,577 profiles. There were 254 zero profiles and 151 identically one profiles.

[The prime extension table](gauss-prime.csv) directly evaluates all three parity expressions in section 3 of note 60 on 390 choices of $N,A,s$. The first prime larger than $N$ in the required class was used for this check, with maximum 821. The 2,598,602 inspected positions verified the identity. The small search says nothing about the general complexity of finding the prime.

The [replay guide](REPLAY.md) specifies the branch, counting and data conventions. The independent [fixed-threshold calculation](62-jump-recovery.md) extends factor recovery to arbitrary composites using a different parity input.
