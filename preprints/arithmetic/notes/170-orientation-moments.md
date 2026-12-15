# How many predictions are needed to remove a shared exponent?

Research derivation • 14 December 2026

The [linked-character proof](162-linked-characters.md) spends $b^{O(\log\log b)}$ time enumerating possible shared exponents. [Note 169](169-order-decoding.md) permits ambiguity at every conductor. Does allowing errors, fractional confidence and many alternative guesses always bring the exponent down to a constant?

There is a matching order-of-growth obstruction **in the following prediction model**. The argument also gives a parameter that determines the worst-case achievable score up to a subpower factor. It concerns the information retained after the character calculation. It is not a lower bound for factoring or even for all ways of using those characters.

## 1. The common exponent and the prediction budget

Fix a set of distinct prime conductors $r\le R$ and a unit $B_r$ of known order $h_r$ modulo each. Let $U=\operatorname{lcm}_r h_r$. The possible residues of the target are
$$
                       x_r(z)=B_r^z\bmod r,\qquad z\in(\mathbb Z/U)^\times .
$$
This is precisely the form after normalization for the squarefree order calculation with no ignored orders. We also permit general positive orders in the abstract model. The all-trivial case has a singleton state.

A profile gives nonnegative credits $c_r(u)$ to residues, with $\sum_u c_r(u)\le1$ for each $r$. Its score is
$$
                     S(z)=\sum_r(\log r)c_r(x_r(z)).
$$
All logs are natural. A list succeeds at target $T$ on a state if at least one profile attains $T$. The profiles may depend on all the $r,B_r$, the directions and any data held fixed across the states. They must be specified independently of the actual $z$. A list may be selected according to extra advice. For $s$ bits of such advice, count the union of the at most $2^s$ lists.

The model contains exact residue guesses, lists of size $d$ with credit $1/d$ per accepted entry, and the positive parts of the weighted scores $2w_r(u)-\sum_a w_r(a)^2$ by [note 168](168-joint-readings.md). A degree-$d$ monic polynomial over the residue field gives at most $d$ roots, so its full-agreement contribution divided by $\log r$ also fits. The score may grant zero credit on all failed predictions without any penalty. Crucially, the list can use different profiles for different successful states, with no charge for finding which one succeeds except the number available.

Define
$$
               W_h=\sum_{r:\ h_r=h}\log r,\qquad W=\max_h W_h .
$$
The weights combine all conductors testing the same hidden residue of $z$. A profile for each unit class modulo an order maximizing $W_h$ guarantees $W$ simultaneously for every state. This takes at most $R$ profiles. The question is how much larger a guaranteed score can be.

## 2. The moment extremum

Choose $z$ uniformly among the units. For every positive integer $k$,
$$
 \boxed{\displaystyle
   \mathbb E S(z)^k\le
    \sum_{r_1,\ldots,r_k}
     \frac{\prod_{i=1}^k\log r_i}
          {\varphi(\operatorname{lcm}(h_{r_1},\ldots,h_{r_k}))}.}     \tag{1}
$$
Equality holds for the profile placing all mass at $x_r(1)$ at every conductor. Any common unit in place of 1 works. The assertion includes tuples with repeats.

Indeed for each tuple let $H$ be the displayed least common multiple. Reduction of a uniform unit modulo $U$ gives a uniform unit modulo $H$, by the Chinese remainder theorem and equal fiber sizes at prime powers. The map from this residue of $z$ to the tuple of outcomes is injective, since equality at each conductor implies equality modulo each order. The sum of products of credits over feasible outcome tuples is at most the sum over the full Cartesian product, at most one. Dividing by $\varphi(H)$ proves the bound term by term. A common guess is consistent at every tuple and achieves equality.

There is a useful strengthening. Restrict to $z$ such that $2-z$ is also a unit and give the resulting set the uniform measure. For example two local factors with residues $B_r^z,B_r^{2-z}$ have the same product $B_r^2$ for every such state, and both generate the prescribed subgroup. For every $H\mid U$ replace $\varphi(H)$ in (1) by
$$
             L(H)=\prod_{\ell^j\parallel H}
                    \ell^{j-1}(\ell-\nu_\ell),\qquad
          \nu_2=1,\quad \nu_\ell=2\ \text{at odd primes}.
$$
The same argument applies since these are the counts avoiding 0 and 2 at each prime. In a block of prime order $\ell$, multiplying all directed coordinates by either of the units $z$ or $2-z$ preserves all homogeneous zero tests at that order. Even the known product direction is fixed. The local patterns alone do not distinguish the states.

Here and below, the moment extremum is not stochastic domination. With orders 6 and 12 and unit weights, guessing 1 at both covers two of the four units modulo 12 at threshold one hit. Guessing 1 modulo 6 and 5 modulo 12 covers three. Formula (1) remains true.

## 3. A random divisor bounds every profile

For the maximizing profile in (1), a conductor contributes exactly when $h_r\mid z-1$. Consequently
$$
             S_{\rm common}(z)
              =\sum_{h\mid\gcd(U,z-1)} W_h
              \le W\,\tau(\gcd(U,z-1)),                          \tag{2}
$$
where $\tau$ counts positive divisors. In particular *every* profile has its $k$th moment bounded by that of the right side. This is the source of the logarithm in the exponent.

For completeness the following estimates work for both choices of state set, with general orders. Write $V_\ell=\min(v_\ell(U),v_\ell(z-1))$ for $\ell\mid U$, including $V_\ell=v_\ell(U)$ when $z=1$. These variables are independent. For $1\le j\le v_\ell(U)$,
$$
               \Pr(V_\ell\ge j)\le 3\ell^{-j}.
$$
For the unrestricted unit model the exact probability is $1/\varphi(\ell^j)$. For the two-unit model it is $1/L(\ell^j)$. Since $j+1\le2^j$ for $j\ge1$, if $\ell>2^{k+1}$ then
$$
          \mathbb E(V_\ell+1)^k
              \le 1+3\sum_{j\ge1}(2^k/\ell)^j
              \le 1+6\cdot 2^k/\ell .
$$
For smaller primes use $1+3\sum_{j\ge1}(j+1)^k2^{-j}\le\exp(O(k\log(k+1)))$. For instance $(j+1)^k\le k!\binom{j+k}{k}$ and the binomial generating function sums the bound. Multiplication therefore gives
$$
       \log\mathbb E\,\tau(\gcd(U,z-1))^k
          \ll 2^k\big(k\log(k+1)+\log\log(3R)\big).                \tag{3}
$$
Only primes through $R$ occur. The elementary reciprocal prime sum used here follows by taking $s=1+1/\log R$ for $R\ge3$. Then $\sum_{\ell\le R}1/\ell\le e\log\zeta(s)\le e\log(1+\log R)$, using the Euler product and an integral bound. There is no independence assumption on the indicators for the various conductors.

## 4. The growth rate and the polynomial regime

Suppose $\log(3R)\le (\log b)^C$ for a fixed $C$ and sufficiently large $b$. This includes the quasipolynomial conductor range in [note 162](162-linked-characters.md). Put $L=\log b$ and
$$
             k=\left\lfloor\frac{\log L-3\log\log L}{\log2}\right\rfloor .
$$
For large $b$ this is positive and (3) is $o(L)$. Thus for any profile and $T>0$,
$$
             \Pr(S\ge T)\le (W/T)^k\exp(o(\log b)),                \tag{4}
$$
uniformly over all the credit assignments. This uses only the inequality $T^k\Pr(S\ge T)\le\mathbb E S^k$.

**Worst-case consequence.** If $T/W\ge b^\eta$ for fixed $\eta>0$, even covering a fixed positive fraction of all states requires a list of size at least
$$
       \boxed{\displaystyle b^{(\eta/\log 2-o(1))\log\log b}.}     \tag{5}
$$
For a polynomial list of at most $b^A$ profiles the guaranteed score is at most
$$
              W\exp\!\left((A\log2+o(1))\,
                           \frac{\log b}{\log\log b}\right).
$$
Both statements follow by a union bound in (4). When $R$ is polynomial in $b$, enumeration of one maximizing order already guarantees $W$ in polynomial time. Thus $W$ determines the largest worst-case score of polynomial lists **up to a factor $b^{o(1)}$**, provided the normalized coordinates are available. This is constructive as in [note 169](169-order-decoding.md).

For full orders $h_r=r-1$, distinct conductors have distinct orders, so $W\le\log R=b^{o(1)}$. More generally if each index $(r-1)/h_r\le b^{o(1)}$ uniformly, a fixed $h$ occurs at most $b^{o(1)}$ times because $r=1+jh$ is determined by its index $j$. Thus a linear target $T\gg b$ needs at least $b^{(1/\log 2-o(1))\log\log b}$ profiles even with fractional credit. The same conclusion with coefficient $\eta/\log 2$ applies to a target $b^{\eta+o(1)}$. In the progression application the target is the unpaid part of the score, not automatically linear in $b$.

**Relation to the literature.** For full orders and the task of recovering every residue on a product $M$ of distinct odd conductors, the shared period is $\lambda(M)$, Carmichael's function. [Erdős, Pomerance and Schmutz, *Carmichael's lambda function*, Theorem 1](https://math.dartmouth.edu/~carlp/PDF/lambda.pdf#page=1) prove the minimal-order lower bound with every constant below $1/\log 2$ in the exponent of $\log M$. At $\log M\asymp b$ this accounts for the same leading lower-bound constant in the full-period calculation. [Adleman, Pomerance and Rumely, Proposition 10](https://math.dartmouth.edu/~carlp/PDF/paper37.pdf#page=29) give the construction behind the $b^{O(\log\log b)}$ upper bound in note 162. Here the moment proof covers an additional question. Individual predictions may disagree with one another, the weights can be fractional and only part of the log weight has to be won. The conductor product can be much larger than needed. The lower bound still applies in the stated model. No equality of the optimal constants for the upper and lower constructions is asserted.

## 5. What this means for an actual input

There are genuine progressions realizing all the prescribed local patterns separately. For instance take full orders $r-1$ at a fixed finite set of odd primes, and the two-unit states. For each state the classes for $p$ are primitive and hence different from 1. A prime $p$ in the combined unit class exists by [Dirichlet's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf#page=1). Then $\gcd(p-1,M)=1$, so prescribe $q=1\bmod(p-1)$ as well as the indicated classes modulo $M$. Again there are primes $q>p$ in this class. The product is $B^2\bmod M$ throughout. Only the finite congruence patterns are asserted. There is no bound here on the size of these realizing inputs relative to a prescribed experiment, or on survival of the preliminary gcds. In particular (5) does **not** force an actual instance of a particular bit length to be hard.

A full input gives much more than the linked directions and the local product. Its magnitude, other bits, modular powers involving the full input, a proper gcd from another test and the condition that the correct lift divides $N$ can all change the viable states. An algorithm could also operate on the entire list implicitly. Formula (5) concerns explicitly counted separable credit profiles, not the circuit complexity of generating or searching them. It does not exclude a polynomial-time reconstruction from the full input. It identifies a specific loss of information if the procedure first reduces to this model.

## 6. Exact checks

The [64 moment checks](order-moments.csv) use eight conductor bounds, both state sets and moment orders 1, 2, 4 and 8. An independent recurrence on least common multiples computed the right side of (1) with integer weights $\lfloor\log_2 r\rfloor$. It agreed exactly with enumeration at a common guess in every row. Inconsistent point guesses and profiles splitting their mass equally between two guesses respected the bound. At $K=510510$ there were 31 conductors, 92,160 unit states and total weight 260. The fourth-moment bound at score 130 allowed at most 105 states per profile. The common guess covered 28. Requiring $2-z$ to be a unit left 22,275 states, with bound 88 and 25 covered by the common guess. The recurrence and table conventions appear in [the replay guide](REPLAY.md). The asymptotic derivation is separate from these finite checks. No claim of historical priority or formal verification is made.

## 7. A constructive converse for one branch of the search

Write $L(H)$ for either of the two permissible state counts, using $L=\varphi$ in the unrestricted model. Use any positive weights $w_r$ in place of $\log r$. When $D\mid U$, define
$$
           V(D)=\sum_r w_r\,\frac{L(\gcd(D,h_r))}{L(h_r)} .
$$
**After guessing $z\bmod D$ correctly, the largest score guaranteed by a single profile on all remaining states is exactly $V(D)$.** To see this, take the uniform conditional distribution on states extending the guess. Its projection modulo $h_r$ is uniform on $L(h_r)/L(\gcd(D,h_r))$ possible values by prime-power lifting. Any credit assignment of total mass at most one has expected contribution at most the corresponding summand. Conversely, assign equal mass to exactly these possible residues at $r$. That contribution is constant on every extension. The proof of [note 169](169-order-decoding.md) uses this equal allocation in the unrestricted squarefree case.

The optimum has an unexpected second role. Let $m_k$ be the common-guess moment in (1) with these weights, $m_0=1$. Expand into ordered $k$-tuples, and for each tuple write $D$ for its least common multiple of orders. When one more coordinate is appended, its compatibility probability changes by the factor $L(\gcd(D,h_r))/L(h_r)$. Thus
$$
             m_{k+1}
                =\sum_{r_1,\ldots,r_k}
                 \frac{\prod_{i=1}^k w_{r_i}}{L(D)}\,V(D).
$$
This identity gives an exact recurrence with the best conditional guaranteed score as the multiplier. In particular
$$
  m_{k+1}\le
  \left(\max_{D\mid U,\ D\le R^k}V(D)\right)m_k.
$$
If a list of $J$ arbitrary profiles guarantees score $T$ on every state, $T^{k+1}\le Jm_{k+1}$. Applying the recurrence at all smaller indices gives
$$
             \max_{D\mid U,\ D\le R^k}V(D)
                         \ge T/J^{1/(k+1)}.
$$
For fixed $k$ and polynomially bounded $R$ the maximizing divisor in this inequality can be sought by enumeration through $R^k$. For rational weights the comparisons are exact. One may try all these divisors instead. This gives a constructive tradeoff between the number of arbitrary predictions and a search that fixes just one additional residue of the shared exponent.

The [16 finite covering comparisons](order-covers.csv) use the same experiments as section 6. They compare the best lower bound $\lceil T^k/m_k\rceil$ through $k=32$ with the smallest $L(D)$ over $D\mid U$ giving $V(D)\ge T$. At $U=510510$, target 130 and unrestricted units, at least 955 profiles are needed. Guessing modulo 15015 needs 5,760 profiles and guarantees $1165/8$ points. Full enumeration uses 92,160. Requiring both units gives lower bound 258 and a construction with 1,485 profiles instead of 22,275. These are bounds on the minimum in a finite prediction game. They do not assert optimality of the particular upper bounds or a polynomial bound for the growing family.
