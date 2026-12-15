# Correlated labels, rank costs and the common-guess moment

Research derivation • 14 December 2026

[Note 170](170-orientation-moments.md) bounds separate guesses for an unknown exponent. [Note 180](180-three-poles.md) turns a scalar rational norm proof into such a guess. What if one attaches a vector to each entire state, so restrictions at different conductors can share the same dimensions? The orientation collaborator found two extensions, a weighted dimension proof and an operator proof. The exact assumptions differ. A counterexample shows why the normalization in the first one matters.

Use either uniform state space $\Omega$ of note 170. Write $x_r(z)=B_r^z$, $h_r=\operatorname{ord}(B_r)$, and $L(H)$ for its count of admissible residues at a divisor $H$ of the common period. For an ordered tuple of conductors $\boldsymbol r$, a feasible tuple of labels has probability $1/L(H)$ where $H=\operatorname{lcm}_i h_{r_i}$. Set
$$
      M_k=\sum_{\boldsymbol r}\frac{\prod_i w_{r_i}}{L(H)}
$$
for positive weights and length $k\ge1$. This is the moment of guesses at one common state.

## 1. A rank penalty over one field

Over **one common field** give every state a nonzero vector $v_z$ spanning in total dimension $d$. Require
$$
 \frac{\dim\operatorname{span}\{v_z:z\in A\}}d\ \ge\
             \frac{|A|}{|\Omega|}\qquad(A\subseteq\Omega).           \tag{1}
$$
The labels may be nonlinear. For instance a transitive permutation action on states implemented by invertible linear changes on labels ensures (1). Translate a basis chosen among the labels uniformly by the acting group. Its expected intersection with $A$ is $d|A|/|\Omega|$ and every such intersection is independent.

Allow any nonnegative real multiplicities $m_r(z)$. For $s>0$ put
$$
 W_{r,u,s}=\operatorname{span}\{v_z:x_r(z)=u,\ m_r(z)\ge s\},
 \quad S(z)=\sum_r w_r m_r(z),
$$
$$
 C=\frac1d\sum_r w_r\sum_u\int_0^\infty 2s\dim W_{r,u,s}\,ds .
$$
For integer multiplicities the interval from $j-1$ to $j$ charges $2j-1$ times the corresponding rank. This is an abstract charge for shared linear conditions. A concrete interpolation method must justify its own determinant and field assumptions before using this model.

**Theorem.** For every positive integer $k$,
$$
    \min_z S(z)^{2k}\le d C^k M_k,\qquad
    \min_z(2S(z)-C)\le (d M_k)^{1/k}.                              \tag{2}
$$
For constant multiplicity per conductor take $\rho_r=d^{-1}\sum_u\dim\operatorname{span}\{v_z:x_r(z)=u\}$ and $m_r=1/\rho_r$. This gives the simpler bound $\sum_r w_r/\rho_r\le(d M_k)^{1/k}$.

## 2. Proof by multiplication of function spaces

Use the algebra of functions on $\Omega$ with pointwise multiplication. Products of spaces mean spans of products. Let $V$ be the $d$-dimensional space of linear evaluations on the labels. For each $r,s$ let $B_{r,s}$ be spanned by the indicators of the disjoint sets with $x_r=u$ and $m_r\ge s$. Then
$$
       \dim(V B_{r,s})=\sum_u\dim W_{r,u,s}.
$$
Indeed each projection is the restriction of $V$ to a distinct support. Write $\sum_i c_i$ for summation over $r$ and integration with measure $2s w_r ds$, combining constant intervals to get a finite weighted family $B_i$. Ignore zero spaces.

Choose a nonzero $U\subseteq V$ minimizing
$$
             \gamma=\sum_i c_i\dim(U B_i)/\dim U\le C.
$$
The minimum exists since the dimension tuples are finite. We use a weighted form of the linear growth argument of [Lecouvey, Proposition 3.1 and §4](https://arxiv.org/pdf/1109.0134#page=9). Here a direct proof allows zero divisors. For every function space $D$,
$$
                     \sum_i c_i\dim(U D B_i)\le\gamma\dim(U D).
$$
Adjoin one generator $f$ at a time to $D$. With $K$ the previous $UD$, let $U_f=\{u\in U:uf\in K\}$. Dimension on the right before weighting increases by $\dim U-\dim U_f$. In the $i$th term on the left the increase is at most $\dim(U B_i)-\dim(U_f B_i)$ since multiplication by $f$ sends $U_f B_i$ into $K B_i$. Minimality gives the required inequality on increments, also when $U_f=0$. Iterating gives
$$
        \sum_{i_1,\ldots,i_k}\left(\prod_j c_{i_j}\right)
           \dim(U B_{i_1}\cdots B_{i_k})\le\gamma^k\dim U .
$$

Let $A$ be the support of $U$, the union of supports of its members. Each joint fiber meeting $A$ and the simultaneous cutoffs contributes at least one independent dimension. Its entire uncut size is $|\Omega|/L(H)$. Thus for fixed $\boldsymbol r,\boldsymbol s$ the dimension is at least
$$
            L(H)\mathbb E[{\bf1}_{A}\prod_j{\bf1}_{m_{r_j}\ge s_j}].
$$
Integrate, using $\int_0^{m}2s\,ds=m^2$. Cauchy–Schwarz over tuples gives
$$
 C^k\dim U\ \ge\
 \mathbb E\left[{\bf1}_A\sum_{\boldsymbol r}
         L(H)\prod_j w_{r_j}m_{r_j}(z)^2\right]
      \ \ge\ \mathbb E[{\bf1}_A S^{2k}]/M_k .
$$
By (1) on the complement, $|A|/|\Omega|\ge\dim U/d$ since the complementary labels are annihilated by $U$. This proves the first bound. The second follows from $2\sqrt{Ca}-C\le a$ at $a=(d M_k)^{1/k}$.

By note 170, with full orders and the conductor range there, polynomial dimension therefore permits guaranteed net score only $b^{o(1)}$ for weights $\log r$. To force $b^\eta$ on every state would require $d\ge b^{(\eta/\log 2-o(1))\log\log b}$. This concerns a single balanced rank model. Independent unrelated representations over different residue fields are outside its proof.

## 3. A failure without balance and a repair

Take conductors $47,59,83,107$ with orders $23,29,41,53$ and ordinary unit states. Give 31 distinct states the distinct labels $e_2,\ldots,e_{32}$, and every other state $e_1$. Every fiber still meets the bulk. For $h_r-1$ possible local values, $\rho_r=(31+h_r-1)/32$. With unit weights and $m_r=1/\rho_r$ the guaranteed net score is
$$
          T=36530368/18427411,\qquad M_3=10265/64064.
$$
Here $T^3\simeq7.791>32M_3\simeq5.127$. Assigning dimensions to a few exceptional states made the average charge artificially cheap.

For arbitrary nonzero labels replace $C$ by the maximum normalized penalty over all nonempty restrictions of the state set, using each restricted dimension. To prove (2) with this charge, choose a nonempty subset maximizing size divided by rank. It obeys (1) internally. For its size $n'$ and dimension $d'$ we have $d'|\Omega|/n'\le d$. Each uncut joint fiber inside it has conditional probability at most $|\Omega|/(n'L(H))$. Repeating the proof loses this single factor $|\Omega|/n'$ in the moment inequality, absorbed by $d/d'$. This is an analytical upper bound. The proof need not compute the maximum efficiently.

## 4. A different result for complex matrices

For each $r$ let $A_{r,u}$ be positive semidefinite matrices of size $d$ with $\sum_u A_{r,u}\preceq I$. No commutation hypothesis is imposed. Define $Q(z)=\sum_r w_r A_{r,x_r(z)}$. Then
$$
               \mathbb E\lambda_{\max}(Q)^k
                  \le\mathbb E\operatorname{tr}Q^k\le dM_k .       \tag{3}
$$
This even permits choosing an optimal unit vector separately for each state.

For a tuple, label choices can be parametrized by allowed $a_i$ modulo $h_{r_i}$. Compatibility is exactly $a_i=a_j$ modulo the pairwise gcds by the generalized Chinese remainder theorem. Apply additive character orthogonality to every equality. The sum over compatible tuples of the ordered matrix products becomes an average of ordered products of
$$
                        \sum_a \chi(a) A_{r,B_r^a}
$$
with unit phases. Such a matrix is a contraction. Indeed the absolute value of its matrix element between two unit vectors is at most the geometric mean of their quadratic forms for $\sum_a A_{r,B_r^a}$, by positive semidefinite Cauchy–Schwarz followed by scalar Cauchy–Schwarz. Thus the trace of each product is bounded by $d$ in absolute value. Divide by $L(H)$, expand $Q^k$ and sum. The first inequality follows from positivity. This proof works with repeated indices and the two-unit model. It is a different statement from (2) and uses no balance hypothesis.

The [replay guide](REPLAY.md) includes the counterexample and 300 exact matrix moment comparisons. Neither bound rules out new arithmetic supplying a relation on an orbit, as in [note 179](179-trace-sidon.md).
