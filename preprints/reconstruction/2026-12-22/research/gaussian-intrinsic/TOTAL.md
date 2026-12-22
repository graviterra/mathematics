# The total score splits off from the entire generated geometry

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the completed ranked diagram of [the seven Gaussian readings](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md). In each frame let $A=(A_1,A_2,A_3)$ be the inclusion scores and $H=\sum_i A_i$. This total is common to all frames and has law $\nu=N(0,3)$ in bit units. Let $D^\circ$ use only the cuts of scores $v\cdot A$ with $\sum_i v_i=0$, including all frames, thresholds, rational constructions and rank limits.

**Theorem.** In each arity, with operations pointwise, ranks integrated and the binary group acting on the values,
$$
                   \boxed{\quad D \simeq L^0(\nu;D^\circ).\quad}       \tag{1}
$$
Here the right side consists of measurable families of labels, identified up to almost everywhere equality for the rank metric. Equivalently, complete the finite-valued families in integrated rank distance. Under this identification $D^\circ$ is the constant families, the total events act by restriction, and a cut $w\cdot A\ge u$ has value at $h$
$$
        (w-\beta\mathbf1)\cdot A\ge u-\beta h,\qquad
                         \beta=\tfrac13\sum_i w_i.
$$
This is a factorization of distinguished relations in **all** arities. It does not posit a joint probability law of the scores in incompatible frames.

## 1. Condition on the exterior degrees

In the [finite exterior construction](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/DIGITS.md), take the summands of fixed exterior degrees $j_s\in\{0,1,2,3\}$ in each of $m$ slots. All adapted basis changes preserve this decomposition. Every input splits over it, so every finite term does also, by the direct sum identities for the four operations. Choose the same lifted basis for each input across the slots of a summand, with the usual relabeling among the 168 copies. All ranks in a degree sector below are divided by that sector's own unary length.

The weight of a degree list in total rank is its probability for independent $j_s$ with
$$
            \Pr(j_s=j)=2^{-3}\binom3j,\qquad
            H=\frac{2\sum_s j_s-3m}{\sqrt m}.
$$
The ranks of a term on that list depend only on its four degree counts, by permutation of slots. Within any particular frame the conditional score law is given by independent uniformly chosen subsets of size $j_s$ in each slot. In particular, for centered weights $v$ the contribution of **each** slot before division by $\sqrt m$ has conditional mean zero. It is identically zero at degrees zero and three. At degrees one and two it has the law of $2v_i$ and $-2v_i$, respectively, for a uniformly chosen index $i$. Its variance there is $4\|v\|^2/3$.

Call counts typical if all four frequencies differ from the displayed probabilities by at most $m^{-1/4}$. Their total probability tends to one by Chebyshev's inequality.

## 2. All typical degree counts give the same limiting ranks

Use a common core consisting of
$$
                   n_m=\max\{0,\lfloor3m/8-m^{3/4}\rfloor\}
$$
slots each of degree one and two. Every typical list contains these slots after reordering. Keep the original normalization $\sqrt m$, and in each centered cut ignore every slot outside the core. The degree-zero and degree-three slots contribute exactly zero. There are $O(m^{3/4})$ remaining nontrivial slots off the core, so the discarded contribution has conditional variance $O_v(m^{-1/4})$ uniformly over typical lists.

For a nonzero centered $v$ the common core score converges in law to $N(0,\|v\|^2)$ by the ordinary central limit theorem applied to pairs of slots. For any $\delta>0$, the conditional discrepancy of a cut at $u$ from its core version is bounded by the probability of a core value within $\delta$ of $u$, plus $O_v(m^{-1/4}/\delta^2)$. This is a rank distance because the two subspaces for this input use the same adapted basis. Taking first $m\to\infty$ and then $\delta\downarrow0$ gives uniform convergence to zero. Constant tests are exact.

Fix any finite term $P$ on centered inputs. By nonexpansion, the accumulated error is bounded by the sum of these input errors with repetitions. The core version is independent of the degree counts in normalized rank. Indeed at all stages it is just the same core calculation repeated on every basis element of the unused free tensor factors. Rational operations can be performed with denominators cleared, using the [stage-to-limit rule](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md#4-all-matrix-operations). The choice of integral representatives for rational matrix operations is fixed across all sectors for this finite term.

Consequently the conditional ranks differ from one common sequence by $o(1)$ uniformly on all typical lists. They are bounded by the arity elsewhere. The common sequence has ultralimit $r(P)$ because the unconditional rank does. For a finite union $E$ of total intervals we may restrict the weighted sum to the degree lists with $H\in E$. Using the Gaussian limit of $H$ gives
$$
                     r(P|_{H\in E})=\nu(E)\,r(P).                 \tag{2}
$$
There is no need for an ordinary limit of the ranks of the core calculations. Equation (2) extends to every $P\in D^\circ$ and every measurable total event by nonexpansion and approximation. Applied also to intersections it gives the corresponding identity for distances.

## 3. From conditional ranks to the full diagram

Paste a simple family with values $P_i\in D^\circ_a$ on disjoint total events $E_i$ to $\sum_i P_i|_{H\in E_i}$. These restrictions are distinguished, using both signs of the total and their rank limits. The summands split every old predicate. Consequently the pasting commutes with each operation after refining to a common partition, and (2) gives
$$
            r\big(\textstyle\sum_i P_i|_{H\in E_i}\big)
                    =\sum_i\nu(E_i)r(P_i).
$$
This defines an isometric map on simple families. All sorts of $D^\circ$ are complete and separable. Rational weights of sum zero and rational thresholds give a countable dense list of centered cuts by the continuous one-frame Gaussian law, and finite rational operations preserve separability. Simple families are dense among measurable families by a countable dense list of values and truncation. Completeness follows by selecting a subsequence of summable successive distances and taking pointwise limits almost everywhere. Thus the isometry extends with closed image.

It is onto. Each weighted input in a frame decomposes as $\beta H+v\cdot A$ with centered $v$. For $v=0$ it uses only a total event. Otherwise truncate the total to a bounded interval and replace it by a step function there with uniform error at most $\delta$. The difference in the cut is bounded by the discarded tail plus the probability of a strip of width $2|\beta|\delta$ around the threshold of the original nonconstant Gaussian score. Both errors can be made arbitrarily small. The step approximants are precisely the pastings in (1), and converge to the indicated measurable family by the centered Gaussian law. This proves (1) since the image contains every generator. The group action is pointwise since it fixes the total and sends centered weights to centered weights in the relabeled frame.

## 4. Exactly where to look for an intrinsic field

For a diagram $B$, let $A(B)$ consist of total maps with distinguished graphs, and $C(B)$ those preserving its input cuts by inclusion. Each input cut in both diagrams has a distinguished complement using the opposite test. Thus $C(B)=Z(A(B))$ by [the graph criterion](RIGIDIFICATION.md#4-consequences). On operators use the rank distance of the difference, half the graph distance. Then
$$
 A(D)\simeq L^0(\nu;A(D^\circ)),\qquad
 \boxed{\ C(D)\simeq L^0(\nu;C(D^\circ)).\ }                      \tag{3}
$$
Indeed the graph test holds exactly when the projection and kernel defects vanish almost everywhere. The ring operations are pointwise. To test centrality it suffices to test against a countable dense subset of constant operator graphs of $A(D^\circ)$, since composition and addition are continuous. Intersecting the full-measure sets makes the pointwise operator central almost everywhere. The converse is immediate by pointwise commutation.

For **every field** $K$ of characteristic zero there is consequently an equivalence
$$
       K\hookrightarrow C(D)
           \quad\Longleftrightarrow\quad K\hookrightarrow C(D^\circ).
$$
An embedding on the right gives constant sections. A unital subfield of either operator ring is countable, since distinct elements have rank distance one in a separable metric space by invertibility of their difference. On the left take representatives for countably many field elements, impose the countably many identities including the inverses and the unit, and evaluate at any total outside the combined null set. The homomorphism to the nonzero ring there is injective. The same argument applies to any countably specified system of exact equations. In particular, a total scalar with bijective difference from every rational scalar exists globally if and only if one exists on the centered diagram.

**A single realization works simultaneously.** In the [realization constraining external operators](RIGIDIFICATION.md#3-a-realization-constraining-arbitrary-operators), use any countable partition into positive total intervals. On a common good interval for any finite list of field generators, their actions are represented by scalar graphs. Each interval diagram is given by (1) with the total law conditioned on the interval, with no change in the centered diagram. Thus the same countable evaluation argument gives an embedding of the generated field into $C(D^\circ)$. This also works with the first diagonal block when requiring literal group maps. Hence **one** realization simultaneously admits exactly the finitely generated invisible fields which act by scalar graphs in every realization. No partition adapted to an individual field is necessary here.

The independent total provides the large algebra of [measurable rational scalars](APPROXIMATION.md). By (3) a field such as $\mathbb Q(t)$ in the observable center would require a field already in the centered geometry. Fluctuations of the total cannot supply it.
