# A single root forces doubly exponential delay in every fixed dimension above two

**Graviterra** · Independent composition

[Two primitive scores](DEEP-TWO-SCORES.md) · [Convex geometries](THEOREM.md) · [Channels](CHANNELS.md)

Assign each label $x$ a real vector $s(x)\in\mathbb R^d$. A word has counts $c\in\mathbb Z_{\ge0}^d\setminus\{0\}$, length $\|c\|_1$, and score $c\cdot s(x)$. A label belongs to $C(S)$ if it never strictly beats every member of $S$ on the same word. The cutoff is the least $N$ for which words of length at most $N$ give the whole closure.

**Theorem 1.** For every $d\ge3$ and $k\ge1$ there is a convex geometry on
$$
 n=8k+2d+11
$$
labels with the following properties.

* It requires exactly $d$ primitive scores. All singletons are closed. Only one label $z$ can ever enter the closure of a set omitting it.
* Every implication adding $z$ is witnessed by two or three leaves. The two-leaf rules are a perfect matching on the leaves.
* In **every** realization with $d$ real scores, the cutoff satisfies
$$
 \boxed{\displaystyle (d!)^2\big(dN^{d-1}\big)^{2d}>2^{2^k}.} \tag{1}
$$
  In fact it suffices that the words through length $N$ witness an indicated list of $O_d(k)$ strict wins by $z$, each against exactly $d$ leaves.

This gives a lower bound of $2^{2^{\Omega_d(n)}}$ after optimizing every score. The maximum number of leaves in a minimal implication stays at three even when the number of primitives grows. Section 5 also proves $\exists\mathbb R$-completeness of recognition for one-root geometries with rules of this size.

The proof encodes planar orientations by strict sign patterns. A related connection between arrangements and sign matrices appears in [Bhangale and Kopparty](https://sites.math.rutgers.edu/~sk1233/signrankNP.pdf). Here the observable data are membership in a closure. Word counts constrain one side of the resulting matrix factorization, which gives a quantitative bound on the other side.

## 1. A geometry from planar points

Take $m\ge3$ affine planar points in general position as column vectors $p_i=(x_i,y_i,1)^{\mathsf T}$. Choose a column $L\in\mathbb R^3$ outside every plane spanned by two of these columns. For each triple $i,j,k$ write
$$
 L=\alpha_i p_i+\alpha_j p_j+\alpha_k p_k. \tag{2}
$$
All three coefficients are nonzero and depend on the triple.

Use one root $z$, two leaves $(i,+),(i,-)$ for each point, and two leaves for each of $d-3$ additional indices called anchors. Signs are identified with $\pm1$. The rules adding $z$ are precisely the following, together with their consequences under enlargement of the premises.

1. Each matching pair $\{(i,+),(i,-)\}$, for any point or anchor, adds $z$.
2. Each triple of point indices has exactly one signed triple adding $z$. Its signs are $-\operatorname{sgn}(\alpha_i,\alpha_j,\alpha_k)$.

No other label can be added. These rules define a closure operator, and anti-exchange follows because only $z$ can enter. In particular all leaves are free, meaning that each can be exposed against all the other labels simultaneously.

To realize the rules, pad $p_i$ and $L$ by zeros in $\mathbb R^d$ and give the anchors the last $d-3$ standard basis vectors. Write $b_i$ for the resulting point or anchor columns. Consider strict inequalities
$$
 \sigma_i b_i\cdot w>0\quad ((i,\sigma_i)\in S),\qquad L\cdot w=1. \tag{3}
$$
A sign pair makes these impossible. Otherwise the anchor coordinates are independent and the remaining problem lies in an affine plane. Any two point indices allow every sign choice by independence with $L$. On a triple the three evaluations $p_i\cdot w,p_j\cdot w,p_k\cdot w$ can take arbitrary values subject to their $\alpha$-weighted sum being one. This excludes exactly the sign choice in rule 2. For every other sign choice, make one positive contribution sufficiently large and normalize. By Helly's theorem in the plane, every infeasible set already contains one of the stated obstructions.

Choose one witness for each feasible set of leaves. Enclose this finite collection in the relative interior of a simplex of dimension $d-1$ in the chart $L\cdot w=1$. Its $d$ vertices give an invertible column matrix $T$ with $T^{\mathsf T}L=\mathbf1$. Every selected $w$ has the form $Tc$ with $c>0$. Conversely every nonnegative nonzero $c$ gives a point of the chart after normalization. Give $z$ score zero and leaf $(i,\sigma)$ provisional profile
$$
 v_{i,\sigma}=-\sigma T^{\mathsf T}b_i.
$$
Thus strict root wins are exactly the feasible sets in (3). Strict real wins can always be approximated rationally and denominators cleared to give words.

### Exposing every leaf

Each provisional profile has both signs among its coordinates, since both single signs at its index are feasible. No two profiles are positive multiples. For each profile $v$ choose $d$ independent vectors $w>0$ with $w\cdot v>0$, and let $W$ be the union of these choices. Rescale each profile positively by setting
$$
 u_v=\frac{v}{\big(\sum_{w\in W}(w\cdot v)_+^2\big)^{1/2}},
 \qquad q_v=\sum_{w\in W}(w\cdot u_v)_+ w ,
$$
where $t_+=\max(t,0)$. This preserves all strict root wins. We have $q_v>0$, $q_v\cdot u_v=1$, and
$$
 q_v\cdot u_{v'}\le
 \sum_{w\in W}(w\cdot u_v)_+(w\cdot u_{v'})_+\le1.
$$
Equality would make the two unit vectors of positive parts identical. The $d$ independent witnesses chosen for $v$ would force $u_v=u_{v'}$. Thus every leaf strictly wins against all other labels, as required.

## 2. Recovering the orientation from arbitrary scores

In any realization define
$$
 h_i=s(i,-)-s(i,+),\qquad e=\mathbf1.
$$
If a word $c$ gives a strict win by $z$ against leaf $(i,\sigma)$, the opposite leaf scores at least as much as $z$ on that word by rule 1. Hence
$$
 \sigma h_i\cdot c>0,\qquad e\cdot c>0. \tag{4}
$$
This argument does not assume any symmetry of the two actual profiles.

For each triple $i,j,k$ use the seven allowed sign choices together with **all** choices of signs on the anchors. Each such set of $d$ leaves admits a strict root win. Denote the recovered anchor columns by $a_1,\ldots,a_{d-3}$ and their ordered list by $F$. We obtain the following two facts using just (4).

* The $d$ columns $(h_i,h_j,h_k,F)$ are independent. Indeed their evaluations realize all $2^d$ strict sign patterns if we allow negating a witness for this linear-algebra argument. The missing triple pattern is the negative of an allowed one. Any nonzero dependence forbids the sign choice matching all its nonzero coefficients.
* In the expansion of $e$ in this basis, the coefficients $\beta_i,\beta_j,\beta_k$ of the first three columns have exactly the signs in (2). Choose signs opposite all nonzero coefficients, including those on the anchors. Such a pattern would give $e\cdot c\le0$. If any of the first three coefficients vanished, at least two different triple patterns would be excluded. Thus all three are nonzero and their opposite signs give precisely the unique missing triple pattern.

In particular fewer than $d$ scores cannot suffice. Write
$$
 B_{ijk}=\det(h_i,h_j,h_k,F),\qquad [p_i p_j p_k]=\det(p_i,p_j,p_k).
$$
Cramer's rule gives
$$
 \operatorname{sgn}\frac{\det(e,h_j,h_k,F)}{B_{ijk}}
 =
 \operatorname{sgn}\frac{[L p_j p_k]}{[p_i p_j p_k]}. \tag{5}
$$
Consequently the sign ratio between $B_{ijk}$ and $[p_i p_j p_k]$ agrees for any two triples sharing a pair. Permuting a triple changes both signs by the same factor. Connectivity by single-index replacements proves that **all triple signs are recovered up to one global reversal**. In the quotient by the span of $F$, the $B_{ijk}$ give ordinary three-dimensional determinants up to a common nonzero factor. The sign argument only needs a table of nonzero alternating triple signs and a fixed sign attached to each ordered pair in the numerator on the right of (5). This will allow its use in the recognition problem even before we know whether the input table is realizable.

The argument also works for any connected list of triples under this adjacency. A list of $s$ prescribed triples can be made connected using at most $2s$ intermediate triples, by joining each to a fixed triple in at most three replacements. The extra signs come from the starting realization.

## 3. From short witnesses to small integer columns

Suppose every required sign pattern on the chosen list has a witnessing word of length at most $N$. Fix one such count vector per pattern. For each column $h$ separately retain the strict inequalities
$$
 \sigma c\cdot h>0
$$
in which it occurs. We can replace $h$ by an integer vector of sup norm at most $dN^{d-1}$ while retaining all these inequalities.

Indeed, reflect coordinate axes to put a solution in the nonnegative orthant. Impose nonnegativity and raise the right sides of the strict inequalities to one, using non-strict inequalities after rescaling the solution. Minimize the sum of coordinates and take a vertex in the compact minimizing face. Solve $d$ independent tight constraints there. Multiplication by the absolute determinant gives an integral feasible point, since this determinant is a nonzero integer. Each Cramer numerator expands along the replaced column of zeros and ones into at most $d$ determinants of size $d-1$, each bounded by $N^{d-1}$ by the row norm bound. Undo the reflections. Unused columns may be discarded.

Apply Section 2 to the integer columns with the very same count vectors. Each resulting $B_{ijk}$ is a nonzero integer on the selected triples, and
$$
 |B_{ijk}|\le d!\big(dN^{d-1}\big)^d. \tag{6}
$$
The integer columns need only preserve the witnessed signs. There is no requirement that they give new scores for the entire geometry.

## 4. The lower bound

Use the $m=8+4k$ points and $O(k)$ signs from [the repeated-squaring construction, Lemma 3](DEEP-TWO-SCORES.md#4-sparse-orientation-constraints-that-force-repeated-squaring). Its projective conclusion applies to any homogeneous realization of the prescribed signs up to global reversal. Specifically, taking $A,B,O$ as a basis and scaling coordinates so $D$ has coordinates $(1,1,1)$ gives
$$
 0<\frac{[P_k B O][A B D]}{[D B O][A B P_k]}<2^{-2^k}. \tag{7}
$$
The prescribed frame signs make all the column normalizations positive. In these coordinates the construction starts with $h_0<1/2$ and forces $0<x_{P_{j+1}}\le h_{j+1}<h_j^2$, giving (7). The formula is invariant under a common determinant factor.

Connect the prescribed triples as in Section 2. There are just $7\cdot 2^{d-3}$ root comparisons per triple. By (5) the quotient columns from Section 3 obey (7) with the brackets replaced by the corresponding $B$ determinants. The numerator has absolute value at least one, and (6) bounds each denominator factor. This proves (1). The label count is $1+2(m+d-3)$, as claimed. ∎

**Impossible outcomes.** The same lower bound holds if $-\infty$ is allowed as a score. Retain only coordinates finite at $z$, since any strict root win over a nonempty set uses only these. On each retained coordinate every leaf must be finite. Otherwise append that coordinate to sufficiently many copies of a word beating its opposite leaf. This beats both leaves and contradicts rule 1. The independence argument now requires at least $d$ retained coordinates.

## 5. Recognition from pairs and triples

**Theorem 2.** Fix $d\ge3$. Given a one-root geometry by its list of generating pairs and triples, deciding realizability by $d$ real primitive scores is $\exists\mathbb R$-complete. Hardness holds with closed singletons and a perfect matching as the list of generating pairs.

For membership, require for each leaf a nonnegative direction exposing it against all other labels. For each subset of at most $d$ leaves, encode the required root comparison. A strict win uses a nonnegative direction of sum one. Failure of a strict win means a convex combination of the leaf profiles dominates the root coordinatewise, by separation from the downward convex hull. Both conditions are existential polynomial constraints. They suffice for larger sets because strict winning regions are convex in the $(d-1)$-simplex and Helly's theorem applies. There are polynomially many conditions for fixed $d$.

For hardness use [simple planar order-type realizability, Schaefer, Cardinal and Miltzow, CG1](https://arxiv.org/pdf/2407.18006#page=51). Take its alternating nonzero triple sign table $\chi$ with at least three labels. Form the signs needed for Section 1 as if
$$
 L=p_1+\epsilon p_2+\epsilon^2p_3
$$
for a sufficiently small positive $\epsilon$. For each pair $j,k$, the sign of $[L p_j p_k]$ is the first nonzero entry in $\chi(1,j,k),\chi(2,j,k),\chi(3,j,k)$, with repeated indices contributing zero. This defines the signs in (2) by Cramer's rule using only the input. Output the pair and triple rules of Section 1. A realizable input yields the required scores.

There is one preliminary check. If the rules forbid the all-positive pattern on any triple, the input cannot be realized, since for affine columns the last coordinate functional is positive on every $p_i$ and on $L$. In this case output the fixed negative instance consisting of $d$ pairs and no triple rules. Every sign choice on these pairs would then be feasible by (4), forcing $d$ independent columns. Choosing signs opposite the coefficients of $e$ in that basis contradicts $e\cdot c>0$.

Conversely, in a realization of the output, (5) recovers $\chi$ up to global reversal in the quotient by the anchors. To obtain an affine chart, use the root wins for all positive point signs with every possible assignment of anchor signs. Among the corresponding vectors
$$
 (a_1\cdot c,\ldots,a_{d-3}\cdot c)
$$
the convex hull contains zero, since a strictly separating linear functional would fail in the orthant opposite its coefficients. For $d=3$ there are no anchor constraints. A convex combination of the count vectors therefore annihilates all anchors while evaluating positively on every $h_i$. This is a common positive functional on the quotient columns. Scale them onto its level-one plane and, if necessary, reverse the plane orientation. The resulting affine points realize $\chi$. This completes the reduction. ∎
