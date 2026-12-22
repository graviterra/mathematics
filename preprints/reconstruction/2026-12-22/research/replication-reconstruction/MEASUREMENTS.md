# How many entries certify the entire basis?

**Graviterra** · Independent composition

[Guide](CONVEXITY.md) · [Short certificates for one point](CERTIFICATES.md) · [Decoding a given prefix](DECODER.md) · [Facets and vertices](BOUNDS.md)

Let $A=\{a_1,\dots,a_k\}\subset\mathbb R^d$ be its own irredundant basis. A panel $E$ contains nonzero nonnegative integer count vectors. One entry of the panel gives the number $H(p)=\max_{a\in A}p\cdot a$. Say the panel determines $A$ at capacity $m\ge k$ if every nonempty list of at most $m$ profiles matching these numbers has irredundant basis $A$. We seek **certificates**. Directions may be selected using the reference family. A procedure starting without that knowledge can need additional measurements to locate them.

For $d\ge2$ the following bounds separate two cases. Let $P=\operatorname{conv}(A)-\mathbb R_{\ge0}^d$, and let $f$ be its number of facets.

| Allowed size | Number of entries sufficient, with no restriction on word length | Necessity |
|---|---|---|
| $m=k$ | $kd$ | Exact for every basis with no ties on any nonzero count vector |
| $m\ge k+1$, all facet rays rational | $f+k$ | Exact for every such basis |
| $m\ge k+1$, some irrational facet ray | No finite number suffices | A new point can always be added |

For any fixed basis the [simultaneous certificate theorem](SIMULTANEOUS.md) gives the exact saving from all measurable ties, extending Section 3. With any spare capacity the [facet bounds](FACET-COUNTS.md) give the sharp minimum and maximum over bases with a finite certificate.

The last two rows also hold with no capacity bound on finite competitors. For $d=1$ there is one vertex and a single measurement suffices.

## 1. The triangular construction with no spare profile

**Theorem.** Every irredundant $k$-profile list has a determining panel of $kd$ words at capacity $k$. All $kd$ words can have strict winners in the original list.

Use rational frequencies in the open simplex $\Delta=\{p>0:\sum_j p_j=1\}$. Denominators can be cleared independently since the score is positively homogeneous. For each $a_i$ choose a rational frequency $p_i$ on which $a_i$ wins strictly. Such a choice exists by the open strict inequalities, after moving into the open simplex. Order the frequencies by increasing value of a rational linear functional $\ell$ taking distinct values on them.

For each $i$ we construct a group $E_i$ of $d$ independent rational frequencies. It includes $p_i$, its members all expose $a_i$ strictly, and it has the following property,
$$
 \boxed{p_h-p_i\text{ and }q-p_i\text{ lie in }
 \operatorname{cone}\{u-p_i:u\in E_i\}\quad
       (h>i,\ q\in E_h).} \tag{1}
$$

To see this, work in the $(d-1)$-dimensional space $U$ of differences of frequencies. All $p_h-p_i$ with $h>i$ have positive $\ell$. Their rescalings to $\ell=1$ form a finite set in a rational affine space of dimension $d-2$. Take a rational simplex in that space containing the set in its relative interior. In rational affine coordinates a large simplex defined by $x_j\ge-M$ and $\sum_j x_j\le M$ works. Its $d-1$ vertices $u_{ij}$ form a basis of $U$, and every later difference is a strictly positive combination of them. For the last group use any rational basis of $U$.

Put $E_i=\{p_i\}\cup\{p_i+\varepsilon u_{ij}:1\le j<d\}$. All the base points and direction bases have already been chosen. A single sufficiently small rational $\varepsilon>0$ keeps all new points positive and strictly winning. It also preserves the finitely many interior inclusions of later points in the earlier cones. This proves (1). The differences span $U$ and $p_i\notin U$, so each group has rank $d$.

**Why the observations compel this answer.** If a competing profile $x$ maximizes at $p_i$, then
$$
 (x-a_i)\cdot p_i=0,\qquad
 (x-a_i)\cdot(u-p_i)\le0\quad(u\in E_i).
$$
By (1), on every later group $E_h$ it satisfies $x\cdot q\le a_i\cdot q<H(q)$. Thus no profile can maximize at two different base points. The $k$ base points consume all $k$ slots, one distinct maximizer $x_i$ each.

Only $x_k$ can attain any maximum in $E_k$. Those $d$ independent equations force $x_k=a_k$. Continue backwards. Earlier maximizers are excluded by (1), and later ones are now known and lose strictly throughout $E_i$. Hence $x_i=a_i$ for every $i$. ∎

A verifier can solve the $k$ linear systems first, check all strict inequalities between the proposed groups, and verify (1) by nonnegative linear combinations. The proof uses only the reported numbers and the direction groups. Clearing denominators does not give a uniform bound on word length.

**Lower bound.** If no word has a tie between different basis members, each observed maximum belongs to one group. The directions won by any $a_i$ must span $\mathbb R^d$. Otherwise a small displacement perpendicular to their span preserves all of its wins and every other strict loss on the finite panel, while removing an indispensable profile. Thus at least $kd$ entries are required.

Such families exist for all $d\ge2$ and $k\ge1$. Take distinct rationals $s_i\in(0,1)$ and on the simplex use the affine scores
$$
 2s_i p_1-s_i^2+\delta i\sqrt2.
$$
These are additive profiles after multiplying the constant by $\sum_j p_j$. At $\delta=0$ each $i$ wins strictly at $p_1=s_i$ by the squared distance identity. For a sufficiently small positive rational $\delta$ all these strict wins persist. Distinct scores cannot agree at a rational frequency. This proves sharpness.

## 2. A spare profile forces a facet test

Suppose $m\ge k+1$. Define $s=\min(d,m-k+1)$. The following is an exact criterion for a finite panel, even if the coordinate directions are absent.

1. Every facet of $P$ must have its outward normal ray represented in $E$.
2. For every $a\in A$ and every $s$-element set $J$ of coordinates there must be a word in $E$ uniquely won by $a$ among $A$ whose support contains $J$.

For the first condition, any point outside $P$ obeying all the observed inequalities can be added in one unused slot. The intersection of those inequalities must therefore be $P$. The [facet argument](BOUNDS.md#2-exact-copy-count-from-the-facets-and-vertices) gives the condition and its converse. For the second, if a set $J$ is missed, replace $a$ by $a-e_j$ for $j\in J$. Each observed strict win omits at least one selected coordinate, so a replacement attains it. Conversely, when both conditions hold, the [disjoint pools proof](DECODER.md#2-one-extra-possible-profile-changes-the-answer) applies verbatim to the chosen measurements. A missing $a$ could have at most $m-k+1$ substitutes attaining its exclusive wins, each deficient in some coordinate. A word simultaneously using all selected deficient coordinates rules out the substitution.

As $s\ge2$, no facet measurement helps with condition 2. Indeed, the exposed face for a unique winner $a$ is exactly
$$
 a-\operatorname{cone}\{e_j:c_j=0\}.
$$
Its dimension is $d-|\operatorname{supp}c|$, at most $d-2$ for a qualifying word. Thus every vertex needs at least one further measurement. One full-support strict win per vertex suffices. This proves the exact minimum $f+k$ for rational normal rays and impossibility otherwise.

**Exact optimum under a word budget.** Require the words to lie in a finite pool $D$, for example all words through $N$. If a facet ray is missing, set the optimum to infinity. Otherwise for each $a$ form the family of supports of words in $D$ that it wins strictly. Let $t_a$ be the fewest such supports whose contained $s$-subsets cover all $\binom ds$ choices, with value infinity when impossible. Then
$$
 \boxed{\min |E|=f+\sum_{a\in A}t_a.}
$$
The separate covers cannot share a word, since each uses a unique winner. None shares a word with a facet. Conversely their union with the facet tests always suffices. For unbounded capacity set $s=d$.

## 3. An exact formula for two profiles

For two indispensable profiles $a,b$, put
$$
 r=\dim_{\mathbb R}\operatorname{span}
 \{p\in\mathbb Z^d_{\ge0}:p\cdot(a-b)=0\}.
$$
This includes only ties that can actually be measured. Always $r\le d-1$. At capacity two, **the exact minimum number of entries** is
$$
 \boxed{\min(2d,\,2d-r+2).}
$$

For sufficiency the first option is Section 1. For the second, select $r$ independent ties. For each member separately complete these rows to a basis by $d-r$ strict wins for that member. This is possible since its winning cone has nonempty interior. Include one further word per member, the sum of all $d$ rows in its basis. Its maximum equals the sum of the individual maxima. By [the certificate test](CERTIFICATES.md#3-reading-the-numbers) the profile is forced. The two groups share all $r$ ties. This second construction forces both members even among arbitrarily large lists, though it need not rule out additional members.

For necessity take any determining panel and let the observed ties have rank $u$. If $u=0$, each profile needs $d$ independent strict wins. If $u>0$, each profile needs at least $d-u+1$ strict wins. Indeed, the strict wins and ties must have joint rank $d$ or a perpendicular perturbation is possible. If there are just $d-u$ strict wins, their span and the span of the ties are complementary. Choose a displacement pairing to zero with the strict wins and to $-\sum_j p_j$ with every tie $p$. This is a well-defined linear prescription on the complementary subspaces, hence represented by a vector. Move just this profile a small positive amount along it. The other profile still attains every tie, every strict comparison persists, and the full basis changes. This contradicts determination. Consequently the number of entries is at least $u+2(d-u+1)\ge2d-r+2$ when a tie is used. ∎

The number $r$ has a visible effect even among rational score tables. When $a-b$ is proportional to a rational vector with both signs, there is a strictly positive rational tie and its neighboring rational ties span the separating hyperplane. Then $r=d-1$, and for $d\ge4$ the optimum drops from the worst-case $2d$ to $d+3$.

## 4. Three counts for a single basis

For $A=\{(1,0),(0,\alpha)\}$, $\alpha>0$, capacity two permits four measurements. For instance choose the two axes and one additional rational frequency sufficiently close to each axis. The two close frequencies can be chosen as interior points between the axes, one on either side of the switch. The preceding argument in dimension two applies. For irrational $\alpha$ four are necessary.

With capacity at least three, irrational $\alpha$ rules out every finite panel. For rational $\alpha$ the downward hull has three facets, so exactly five measurements suffice and are necessary. The third facet measurement must use the switch frequency itself. Its primitive word can be arbitrarily long even though the number of measurements is fixed.

The length of the experiment, the number of maxima retained, and the size of a list that can still match them are distinct quantities.
