# Changing local rows before solving the pairing

[Pairing problem](pairing.md) · [Remaining comparison supports](patches.md) · [Quadratic obstruction](quotient.md#distinct-projected-sites-with-or-without-a-common-label)

Here are sufficient conditions for replacing the prescribed equations of the pairing problem. Their input is only a rational projection $P$ including constants, with labeled columns. Its sites need not be distinct as labels. There are two free coordinates. Let $J_1,\ldots,J_s$ be all maximal supports admitting a projected comparison on at least two labels, including single-site ones. Use
$$
R=\{a:a\text{ belongs to at least three }J_i\},\qquad
E_{ij}=(J_i\cap J_j)\setminus R.
$$
A label in just one support is private to it.

## Agreement only on labels seen at least three times

Choose a rational row $b_i$ on each $J_i$. It can differ from the original reading. For instance it may be a fresh coloring by zero and one. The first test concerns every $I\subseteq J_i$ of size at least two still admitting a comparison on $(P,b_i)$. Require
$$
\dim_{\mathbb Q}\ker((P,b_i)|_I)=1. \tag{1}
$$
Call such an $I$ a surviving support. Write $d_I$ for a nonzero generator of the kernel, extended by zero. Every coordinate in $I$ is nonzero. Indeed a positive probability vector on at least two labels has every coordinate strictly between zero and one, so its difference from the signed integer vector vanishes nowhere on $I$. This difference is a real multiple of $d_I$. Thus $I$ is a circuit of the augmented columns.

Form the rational linear solution space
$$
\mathcal V=\{(h_i):h_i=\lambda_i b_i+f_i P|_{J_i},\quad
h_i(a)=h_j(a)\text{ for }a\in R\cap J_i\cap J_j\}.
$$
Here the coefficients $\lambda_i,f_i$ are included as variables. Require every $\lambda_i$ to be nonzero somewhere on $\mathcal V$.

**Theorem.** A rational hollow lift exists if for every surviving support in $J_i$ either

* the generator $d_I$ has a nonzero entry at a private label, or
* for some $j\ne i$ the linear functional
$$
(h_k)\longmapsto\sum_{a\in E_{ij}}d_I(a)\big(h_j(a)-h_i(a)\big) \tag{2}
$$
is nonzero somewhere on $\mathcal V$.

The number of maximal supports is arbitrary. Neither localization of means nor independence of shared sites is needed.

### Proof

Choose a rational point of $\mathcal V$ keeping all the indicated nonzero linear functionals nonzero, by avoidance of a finite union of proper subspaces. Choose distinct parameters $t_i$. We will use $x+t_i y=h_i$ on $J_i$, so the new row and the projection recover $b_i$. At labels of $R$ take $x$ equal to the common value and $y=0$. At labels of $E_{ij}$ put
$$
y=\frac{h_j-h_i}{t_j-t_i},\qquad x=h_i-t_i y.
$$
At private labels leave $y$ free and take $x=h_i-t_i y$. Labels in no support can be given arbitrary heights.

Take the parameters and free entries as indeterminates. For each surviving support $I$ in $J_i$ we have $yd_I\ne0$ as a rational function. This follows from the private variable whenever applicable. Otherwise
$$
yd_I=\sum_{j\ne i}
\frac{\sum_{a\in E_{ij}}d_I(a)(h_j(a)-h_i(a))}{t_j-t_i}.
$$
Distinct terms cannot cancel a nonzero numerator, as one sees by multiplying by $t_j-t_i$ and setting $t_j=t_i$ with all other parameters independent. Thus rational specialization simultaneously keeps all these quantities nonzero and all $t_i$ distinct.

Any comparison on at least two labels now lies in some $J_i$ and survives $(P,b_i)$. On that exact support $I$, (1) and $yd_I\ne0$ give full column rank after appending $y$. Agreement of positive and signed weights would make them identical. A strictly positive integer vector on at least two labels cannot have sum one. This proves the theorem. $\square$

For binary $b_i$, only the two levels separately need to be tested, since an integer in the interval from zero to one is an endpoint. In particular each level having projected nullity at most one suffices for (1). If the primary readings come from an admissible lift, (1) holds whenever all [surviving kernels](patches.md#only-the-remaining-comparisons-impose-equations) are zero, since those kernels have codimension one in the displayed relation spaces.

### A sign test on binary levels

Suppose (1) holds and one can make the binary rows agree on $R$ using complements and independent permutations of the labels at each site in each support. Denote the resulting binary rows by $h_i$ and take these as the new $b_i$ as well. For each surviving support $I$ without private labels on a level of $h_i$, it suffices that for some $j\ne i$
$$
\{a\in I\cap E_{ij}:h_i(a)\ne h_j(a)\}
$$
be a nonempty proper subset of $I$. Indeed (2) at these rows is up to sign the sum of $d_I$ over this subset. Every nonempty proper subset has nonzero sum, since the corresponding sum of the positive weights lies strictly between zero and one and the signed sum is integral. This gives a finite test by sign choices and permutations even when the distinct sites of $R$ are dependent. It tests this particular choice of common binary values. Varying the affine corrections in $\mathcal V$ can still help when it fails.

### The remaining equations if a kernel is larger

The same formulas give a test beyond (1). For a surviving support prescribe a rational row $g_I$ such that $(P,b_i,g_I)|_I$ is rational hollow. For instance take the extra rational row on a child in the original admissible array when its primary reading is retained. Write $D_I=\ker((P,b_i)|_I)$ and choose $d_I\in D_I$ with $g_I d_I\ne0$. Impose $y d=0$ on a rational basis of $D_I\cap\ker g_I$. This works by rational linear equations on $\mathcal V$ if each such $d$ has zero private entries and one imposes (2) with $d$ in place of $d_I$ to vanish for every $j$. Require the earlier nonvanishing tests on the restricted solution space for every $\lambda_i$ and each $d_I$. Then $y|_{D_I}$ is a nonzero scalar multiple of $g_I|_{D_I}$, which is exactly the required recovery modulo the preceding rows. The specialization proof remains valid. This version is sufficient and may impose more equations than necessary.

## Exchanging pairs at the intersections

**Theorem.** Suppose the original algebraic array is admissible. Suppose every maximal active support $J_i$ has a binary primary reading $r_i$ with nonzero height part $\ell_i$, the directions $K\ell_i$ are distinct, and (1) holds with $r_i$ in place of $b_i$. Assume the following.

1. The distinct projected sites of $R$ are affinely independent. Each carries one or two labels. At a pair in $R$, every incident reading separates the pair.
2. For each $i\ne j$ the distinct sites in $J_i\cap J_j$ are affinely independent.

Then the whole array has a rational hollow lift, preserving its projection and populations. There is no restriction on the number of labels private to a support or on the number of supports.

**Proof.** At each paired site of $R$ fix an order on the labels. For each $i$ separately, permute their values in $r_i$ to zero then one in this order. Keep all other entries. These new rows $b_i$ preserve (1) within each support by the corresponding permutation of identical projected columns. At a singleton in $R$ set a target value of zero. By affine interpolation on the sites of $R\cap J_i$, we can add a projected row to $b_i$ to match all these targets and retain the indicated pair values. This gives a point of $\mathcal V$ with $\lambda_i=1$ for all $i$.

Take a surviving support $I$ in $J_i$ without private labels. It lies on a single binary level. Its generator $d=d_I$ has zero projected moment. It cannot be supported entirely on $R$, since its level uses at most one label per high-multiplicity intersection site and the sites are independent.

For each $j\ne i$ put
$$
p_{ij}=\sum_{a\in E_{ij}}d_aP_a,\qquad
V_i=\operatorname{span}_{\mathbb Q}\{P_a:a\in R\cap J_i\}.
$$
If some $p_{ij}$ is outside $V_i\cap V_j$, vary the corresponding $f_i$ or $f_j$ by a form vanishing on its own $V$ but nonzero on $p_{ij}$. The agreement equations are unchanged and (2) varies nontrivially.

Otherwise independence of the sites of $R$ says $V_i\cap V_j$ is spanned by the sites on both lists, since maximal supports include all labels over their sites. By assumption 2, the sites of $E_{ij}$ are independent modulo this space. Therefore $d$ sums to zero over each site of $E_{ij}$. This holds for every $j$. The remaining part on $R$ has zero projected moment, so vanishes. Because $I$ is a circuit on one level, $d$ is a multiple of a single within-site difference in some $E_{ij}$. Both original readings there were unchanged. The first is constant on this pair, so the second distinguishes it by independence of $\ell_i,\ell_j$ and distinctness of the original heights. Thus (2) is nonzero at the interpolated point with all multipliers one. Apply the theorem. $\square$

The second independence assumption can be weakened. It suffices that for each $i,j$ the span of the columns on $E_{ij}$ meet $V_i\cap V_j$ in zero. In the last case of the proof $p_{ij}=0$ for all $j$, so the circuit lies entirely in one $E_{ij}$. Both primary readings cannot kill it, since that would make both original height rows vanish on the generator. The positive and signed weights witnessing the surviving comparison would then agree on all original rational rows of that support.

### Allowing larger surviving kernels

Keep the binary readings and the first assumption of the preceding theorem, using the weaker transversality
$$
\operatorname{span}_{\mathbb Q}P_{E_{ij}}\cap V_i\cap V_j=0
$$
in place of its second assumption. The following replaces (1). In the original labels of $J_i$ take all surviving supports $I$ on $(P,r_i)$, and write
$$
D_I^*=\ker_{\mathbb Q}((P,r_i)|_I),\qquad
Z_i=\sum_I(\ker Y\cap D_I^*),\qquad
N_i=Z_i\cap\mathbb Q^{S_i},
$$
with $S_i$ the labels of $J_i$ shared with at least one other support. It suffices that
$$
P n_{ij}=0,\qquad Y n_{ij}=0
\quad(n\in N_i,\ j\ne i), \tag{3}
$$
where $n_{ij}$ denotes the restriction to $E_{ij}$ extended by zero. In particular the conclusion holds if $N_i=0$. The test can involve arbitrarily many privately supported equations.

**Proof.** Transport the columns of $Y$ and the spaces $D_I^*,Z_i,N_i$ by the same local permutations used for $b_i$. Write $Y^i$ for the resulting local matrix. The permutations fix the entries on all $E_{ij}$, so (3) still holds with $Y^i$ there. Work in $\mathcal V$ and use the formulas above for $x,y$ at shared labels. Require the scalar row $y$ to annihilate $Z_i$. This can be done by the private entries exactly when its prescribed values on $S_i$ annihilate $N_i$, by linear extension. They do, because $y=0$ on $R$, and on each $E_{ij}$ the two readings $h_i,h_j$ kill $n_{ij}$ by (3). The extension equations have constant rational coefficient matrices and can be solved over the rational function field, leaving the remaining private parameters free.

For each surviving $I$, take $d\in D_I^*$ with $Y^i d\ne0$. Such a $d$ exists and the kernel there has codimension one by the [child argument](patches.md#only-the-remaining-comparisons-impose-equations). We need $yd\ne0$. If $d$ is outside $Z_i+\mathbb Q^{S_i}$, the free parameters allow this. Otherwise represent $d$ modulo $Z_i$ by a vector $e$ supported on $S_i$. We may keep $e$ on the same binary level as $I$, since $Z_i$ is a direct sum of its two level parts. Thus $Pe=0$ and $Y^i e\ne0$.

Apply the moment argument above to $e$. If any moment $p_{ij}=P e_{ij}$ is outside $V_i\cap V_j$, varying an affine correction gives a nonzero functional (2) for $e$. Otherwise transversality implies $p_{ij}=0$ for every $j$. The remaining part on $R$ vanishes by independence and the binary level. Some $Y^i e_{ij}$ must therefore be nonzero. It is killed by $\ell_i$ since $e_{ij}$ lies on a single level and has zero moment. It is detected by $\ell_j$, since the original directions are distinct and the permutations did not change these labels. This gives a nonzero (2) for $e$ at the interpolated point with multipliers one. In both cases the rational function $yd=ye$ is nonzero.

All required specializations are now possible simultaneously. The new second row recovers the last gain on each surviving support because it kills the specified codimension-one kernel and is nonzero on the chosen generator. This proves the extension. $\square$

## Paying for the exceptional equations with at most three labels

Here is a size bound specific to projection dimension four with two free coordinates. It uses neither binary readings nor the independence assumptions above. Use the full rational projection. Ignore sites in no mixed-site comparison for now. Suppose the remaining labels have exactly four maximal supports $J_i$ admitting a mixed-site projected comparison, all of deficiency one. Choose primary readings $r_i$ with height parts $\ell_i$ in four distinct directions.

Write $M$ for the labels in at least two supports and $R$ for those in at least three. Use $Z_i$ from the preceding section, now for the given primary readings, without assuming they are binary. Suppose
$$
Z_i\cap\mathbb Q^M\ \subseteq\ \mathbb Q^R \qquad(1\le i\le4). \tag{4}
$$
In particular this holds if all surviving kernels are zero. Every label of each $J_i$ is used here, including in tests supported at just one of its sites.

**Theorem.** After deletion of at most three labels the remaining array admits a rational hollow lift. More precisely put
$$
\delta_i=\dim\ker_{\mathbb Q}P_R-\dim\ker_{\mathbb Q}P_{R\cap J_i}.
$$
It suffices to delete at most $\min_i\delta_i$ labels, and when descent with the original rows fails this minimum is at most three. In particular write $X$ for the sites belonging to no mixed-site comparison and $n(v)$ for their populations. The size is at most $L(6)$ whenever
$$
\sum_{v\in X}(4-n(v))\ \ge\ \min(3,\min_i\delta_i).
$$
One such singleton site suffices.

### Proof

The [common field condition](quotient.md#allowing-mandatory-child-kernels) applies with $C=R$ by (4). In detail, on each support use the kernel $H_i=\ker P_{J_i}\cap\ker r_i$ over $\mathbb Q$, imposing that the new height map carry $H_i$ into the assigned line and kill $Z_i$. Keep the primary reading nonzero modulo the projection by requiring some vector outside $H_i$ in $\ker P_{J_i}$ to go outside that line. For each surviving support also impose the nonzero test on a generator modulo its child kernel. These are open conditions met by the original heights. The [pairing lemma](pairing.md#a-partially-prescribed-pairing) or its proof gives sufficiency, since the primary row need only be recovered up to nonzero scaling modulo the projection.

If there is no rational realization, normalize the four lines and let $F=\mathbb Q(t)$ be their cross-ratio field of degree at least two. The common field condition implies that the height images of the projected relations on $R$ contain $\alpha F$ times each of the four normalized directions, for one nonzero $\alpha$. In particular
$$
\dim_{\mathbb Q}\ell_iY(\ker_{\mathbb Q}P_R)\ge2 \quad\text{for every }i. \tag{5}
$$
Indeed $\ell_i$ detects every other direction. This implication uses the original line covectors, transformed contragrediently in the normalized coordinates.

Fix $i$ and delete $\delta_i$ labels of $R\setminus J_i$ so that those retained outside $J_i$ in $R$ give a basis of the added column span over $\operatorname{col}P_{R\cap J_i}$. This is exactly the stated count by rank-nullity. On the remaining labels $R'$ every projected relation is now supported in $J_i$, so its evaluation under $\ell_iY$ is rational.

Use the four old lists $J_j$ restricted to the remaining labels and restrict their readings. Every remaining comparison is still covered by one of the lists. A primary row which has become dependent modulo the projection needs no nonzero test. Enforcing the old line containment on its kernel still keeps the original witness available. Every surviving support now needed was already tested before deletion, so its required kernel is among the original ones. In particular (4) persists, since the new shared and triple labels are the original ones minus the deleted labels. The common field argument is unchanged for these four lists. It uses their incidence and line constraints, without requiring new maximality. Thus failure would imply (5) with $R'$ in place of $R$, impossible. This proves the first deletion bound.

The bound by $\min_i\delta_i$ so far holds in any projection dimension. For the numerical estimate in dimension four assume the original branch failed. Put $T_i=\bigcap_{j\ne i}J_j$. By the [triple-intersection argument](quotient.md#triple-intersections-in-a-four-dimensional-base) these project to affine dimension at most one. The argument still applies to maximal mixed supports since an affine extension preserves the original mixed comparison. At most one $Y(\ker P_{T_i})$ can span the height plane over $K$. Otherwise the three covectors on either triple are rational in the frame of the two common covectors, so all four directions are simultaneously rationalizable. On each of the other triples the total lifted affine dimension is therefore at most two, giving $|T_i|\le4$ by the dimension-two admissibility bound. Since $R\setminus J_i\subseteq T_i$, either $\delta_i=0$ or at most four columns are being added and they increase the rank by at least one. Indeed every label outside $J_i$ is outside the affine span of its projected support by maximality. This gives $\delta_i\le3$ on each of these triples.

Finally every site of $X$ can independently be filled to a square. A projected comparison involving such a site and any other site after filling would already have existed before, by aggregation of coefficients at each site. This gains the displayed sum, proving the size assertion. $\square$

The same bookkeeping can use sites freed by a particular deletion. Recompute all mixed-site comparisons after the deletion. If the sites now involved in none of them have total unused capacity at least the deletion cost, fill those sites instead. A deleted site with no labels left cannot be counted this way, since reintroducing it can restore a comparison.

### Further capacity at private labels

One can also recover the loss **inside** the four supports. Here is a sufficient test using the original rows restricted to the retained labels. Set aside all sites already counted as outside mixed comparisons. Among the remaining labels count each label private to a single list $J_i$ that lies in no surviving comparison on $(P,r_i)$ of size at least two. Each such label can be doubled, earning one additional slot. Use this count in addition to the unused capacity above.

Indeed the rational lift realizes $r_i$ up to a projected correction. Keep its value fixed at both copies and move the second copy by any nonzero rational vector in the kernel of its height covector. This is possible even if the reading has become dependent on the projection, when one may simply use a projected row. For a putative comparison involving a new copy, identify both copies with the old label, summing coefficients. A comparison on several old sites is still contained in the unique incident list. A comparison at the same site is also contained in that list since every list contains all the labels over its sites. Thus if at least two old labels occur, their aggregated weights contradict the choice of label on $(P,r_i)$. If just one occurs its two copies are hollow. This proves the simultaneous doubling assertion.

At a private site with no surviving **mixed-site** comparison there is a second option. Keep two distinct primary values from that site, when available, and replace its entire fiber by two labels at each of those values. The primary height covector must be nonzero since two values differ at one projected site. Each pair is taken with distinct transverse coordinates, so the resulting four labels are hollow. Indeed a positive mean of two distinct readings can equal a signed integer affine combination of those readings only at an endpoint. A mixed comparison would aggregate to an old mixed comparison on the augmented rows, by using one old representative per retained value. Thus such a private site can gain $4-n(v)$ in place of the doubling count there, where $n(v)$ is its population after the deletion.

One can also delete some further private labels after rationalizing, if doing so frees more other labels. For a set $D$ of private labels and a disjoint set $A$ of private labels, suppose every original surviving support containing a label of $A$ meets $D$ or the initial deletion. Deleting $D$ and doubling the labels of $A$ gains $|A|-|D|$ towards the initial cost. Use the same proof by aggregation. The condition is a finite incidence test using the original projected rows and primary readings alone.

## Checks on both irrational examples

In the [twelve-label example](rigid.md#construction), the labels of $R$ are four pairs at independent sites. Every pairwise intersection uses two independent sites and every primary reading separates its incident pairs. After exchanging values let every pair read zero then one. The only possible surviving support in a facet must involve its private center, and the nullity on its level is one, so (1) suffices. The same argument applies to the [extension to dimension six](rigid.md#the-same-obstruction-in-every-dimension-from-five-onward), including the common singleton. This exchange changes the signs that forced $a^2=-3$.

In the [thirteen distinct sites](quotient.md#a-six-dimensional-obstruction-with-no-repeated-projected-sites), set all $b_i(p_j)$ and $b_i(c_i)$ to zero wherever defined, and all $b_i(q_j)$ to one. They already agree on $R$. In a facet the upper projections are independent and the lower projections are four independent vertices and one private center. The only possible surviving comparison again needs that private center and has nullity one. Thus the first theorem applies directly. The replacement changes readings at genuinely different projected sites, bypassing the quadratic $a^2+2a+10=0$ there.

These are replacements on the full examples. There is also a way to recover their sizes by deletion and doubling. Both have $\min_i\delta_i=1$ but neither has an unused site outside the maximal supports. Delete the label reading zero on the second ray in the first support, namely the zero member of the second pair in the first example and $p_2$ in the second example. In either case the remaining label on that ray projects outside the second support, giving the required rank increment for the deletion proof with $i=2$. In the first support the old zero level now projects independently, since its private center is the only remaining label there with nonzero second projected coordinate. Hence that center can be doubled, recovering the one deleted label. Neither example approaches the size needed for a counterexample to stabilization.
