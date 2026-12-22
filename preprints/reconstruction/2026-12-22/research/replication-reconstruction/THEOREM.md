# Which closures arise from independent composition?

**Graviterra** · Independent composition

[Initial question and examples](README.md) · [Finite certificates](CERTIFICATES.md) · [Bounded-size decoder](DECODER.md) · [Copy bounds](BOUNDS.md) · [Realization on arbitrary sets](REALIZATION.md) · [Infinite generators](INFINITE.md) · [Spectral criterion](SPECTRA.md) · [Limits on the tests](CHANNELS.md)

**For a finite universe, the answer for one composable system of maximum scores is exactly the convex geometries.** Equivalently, these are the closure operations with empty set closed for which each closed set has a unique minimal generating set. Both the aggregation rule and the ability to combine different tests matter.

This result separates three questions. What is the closure? Which members of a generating family are indispensable? How many copies determine the answer? The third depends on the costs of the tests. The closure by itself cannot supply those costs.

## 1. What independent composition means here

Let $X$ be the possible alternatives. A test $t$ has positive integer cost $|t|$ and each $x\in X$ has a score $s_t(x)\in\mathbb R\cup\{-\infty\}$. Assume any two tests can be run on separate groups of copies of the **same** alternative, yielding a test $tu$ with
$$
 |tu|=|t|+|u|,\qquad s_{tu}(x)=s_t(x)+s_u(x).
$$
An impossible outcome scores $-\infty$, which absorbs addition. There may also be tests that are not products of cheaper ones. We observe
$$
 H_A(t)=\sup_{a\in A}s_t(a),\qquad
 C(A)=\{x:s_t(x)\le H_A(t)\text{ for every }t\}.
$$
Use $\sup\varnothing=-\infty$. For nonempty finite $A$ the supremum is a maximum. Identify alternatives with identical score profiles. With the displayed convention, the alternatives impossible on every test form $C(\varnothing)$. Remove that fixed bottom to give the empty set closure $\varnothing$, or explicitly record nonemptiness by adjoining a constant zero test. The finite classification uses the empty-set-closed convention. Assume there is at least one test.

For each $N$ write $C_N$ for the same test using only $|t|\le N$. Each $C_N$ and $C$ is a closure operator. Indeed each is extensive and monotone, and adjoining all hidden candidates leaves the corresponding scores unchanged. In particular
$$
 H_A=H_B\quad\Longleftrightarrow\quad C(A)=C(B).
$$
A prefix need not itself be closed under concatenating tests. This explains why it can have quite different properties from the limit.

**Examples.** For subspaces take every multilinear form $t$ and give $A$ score zero when the form is nonzero on $A^{\otimes |t|}$ and $-\infty$ otherwise. Knowing these scores for a family determines the annihilator of the tensor sum, hence the sum. For a filtration take the highest level at which the form is nonzero. For laws on a finite alphabet take log probabilities of words. These experiments satisfy exactly the rule above. A test always scoring zero can record nonemptiness when relevant. With infinitely many flags the actual cuts can also record whether the supremum is attained. [Infinite generators](INFINITE.md) treats this distinction.

The hypotheses do real work. Separate tests at different primes need not be available as a single experiment. Mixture moments average over the shared choice. Their ranges can obey the rule above while the moments themselves retain more information. See [channels](CHANNELS.md) and [projector laws](LAWS.md).

### Why subspaces give a simpler answer

For scores in $\{0,-\infty\}$ let $U_t$ be the alternatives passing test $t$. Concatenation gives $U_{tu}=U_t\cap U_u$. With the everywhere-impossible alternatives removed these sets form a basis for a topology. A candidate is hidden exactly when every basic neighborhood meets $A$. Thus the possible closures for pass/fail **conjunctions** are precisely the topological closures. Conversely one can test membership in each open set and concatenate by intersection. Distinguishable profiles correspond to the $T_0$ condition.

For finite $A$ its topological closure is the union of its singleton closures. In the subspace case the singleton closures are the principal down-sets because linear forms detect noncontainment. The tensor proof makes the topology argument quantitative, using one linear witness per maximal member. This explains the simpler answer in the original question.

## 2. The finite classification

**Theorem.** For a closure operator $C$ on a finite set $X$ with $C(\varnothing)=\varnothing$, these statements are equivalent.

1. It is realized by the independent tests of Section 1, with distinct score profiles.
2. It satisfies **anti-exchange**. For $x,y\notin C(A)$,
$$
 x\in C(A\cup\{y\}),\quad y\in C(A\cup\{x\})
 \quad\Longrightarrow\quad x=y.
$$
3. Every closed set has a unique inclusion-minimal generating set.
4. It is realized by finite flags split in one basis, with integral weights, over any chosen field. Degree one already gives the limiting closure in this realization.

A finite closure space satisfying condition 2 and the empty-set convention is called a convex geometry. These are established objects. The order representation used below is the [Edelman–Jamison theorem as stated by Richter and Rogers](https://arxiv.org/pdf/1502.01941#page=3). [Their Theorem 3](https://arxiv.org/pdf/1502.01941#page=4) already proves the needed equality of the order closure and the extended convex hull on the exponential embedding. Negating their coordinates gives the maximum-score version. See the [prior work audit](PRIORITY.md). The equivalence with unique generation is classical, see [Kempner and Levit, Theorem 3.6 and the discussion before it](https://arxiv.org/pdf/1607.02785#page=7). We give the arguments here to specify exactly where composition enters.

### Why replication forces anti-exchange

Suppose $x,y$ each become hidden when the other is added to $A$, but neither is hidden by $A$. Thus $A\cup\{x\}$ and $A\cup\{y\}$ have identical observations. Choose $t$ exposing $x$ over $A$. Both candidates must have the same finite score $b>H_A(t)$ there.

For any other test $u$, run $k$ copies of $t$ followed by $u$. Each candidate's score is $kb+s_u(\cdot)$. The old family scores at most
$$
 k H_A(t)+H_A(u).
$$
For large $k$, this is strictly smaller than every finite candidate score. If one candidate is impossible on $u$ and the other is possible, the observations differ. If both are possible they have to agree on $u$. If both are impossible they already agree. Thus all scores agree, forcing $x=y$.

This argument only needs each old test supremum to be bounded above. In particular it works on every finite reference family in an arbitrary universe. The ability to append an arbitrary probe after amplifying a strict win is the key.

### Which generators survive?

For closed $D$ define
$$
 E(D)=\{x\in D:x\notin C(D\setminus\{x\})\}.
$$
These are the extreme points. Every generating set for $D$ must contain them. In any finite anti-exchange closure a cover of closed sets $B\subsetneq D$ differs by one point. Indeed, for any $x$ in the difference, $C(B\cup\{x\})=D$ by the absence of an intermediate closed set. Two distinct such points violate anti-exchange.

If $C(E(D))$ were proper in $D$, take a maximal proper closed subset of $D$ containing it. That subset omits one point, which would be extreme, a contradiction. Hence $E(D)$ generates $D$ and is the unique minimal generator. Conversely, if the two augmented sets in anti-exchange generate the same closed set, their unique minimal generator lies in both, by finiteness. For distinct $x,y$ this puts it in $A$, a contradiction.

### Constructing the experiment from the closure

List the maximal chains of closed sets from $\varnothing$ to $X$. Each is a total ordering of the points by the cover argument. Every closed set is a prefix in at least one such order. For each order $j$ use one primitive test with score
$$
 f_j(x)=M^{\operatorname{rank}_j(x)},\qquad M>|X|\text{ an integer}.
$$
Use all words of these tests with scores added. If $x\notin C(A)$, pick an order with prefix $C(A)$. That single test separates $x$. If $x\in C(A)\setminus A$, in each order some member of $A$ is strictly later than $x$, since the prefix ending at the last member of $A$ is closed. Thus
$$
 f_j(x)\le |A|^{-1}\sum_{a\in A}f_j(a)
$$
simultaneously for all $j$. The same inequality holds for every word, so $x$ stays hidden. This proves the representation using only the prescribed scores and their sums. To implement it by flags give basis vector $e_j$ weight $f_j(x)$ in the flag of $x$. Each word is then present up to exactly the required total weight. Alternatively normalize each primitive success probability to $\exp(f_j(x)-\max_z f_j(z))$, run independent binary trials, and observe the largest probability of **all successes**. The specified success event matters.

## 3. What can we recover from the observations alone?

Allow an arbitrary universe of distinguishable alternatives and a **finite** generating family $A$. Then
$$
 B(A)=\{a\in A:\exists t,\ s_t(a)>H_{A\setminus\{a\}}(t)\}
$$
is the unique irredundant finite generator, even in comparison with other finite generators using points outside $A$. Apply the finite theorem on the union of any two proposed finite lists. The restricted closure is just intersection of the original closure with that union. Each retained member wins some test strictly, and the rest may all be deleted together.

In particular, $H_A=H_{A'}$ for finite lists exactly when $B(A)=B(A')$. Every finite generator lies between $B(A)$ and $C(A)$ and every finite intermediate set generates. Recovery of the **entire original set** among all finite sets therefore holds precisely when $B(A)=A=C(A)$. Under a promise of irredundancy alone the unique answer is $B(A)$. Multiplicities never affect a maximum.

**An intrinsic decoder.** A strict winner can be read from the score table without the original list. For every test $t$ with $H_A(t)$ finite, form the function of $u$
$$
 D_t(u)=\lim_{k\to\infty}\big[H_A(t^ku)-kH_A(t)\big].
$$
Since the list is finite, the limit is the maximum of $s_u$ over the winners at $t$. All nonwinners eventually drop out, including in the extended-real limit when every winner fails $u$. If $t$ has a unique winner, $D_t$ is its whole profile.

Moreover, the **additive** functions among these $D_t$ are exactly the profiles of $B(A)$. Indeed compute with the irredundant list, which gives the same table. If $D_t$ is additive, the sets of winners within its face for any finite list of probes have a common member. When the maxima are finite, a maximizer of the concatenation must attain every individual maximum. Probes on which the entire face fails impose no constraint. Since the face is finite, a single member attains every maximum on it. Every other member of the face is dominated by that member and would be redundant. Conversely each irredundant member wins some $t$ uniquely and yields its additive profile. This is an exact formula, with no claim of computational efficiency.

## 4. Infinite competitors and the limits of the classification

For **arbitrary generators** of a closed set $D$, the intersection of all of them is exactly $E(D)$. A point lies in that intersection precisely if removing it from $D$ makes some score drop strictly, including the possibility that the remaining supremum is approached without attainment. Thus a **least** generator exists if and only if $C(E(D))=D$. This criterion requires no finiteness. For example, on $[0,1]$ with scores $s_n(x)=nx$ the singleton $\{1\}$ and $[0,1)$ have identical suprema. The former is the unique irredundant finite generator, yet the closed interval has no least generator against all competitors.

The finite classification has two other limits.

* On an infinite universe anti-exchange alone need not give a real score representation. [The cone theorem](REALIZATION.md) gives an exact representation criterion for possibly infinite sets with each test bounded above, and an obstruction.
* Independent replication without the stated observation rule imposes no such finite classification. In fact **every** finite closure $c$ can be implemented if a fixed compression is allowed. Use basis vectors $e_F$ indexed by the closed sets $F$. Assign $x$ the span of the $e_F$ with $x\notin F$. Containment in the sum for $A$ means exactly that every closed set containing $A$ contains $x$. At each degree compress by the associative product $e_F e_G=\mathbf1_{F=G}e_F$. Each power then has the same image as the original subspace. This preserves arbitrary $c$ and discards the mixed probes on which anti-exchange depends.

## 5. What the finite tests can decide

For an individual profile, [short certificates](CERTIFICATES.md) suffice. For a whole list, [the measurement theorem](MEASUREMENTS.md) counts the required entries and [the bounded-size decoder](DECODER.md) treats a capacity promise. [Copy bounds](BOUNDS.md) gives the exact criterion for prefixes to determine the full observation. In the model of a finite list of real primitive scores and their words it reduces, for unrestricted competing points, to the arithmetic of supporting hyperplanes. In particular a fixed pair $(1,0),(0,\sqrt2)$ has a unique finite basis but admits no finite cutoff against all real candidates. The example needs only two primitive tests.

[The spectral theorem](SPECTRA.md) classifies exact recovery on whole classes of filtrations with every orientation allowed. In that setting one can obtain all three regimes even after requiring that every finite family be uniquely identifiable at infinite order.

The [Lean replay](lean/README.md) covers the finite classification, least bases and reconstruction of strict winners in the multiplicative score model. The flag interpretation, decoder by limits and infinite extensions are written arguments. [Finite checks](CHECKS.md#closure-classification-and-copy-costs) cover four-point closures and plane slopes. The earlier [two-factor Lean verification](CHECKS.md#earlier-formal-work) has a different scope. No assertion of priority or realization by the full Gaussian axioms is made.
