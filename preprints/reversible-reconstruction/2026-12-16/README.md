# Universal reconstruction of finite systems of reversible moves

**TetraStereo research manuscript · 16 December 2026**

[**Read the 15-page PDF**](universal-reconstruction.pdf) · [Download the source archive](https://github.com/graviterra/mathematics/raw/main/preprints/reversible-reconstruction/2026-12-16/reproduction.zip) · [Check the proofs](verification.md) · [Typesetting source](typesetting/universal-reconstruction.tex)

**For mathematicians** the [reconstruction theorem](#2-the-reconstruction-theorem) leads to an [exact polynomial optimum](#52-the-optimal-degree-five-polynomial-on-reciprocal-integers) and a [stronger bound from subgroup parity](#53-a-group-constraint-beyond-the-polynomial-optimum). **For chemists** the [ring example](#9-application-to-finite-ring-constraints) explains why every path must close from one common state. The model assumes a supplied set of local states and allowed transitions.

This research draft has not undergone external peer review. To cite a result, identify the title, date, section or theorem, repository revision and [file checksum](SHA256SUMS).

## Abstract

An observer can ask how many states return to themselves under a given sequence of named moves. A move may be unavailable, and the observer sees no state labels. We show that counting returns for several sequences **from the same start** determines the entire system up to one relabeling. For $n$ states, it suffices to use words shorter than $2n^2$ and $O(\log n/\log\log n)$ words per test. At degree five we solve the associated polynomial optimization problem exactly. A parity constraint on subgroup fixed counts raises the five-word guarantee from 4,298 to 8,597 states.

The proof uses the inverse of a path to detect failures. A single preliminary walk then isolates the part of the system where a chosen family of paths acts by permutations. Averaging simultaneous return counts on this part reveals moments of reciprocal orbit sizes. A difference of one fixed point would require at least 84 additional states in two-element orbits on the other side. Such an orbit supplies the subgroup that rules out the discrepancy. Blocked transitions cost no extra simultaneous tests at any positive arity. The counts can even be encoded on labelled ring networks of maximum degree three. We give a separate logarithmic bound that preserves the actual set of successful starts, and explain the distinction through a problem of ring closure.

## 1. What the observer sees

A reversible system $X$ consists of a finite state set and one partial bijection for each name in an alphabet $A$. For each name $a$ the observer can also use $a^{-1}$, its inverse on its image. Read words left to right. Write $xw$ for the endpoint of the word $w$ starting at $x$. A single unavailable step makes the whole walk undefined. The empty word acts identically. The inverse word reverses the letters and inverts each one.

For a list $W=(w_1,\ldots,w_m)$ let

$$
F_X(W)=\{x\in X : xw_i \text{ is defined and equals }x
                      \text{ for every }i\},
\qquad C_X(W)=|F_X(W)|.
$$

The observer receives only $C_X(W)$. Its **arity** is $m$. The empty list reports $|X|$. Each word is tried from the same initial state, with a fresh start for each trial. A state that succeeds on the first word cannot be substituted for another that succeeds on the second.

An isomorphism $u:X\to Y$ is a bijection such that $u(xa)=u(x)a$ for every move, with the two sides defined together. It has to preserve the given names. A machine that separately relabels the states for each word can conceal a genuine difference.

<!-- page -->

## 2. The reconstruction theorem

Let $T_0(z)=1$, $T_1(z)=z$ and $T_{r+1}(z)=2zT_r(z)-T_{r-1}(z)$ for $r\ge1$. For nonnegative integers $b,r$ set

$$
 B(b,r)=b!\,\frac{1+T_r(2b+3)}{2}.
$$

**Theorem 1.** Let $X$ and $Y$ have $n\ge1$ states each and the same alphabet. Let $k\ge1$. Assume $n<2^{k+1}$, or $n<B(b,r)$ for some $b+r=k$, or $k=5$ and $n\le8{,}597$. Then the following are equivalent.

1. A single isomorphism identifies the two systems.
2. For every list of at most $k$ words, each of length strictly less than $2n^2$, one has $C_X(W)=C_Y(W)$.

The alphabet can be infinite. When it is finite, the indicated family of tests is finite. The theorem limits how many walks must share a start and how long each walk can be. The total number of possible tests can still be large.

| Arity $k$ | $b$ | $r$ | $B(b,r)$ | States covered by this choice |
|---:|---:|---:|---:|---:|
| 2 | 0 | 2 | 9 | 8 |
| 3 | 0 | 3 | 50 | 49 |
| 4 | 0 | 4 | 289 | 288 |
| 5 | 1 | 4 | 2,401 | 2,400 |
| 6 | 1 | 5 | 23,763 | 23,762 |
| 7 | 2 | 5 | 262,088 | 262,087 |
| 8 | 2 | 6 | 3,650,402 | 3,650,401 |
| 9 | 2 | 7 | 50,843,528 | 50,843,527 |
| 10 | 3 | 7 | 898,611,870 | 898,611,869 |

Each row uses the largest $B$ obtained by evaluating the recurrence at $b=0,\ldots,k$. Sections 5.2 and 5.3 improve the five-word guarantee to 4,298 and then 8,597 states. The first inequality in Theorem 1 already covers three states with one word.

Setting $r=0$ gives $B(k,0)=k!$. In particular, $k=O(\log n/\log\log n)$ suffices as $n$ grows. To see this without any asymptotic expansion, take $k=\lceil4\log n/\log\log n\rceil$. The last half of the factors in $k!$ contribute at least $(k/2)^{k/2}$, which exceeds $n$ for all sufficiently large $n$.

We first remove the length restriction, then recover counts for lists of arbitrary size. Finally we recover the state space and all the transitions. The reverse implication follows immediately by applying an isomorphism to every start.

<!-- page -->

## 3. Short words span every comparison

**Lemma 2.** For any fixed $k$, equality of the counts in Theorem 1 implies equality through arity $k$ without a length bound.

**Proof.** Index rows by starting states and columns by endpoints. Let $M_X(w)$ be the zero-one matrix of $w$, with a zero row for a failed walk. Then $M_X(vw)=M_X(v)M_X(w)$. Use the pair

$$
 Z(w)=(M_X(w),M_Y(w))\in
 \mathbb Q^{n\times n}\oplus\mathbb Q^{n\times n}.
$$

The span of the pairs for words of length at most $d$ has dimension at most $2n^2$ and starts at dimension one when $d=0$. If this span ever stops growing for one step, prepending each letter preserves it, so it stops forever. Consequently the pairs for words of length less than $2n^2$ span all pairs.

Write $D(w)$ for the two diagonals assembled into a vector of length $2n$. Diagonal extraction is linear, so the same short words span all $D(w)$. Importantly, the expansion coefficients apply to both systems at once. Write $\odot$ for multiplication coordinate by coordinate. If $\lambda$ sums the first $n$ coordinates and subtracts the sum of the last $n$, then

$$
 C_X(W)-C_Y(W)=\lambda\bigl(D(w_1)\odot\cdots\odot D(w_m)\bigr).
$$

The right side is linear in each vector separately. Expanding in each slot proves the lemma, with no increase in arity. The empty product is the vector of ones. $\square$

**How much of the family is needed?** For two specified candidates the displayed products of short words of arity at most $k$ span a subspace of dimension at most $2n$. Choose a basis among those products. The associated tests suffice for this pair. Selecting that basis uses the two systems. This argument does not give a list of $2n$ queries chosen in advance for unknown systems.

**How large is the full test list?** Let $a$ count directed letters, including the inverses, and put $V(a,d)=1+a+\cdots+a^d$. For a finite alphabet, direct enumeration lists $V(a,2n^2-1)$ words. Treat those words in turn as the choices for each slot. The number of ordered lists in the full family, with repetitions allowed, is

$$
 V\bigl(V(a,2n^2-1),k\bigr).
$$

The [enumeration proof](lean/TetraStereo/Combinatorics/UniversalMolPortSchedule.lean) checks both coverage and this count. Small arity alone need not make exhaustive comparison practical.

The method is the finite-dimensional span argument familiar from weighted automata [1]. Pairing the systems before the diagonal projection allows multilinear observations with several independently chosen words. The proof neither shortens a walk while preserving its individual fixed set nor asserts that long words are equal as transitions to some short word.

<!-- page -->

## 4. Making a partial action total where it matters

Fix an arbitrary list $W$. Let $\mathcal W$ contain every word built by concatenating members of $W$ and their inverses, including the empty concatenation. For each system set

$$
 D_X=\{x\in X : xv\text{ is defined for every }v\in\mathcal W\}.
$$

A word $v$ followed by its inverse runs exactly on the domain of $v$ and fixes every point there. Thus $vv^{-1}$ can test availability even though the observer sees only returns. Cancelling these adjacent inverse paths as in a free group would destroy information. For instance, let $a$ have just one arrow $0\to1$ on two states. Then $aa^{-1}$ returns only from 0, $a^{-1}a$ returns only from 1, and the empty word returns from both.

**Lemma 3.** A single word $s\in\mathcal W$ acts on the two systems as the partial identity on $D_X$ and $D_Y$, respectively. Every member of $\mathcal W$ restricts to a permutation of each of these sets, and $F_X(W)\subseteq D_X$, $F_Y(W)\subseteq D_Y$.

**Proof.** For every state outside either set, choose a word $v\in\mathcal W$ that fails there. Concatenate all the corresponding $vv^{-1}$ in one list, including choices from both systems. This gives $s$. Each successful factor leaves the starting point unchanged. Every excluded point fails at least one factor. The list is finite because the two state sets are finite.

If $x\in D_X$ and $v,w\in\mathcal W$, the word $vw$ is defined at $x$. Hence $xv\in D_X$. The inverse of $v$ also preserves $D_X$, proving bijectivity. Finally, any simultaneous returner of $W$ is fixed by every word in $\mathcal W$. The same proof works in $Y$. $\square$

Suppose the two systems agree through arity $k\ge1$ for unrestricted word lengths. The singleton test on $s$ gives $|D_X|=|D_Y|$. For $1\le j\le k$, testing $sv_1,\ldots,sv_j$ gives exactly the common fixed counts of $v_1,\ldots,v_j$ on the restricted sets. The prefix costs no extra word in the test. Lemma 2 permits arbitrarily long prefixes at this stage of the proof.

**Corollary 4.** Fix $n$ and $k\ge1$ and quantify over all alphabets. Arity $k$ suffices universally on $n$-state partial systems if and only if it suffices on $n$-state permutation systems.

Indeed, regard $W$ as the names of total moves on $D_X,D_Y$. Add $n-|D_X|$ globally fixed states to each side. The padded systems agree through arity $k$, so the permutation hypothesis gives equal common fixed counts for their generators. Subtracting the padding gives $C_X(W)=C_Y(W)$. Section 6 shows how all these equalities give an isomorphism. The converse follows by inclusion.

<!-- page -->

## 5. Finding the singleton orbits

Apply Lemma 3 to the list $W$ whose count we wish to recover. Let $G$ be the finite group of pairs of restricted permutations obtained from $\mathcal W$, with one component on each of $D_X,D_Y$. For each $g\in G$ choose one word representing that pair. The same representative must be used on both sides.

For $x\in D_X$ define $p_x=|G_x|/|G|$, where $G_x$ is the stabilizer of $x$. Since the elements sending $x$ to any one point in its orbit form a coset of $G_x$, we have $p_x=1/|Gx|$. Define $p_y$ analogously. In particular, $p_x=1$ exactly for $x\in F_X(W)$. All other values are among $1/2,1/3,\ldots$.

**Lemma 5.** Equality of all counts through arity $k$ implies

$$
 \sum_{x\in D_X} p_x^j=\sum_{y\in D_Y}p_y^j
 \qquad (0\le j\le k).
$$

**Proof.** The case $j=0$ is the count for $s$. For $j>0$ average the joint counts of $j$ words over all ordered tuples in $G^j$, using a representative prefixed by $s$ for each group element. A start $x$ contributes exactly $|G_x|^j$ times in the sum, since each tuple entry must fix $x$. Division by $|G|^j$ gives the identity. This is an exact finite average. No random experiment is assumed. $\square$

**Lemma 6.** Assume equality of counts through arity $k$. Let $P$ be a real polynomial of degree at most $k$ with $0\le P(1/d)\le1$ for every integer $d\ge2$. If $|P(1)|>n$, the counts agree for $W$.

**Proof.** By Lemma 5 the sums of $P$ on the two lists of probabilities are equal. Write each sum as

$$
 C_X(W)P(1)+R_X,\qquad 0\le R_X\le n,
$$

and likewise for $Y$. Therefore $|C_X(W)-C_Y(W)|\,|P(1)|=|R_Y-R_X|\le n$. The count difference is an integer of absolute value less than one. $\square$

The extra information in a second or third simultaneous return has a precise meaning. The first average counts orbits. Each further order weights those orbits by one more reciprocal of their size. The desired coefficient is the number of orbits consisting of a single state.

<!-- page -->

## 5.1. A polynomial for the reciprocal integers

Take the Chebyshev polynomials defined in Section 2. The recurrence and the cosine addition identity give $T_r(\cos\theta)=\cos(r\theta)$ by induction [2]. Hence $|T_r(z)|\le1$ on $[-1,1]$. For $z\ge1$ the same recurrence gives $T_{r+1}(z)\ge T_r(z)\ge1$ by induction from $T_0,T_1$.

For $b+r=k$ use

$$
 P_{b,r}(t)=\left(\prod_{i=2}^{b+1}(1-it)\right)
             \frac{1+T_r(2(b+2)t-1)}{2}.
$$

A nontrivial orbit of size $d\le b+1$ contributes exactly zero because one factor vanishes. For $d\ge b+2$, all the linear factors lie in $[0,1]$ and $2(b+2)/d-1$ lies in $[-1,1]$. Thus every nontrivial orbit obeys Lemma 6. At a fixed point the value is

$$
 P_{b,r}(1)=(-1)^b b!\,\frac{1+T_r(2b+3)}2=(-1)^b B(b,r).
$$

This proves equality of all counts for $n<B(b,r)$. The sign at one can be negative. The proof uses its absolute value.

**Example.** At arity five, taking $b=1$ eliminates all orbits of size two. The interval remaining to control is $[0,1/3]$. The argument of $T_4$ reaches 5 at the distinguished point 1, giving $T_4(5)=4{,}801$. Thus $P_{1,4}(1)=-2{,}401$. On 2,400 states even a difference of one common returner would outweigh every possible contribution from the other states combined.

There are two familiar ideas in this construction. Interpolation puts zeros at selected known points. Chebyshev polynomials control the entire remaining interval. Moment matching and Chebyshev approximation have also been used to estimate the size of an unseen support from statistical samples [3]. Here the finite group action supplies exact moments on a prescribed discrete set. The separation only needs to be strong enough to distinguish adjacent integers.

![The polynomial between successive reciprocal integers](reciprocals.svg)

**Figure 1.** The degree-five polynomial in Section 5.2 leaves the shaded band between $1/3$ and $1/2$. No orbit size gives a reciprocal in that gap. The six labelled points determine the polynomial, including the limiting point at zero.

<!-- page -->

## 5.2. The optimal degree-five polynomial on reciprocal integers

At degree five the interval estimate leaves room for improvement. The only nontrivial probabilities that can actually arise are reciprocals of integers. A polynomial may oscillate between them without affecting the comparison.

**Theorem 6A.** Among all real polynomials $Q$ of degree at most five with $0\le Q(1/d)\le1$ for every integer $d\ge2$, the largest value of $|Q(1)|$ is $709309/165$, attained uniquely. Hence arity five suffices through **4,298 states**.

**Proof of feasibility.** Take

$$
\begin{aligned}
5940 P(t)={}&103374600t^5-115314134t^4+43793141t^3\\
             &{}-6670864t^2+352381t .
\end{aligned}
$$

We have $P(1)=709309/165$. Clearing denominators gives

$$
\begin{aligned}
5940d^5P(1/d)&=(d-7)(d-3)A(d),\\
5940d^5(1-P(1/d))&=(d-25)(d-4)(d-2)B(d),\\
A(d)&=352381d^2-3147054d+4922600,\\
B(d)&=5940d^2-168241d+516873.
\end{aligned}
$$

The two roots of $A$ lie in $(2,3)$ and $(6,7)$, as substitution at the four endpoints shows. The roots of $B$ lie in $(3,4)$ and $(24,25)$. Both leading coefficients are positive. The signs of the displayed linear factors therefore make both products nonnegative on all integers $d\ge2$.

**Proof of optimality.** In decreasing order take the six nodes

$$
 (t_0,\ldots,t_5)=\left(\frac12,\frac13,\frac14,\frac17,\frac1{25},0\right).
$$

Every admissible $Q$ takes values in $[0,1]$ at these nodes, including zero by continuity. Interpolation gives

$$
 Q(1)=\sum_{i=0}^{5} Q(t_i)\prod_{j\ne i}\frac{1-t_j}{t_i-t_j}.
$$

Indeed, the polynomial in the evaluation point on the right agrees with $Q$ at six nodes. The coefficient of $Q(t_i)$ has sign $(-1)^i$. The maximum therefore occurs if the values are $1,0,1,0,1,0$, precisely the values of $P$ by the factorizations. Applying the same bound to $1-Q$ gives $Q(1)\ge1-P(1)$. Equality in absolute value forces each node to attain its preferred endpoint. Six values determine $Q=P$ uniquely. Now apply Lemma 6. $\square$

Optimality concerns this polynomial problem on the entire reciprocal sequence. A fixed population restricts the orbit sizes further. This optimum gives no necessity result for arity.

<!-- page -->

## 5.3. A group constraint beyond the polynomial optimum

The bound from Theorem 6A still allows a difference of one fixed point at 4,299 states. A constraint on subgroups rules this out even at 8,597 states.

**Theorem 6B.** Five words per test suffice for every pair of reversible systems on at most **8,597 states**, including systems with blocked moves.

**Proof.** Assume equality of the bounded tests and take an arbitrary list $W$. Apply Lemmas 2 and 3. Let $G$ be the paired permutation group on $D_X,D_Y$ from Section 5. For $H\le G$ write

$$
 \Delta(H)=|D_X^H|-|D_Y^H|,
 \qquad D_X^H=\{x\in D_X : xh=x\text{ for every }h\in H\}.
$$

Our target is $\Delta(G)=0$. If it fails, choose an inclusion-minimal subgroup $H$ with $\Delta(H)\ne0$. Every proper subgroup of $H$ has equal fixed counts. The moment comparison also holds inside $H$, since every tuple of elements of $H$ is a tuple in $G$ and can be tested using the same word representatives. Thus for every polynomial $Q$ of degree at most five which takes values in $[0,1]$ on the reciprocal sizes of all nontrivial $H$-orbits, the proof of Lemma 6 gives

$$
 |\Delta(H)|\,|Q(1)|\le n.
$$

**Case 1. An index-two subgroup exists.** Let $K$ have index two in $H$. It is normal because its only other left or right coset is its complement. The quotient $H/K$ acts on $D_X^K$. Its orbits are either singletons, exactly the points of $D_X^H$, or pairs. Consequently $|D_X^K|\equiv|D_X^H|\pmod 2$, and likewise in $Y$. This is the index-two instance of the congruences for subgroup marks [6, Theorem 3.2.1]. Since $\Delta(K)=0$, the nonzero integer $\Delta(H)$ is even. The polynomial from Theorem 6A now gives

$$
 n\ge 2\cdot\frac{709309}{165}>8597.
$$

**Case 2. No index-two subgroup exists.** An orbit of size two would give an index-two stabilizer. Every nontrivial reciprocal orbit size therefore lies in $[0,1/3]$. Take $Q(t)=(1+T_5(6t-1))/2$. Its values on this interval lie in $[0,1]$, whereas $Q(1)=(1+T_5(5))/2=23{,}763$. Thus $n\ge23{,}763$.

Both cases contradict $n\le8{,}597$. This proves equality for every $W$. Section 6 completes reconstruction. $\square$

**Why look at index two?** Even before choosing a minimal subgroup, Theorem 6A forces a nonzero discrepancy to have magnitude one. The polynomial in Case 2 gives $Q(1/2)=363/2$. If one population has one more fixed point, the other must have at least **84 additional states** in orbits of size two. Indeed, all larger orbits together can offset at most 8,597 of the 23,763 units, leaving $(23{,}763-8{,}597)/(363/2)>83$ states to account for. Such an orbit supplies precisely the subgroup needed for the parity argument.

<!-- page -->

## 6. From counts back to the entire system

Assume equality of counts for every finite list. The return profile of $x$ is the language

$$
 L_x=\{w : xw\text{ is defined and }xw=x\}.
$$

**Lemma 7.** The two systems have the same multiset of return profiles.

**Proof.** Among the at most $2n$ distinct profiles across the two systems, choose one distinguishing word for every pair of unequal profiles. This gives a finite set $S$ even for an infinite alphabet. The restriction to $S$ distinguishes all the profiles that occur.

For a subset $U\subseteq S$, the number of states whose profile agrees with $U$ exactly on $S$ is

$$
 \sum_{V\subseteq S\setminus U}(-1)^{|V|} C_X(U\cup V).
$$

Here finite sets can be listed in any order. A state missing a required word contributes zero. A state returning on some forbidden word cancels by pairing summands with and without that word. Every remaining state contributes one. Thus the multiplicities agree. $\square$

**Lemma 8.** Equal multisets of profiles give an isomorphism.

**Proof.** Choose $x\in X$ and $y\in Y$ with identical profiles. A word $v$ is defined at $x$ exactly when $vv^{-1}\in L_x$. If $v,w$ both succeed at $x$, their endpoints agree exactly when $vw^{-1}\in L_x$. The forward direction follows by retracing $w$. In the reverse direction, inverting the final part of the walk identifies the endpoint of $v$ with that of $w$.

Consequently $xv\mapsto yv$ is well defined, injective and onto the component of $y$. The domain is the whole component of $x$, since every edge can be crossed in either direction. Appending any letter shows that this map preserves both successful transitions and failures. It is an isomorphism of components and preserves every profile in them.

Remove the two matched components. Equal profile multiplicities persist. Repeating the construction exhausts the two finite sets, including isolated vertices. $\square$

This is the rooted uniqueness phenomenon for inverse automata [4], with an extra counting step that recovers how many copies of the components are present. The preceding arguments prove the polynomial and parity cases of Theorem 1 and complete the argument for Corollary 4.

<!-- page -->

## 7. Keeping the actual starting states

The moment proof compares counts across systems. In a single known system we can also ask for a short list that preserves **every successful start** for a prescribed family of walks. Here the earlier logarithmic argument has a different use.

**Proposition 9.** If $n<2^{k+1}$ and $k\ge1$, then for every list $W$ in $X$ there is a list $U$ of at most $k$ words in $\mathcal W$ satisfying $F_X(U)=F_X(W)$. In any other system $Y$ one has $F_Y(W)\subseteq F_Y(U)$.

**Proof.** Use the permutations of $D_X$ from Lemma 3 and write $H$ for their group. We need to exclude all states moved by some element of $H$. For any nonempty subset of $m$ such states the average number fixed by a uniform group element is at most $m/2$. Each stabilizer has index at least two. Since the identity fixes all $m$, some element fixes strictly fewer than $m/2$. The subset need not be invariant.

If $m+1<2^{k+1}$, at most $k$ repetitions suffice. For $k=0$ the inequality forces $m=0$. For $k>0$ one step leaves $m'$ states with $2m'<m$, hence $m'+1<2^k$, and induction applies. The only case still to cover is $m=n=2^{k+1}-1$. Then every state lies in $D_X$ and all orbits have size at least two. The average number fixed on the whole set equals the number of orbits, since every orbit of size $d$ contributes $d/d=1$. The average is therefore an integer at most $2^k-1$. The identity exceeds this average, so some element fixes at most $2^k-2$ states. The remaining $k-1$ steps suffice.

Choose a word representing each selected element. If none was needed, take the empty word as one representative. Prefix the first representative by the domain test $s$ for $X$. This excludes every start outside $D_X$ and keeps the desired fixed set inside it. Each resulting word belongs to $\mathcal W$, so in any system a simultaneous return of $W$ passes all the new tests. $\square$

To finish Theorem 1 for this bound, apply Proposition 9 in $X$. Lemma 2 gives
$C_X(W)=C_X(U)=C_Y(U)\ge C_Y(W)$. Apply the proposition anew in $Y$ to obtain the opposite inequality. The two chosen lists may differ. Lemmas 7 and 8 finish the proof.

The words here may be long. Lemma 2 concerns linear combinations of observations across a pair of systems. It supplies no per-word length guarantee for Proposition 9.

<!-- page -->
## 8. When a single walk suffices and when it fails

**Proposition 10.** Suppose in each system that whenever a word has any fixed point, it fixes every point where it is defined. Then the singleton counts for words shorter than $2n^2$ determine the system within this class.

By Lemma 2 the singleton counts agree at all lengths. If a list contains a word with zero count, its common count is zero on both sides. Otherwise every word of the list acts as a partial identity. Concatenate the words. The concatenation returns exactly at their common starts, and its singleton count is known. Lemmas 7 and 8 now apply.

The hypothesis holds for restrictions of group translations. A successful word multiplies the starting state by a group element determined by the word. If even one state returns, cancellation makes that element the identity. One can also keep a single walk of length at most the total input length by concatenating only through the first word with nonidentity multiplier, if there is one. Continuing past such a word could cancel the obstruction.

**Example with seven states.** Use the Fano plane with points $i\in\mathbb Z/7$ and lines $\ell+\{0,1,3\}$, where $\ell\in\mathbb Z/7$. The following two moves preserve incidence.

| Move | On points | On line indices |
|:---|:---|:---|
| $A$ | $i\mapsto i+1$ | $\ell\mapsto\ell+1$ |
| $B$ | $(0\ 1)(2\ 5)$ | $(1\ 4)(5\ 6)$ |

For any word $w$, count pairs $(i,\ell)$ for which $i$ and $iw$ both lie on the line $\ell$. Each point contributes three if fixed and one otherwise, by uniqueness of the line through two distinct points. A line contributes three if fixed and one otherwise, by intersecting it with its inverse image. The two counts are $7+2C_X([w])$ and $7+2C_Y([w])$. Hence every singleton test agrees.

For the words $B$ and $AABA^{-1}$ the fixed point sets are $\{3,4,6\}$ and $\{6\}$. The fixed line indices are $\{0,2,3\}$ and $\{4\}$. The joint counts are one and zero. Since $7<9$, [arity two is sharp here](lean/TetraStereo/Combinatorics/UniversalMolPortSharp.lean#L53). The [companion proof](lean/TetraStereo/Combinatorics/UniversalMolMirrorSevenResult.lean) realizes these walks in a 35-site spatial linkage.

The example is a classical Gassmann pair [5]. For a finite group action a joint count is the mark of the subgroup generated by the tested elements [6]. What matters here is how few generators are sufficient to force agreement of *all* marks, even when some moves can fail.

<!-- page -->

## 9. Application to finite ring constraints

Consider a finite connected graph with a distinguished root $o$, oriented edges, and the same set of $n\ge1$ local states at every vertex. Each edge $e:u\to v$ names a partial bijection. An assignment $x$ must satisfy $x_u e=x_v$ on every edge. Choose a path $p_v$ from $o$ to each vertex $v$, with $p_o$ empty. Paths may traverse edges backward and need not follow a common tree. For each edge form

$$
 w_e=p_u\, e\, p_v^{-1}.
$$

**Proposition 11.** The number of assignments is $C_X((w_e)_e)$.

**Proof.** An assignment carries its root value along each path and returns it on every $w_e$. Conversely, if $i$ returns on $w_e$, then $ip_u$ and $ip_v$ exist and $(ip_u)e=ip_v$. This follows by reversing the last path in the successful walk. Every nonroot vertex has an incident edge, so these tests certify the availability of all the chosen paths. Setting $x_v=ip_v$ gives the unique assignment with root $i$. $\square$

**Branching relations.** If an edge instead gives an arbitrary allowed relation $R_e$, identify the $n$ states with $\mathbb Z/n$. For a chosen offset $h_e$ keep the arrows $i\to i+h_e$ allowed by $R_e$. Each edge now acts by a partial translation. A satisfying assignment selects exactly one offset per edge, namely $x_v-x_u$. Consequently its count is the sum over all vectors $h$ of the corresponding common return counts. Proposition 10 permits one walk per vector. Enumerating all $n^{|E|}$ vectors can be expensive.

**Interpretation.** In a ring model a state might specify a local orientation and an edge relation might enforce compatibility at a junction. The same root state has to close every route. Theorem 1 identifies a finite transition system from its observations. Proposition 11 checks compatible assignments in a given system. Neither claim establishes that a proposed finite list of local states represents every spatial conformation of a molecule. Local rules also have to account for any relevant global geometry, excluded volume and measurement uncertainty.

The method assumes deterministic inverse moves whenever it uses a return count. The offset construction supplies these moves one branch at a time. Combining arbitrary alternatives in an unlabelled count before the test would change the observation model.

<!-- page -->

## 9.1. Reconstruction using rings of degree at most three

Can all the simultaneous tests in Theorem 1 be realized as counts on graphs in which no vertex has to connect to many walks? There is a way to replace even a very large shared junction with a ring of smaller ones.

**Corollary 12.** It suffices to count assignments on connected labelled graphs with degrees two and three. A list of $m\ge1$ nonempty words of total length $L$ can be represented using $L+4m$ edges. No extra move names are needed.

**Construction.** Write $a_i$ for the first directed letter of $w_i$. Make two new junctions $u_i,v_i$ per word and arrange the blocks in cyclic order. All the following paths have separate internal vertices.

1. Run a path labelled $w_i$ from $u_i$ to $v_i$.
2. Run a second path labelled $a_i a_i^{-1}$ from $u_i$ to $v_i$.
3. Connect $v_i$ to $u_{i+1}$ by a path labelled $a_i a_i^{-1}$, with $u_{m+1}=u_1$.

![The word path and the two checks in a single block](block.svg)

**Figure 2.** Follow each path left to right. The two orange paths each retrace one letter through a fresh interior vertex. The upper path represents the entire word.

Every junction has degree three, and every internal vertex has degree two. Even a block for a single letter has only one direct edge between its two junctions. The other two paths each use a fresh intermediate vertex.

**Proof.** In any assignment, each two-step path in steps 2 and 3 enforces equality of its endpoints. It follows around the ring that every junction has the same state $x$. The first paths now require $xw_i=x$ for all $i$.

Conversely, a common returner $x$ makes every first letter $a_i$ available. Hence both extra paths run and return from $x$. Every interior state is determined by propagation from the initial junction of its path. This gives exactly one assignment per common returner. Counting the edges gives $\sum_i(|w_i|+4)=L+4m$. $\square$

Empty words can be discarded. The count for a list with no remaining words is the known number of states. Thus, through 8,597 states, agreement of the assignment counts for rings of at most five blocks with each word shorter than $2n^2$ determines the entire system.

What matters is guaranteed availability at every common start. Either the first letter or the inverse of the last letter suffices. A freely chosen move and its inverse also enforce equality when available, but may be blocked at a valid common start. The construction needs no assumption that an extra identity move can be tested.

<!-- page -->

## 10. Precedent and questions left open

Reconstruction from every subgroup mark is classical [6]. For total systems the paired group generated by the two alphabets turns a word into a group element. A list of words tests the mark of the subgroup generated by its elements. Singleton observations access cyclic subgroups. Even agreement on all of those can leave the group action undetermined.

The classical threshold for singleton tests is informative. Lin, Shinder and Zimmermann prove that Gassmann-equivalent finite group actions on at most five points are isomorphic [5, Proposition 2.5]. The six-point example in [5, Example 2.7(1)] and [7, Section 1.1] uses $G=(\mathbb Z/2)^2$. On one side take the disjoint union of the three two-element coset actions of its index-two subgroups. On the other take its regular action and two fixed points. Every nonidentity group element fixes two states in either action, but the numbers fixed by the whole group are zero and two. Taking the group elements as named moves realizes these observations as word counts.

By Corollary 4 the five-state guarantee extends to arbitrary partial moves. Together with Theorem 1 and padding the six-state obstruction with identical fixed states, this gives exact worst-case arity one for one through five states and two for six through eight states. Arity zero already fails on a single state because it cannot tell an enabled loop from a blocked move. The seven-point example has the additional feature that the two actions are transitive.

The aim of this manuscript is to document the route from partial paths to a comparison of reciprocal orbit sizes. The arguments use established methods from inverse automata, finite group actions, linear representations and polynomial approximation. We have not established historical priority for the bounds or their combination.

**Open questions.** For $k\ge2$, how small can a pair of nonisomorphic actions be if all marks on subgroups generated by at most $k$ elements agree? Can the integral restrictions on orbit decompositions narrow the gap left by polynomial separation? The primitive idempotents of the rational Burnside ring [6, Section 3.3] provide a natural place to investigate these restrictions. A separate question asks how few tests one can choose before seeing either candidate.

<!-- page -->

## 11. Verification and reproducibility

The Lean files in `lean/TetraStereo/Combinatorics/` use one finite type for both systems after numbering their states. Start with [`Port.reconstruction_iff`](lean/TetraStereo/Combinatorics/UniversalMolPortReconstruction.lean), [`Port.five_iff`](lean/TetraStereo/Combinatorics/UniversalMolPortFive.lean) and [`Port.threshold`](lean/TetraStereo/Combinatorics/UniversalMolPortThreshold.lean).

- **Word length.** The [paired rows](lean/TetraStereo/Combinatorics/UniversalMolPortRows.lean) and [finite test criterion](lean/TetraStereo/Combinatorics/UniversalMolPortFinite.lean) give the span, shortening and candidate-dependent basis results.
- **Partial actions.** The [common domain test](lean/TetraStereo/Combinatorics/UniversalMolPortPair.lean) and [transfer](lean/TetraStereo/Combinatorics/UniversalMolPortReduction.lean) use a group of paired permutation extensions of the same word. Arbitrary completions agree on the retained starts. The proof only needs the domain prefix on the first word of a nonempty list.
- **Polynomial comparison.** The [moments](lean/TetraStereo/Combinatorics/UniversalMolPortMoments.lean), [Chebyshev recurrence](lean/TetraStereo/Combinatorics/UniversalMolPortCheb.lean), [polynomial](lean/TetraStereo/Combinatorics/UniversalMolPortSieve.lean) and [integer separation](lean/TetraStereo/Combinatorics/UniversalMolPortSeparation.lean) use rational arithmetic. The optimum and its uniqueness are checked over the [rationals](lean/TetraStereo/Combinatorics/UniversalMolPortOptimal.lean) and the [reals](lean/TetraStereo/Combinatorics/UniversalMolPortOptimalReal.lean).
- **Reconstruction.** The [profile multiplicities](lean/TetraStereo/Combinatorics/UniversalMolMirrorJointProfile.lean) and [component matching](lean/TetraStereo/Combinatorics/UniversalMolPortOrbit.lean) yield the state bijection. The [compression](lean/TetraStereo/Combinatorics/UniversalMolPortCompression.lean) and [recovery](lean/TetraStereo/Combinatorics/UniversalMolPortRecovery.lean) files cover the logarithmic and one-word criteria.
- **Applications.** See the [seven-state example](lean/TetraStereo/Combinatorics/UniversalMolPortSharp.lean), [edge circuits](lean/TetraStereo/Combinatorics/UniversalMolPortSection.lean), [branch counting](lean/TetraStereo/Combinatorics/UniversalMolPortBranch.lean), [restricted translations](lean/TetraStereo/Combinatorics/UniversalMolPortAdd.lean) and [ring construction](lean/TetraStereo/Combinatorics/UniversalMolPortNecklace.lean).

The [subgroup descent](lean/TetraStereo/Combinatorics/UniversalMolPortDescent.lean), [gap estimate](lean/TetraStereo/Combinatorics/UniversalMolPortGap.lean) and [parity test](lean/TetraStereo/Combinatorics/UniversalMolPortParity.lean) require [invariance](lean/TetraStereo/Combinatorics/UniversalMolPortFull.lean) for the parity step. Removing one member of a pair could invalidate the count modulo two.

The [degree proof](lean/TetraStereo/Combinatorics/UniversalMolPortDegree.lean) checks the series and parallel layout and its edge count. Through 8,597 states, [`Port.five_bounded`](lean/TetraStereo/Combinatorics/UniversalMolPortDoubling.lean) covers words and [`Port.five_subcubic`](lean/TetraStereo/Combinatorics/UniversalMolPortDoubling.lean) covers ring assignments. The asymptotic estimate, table optimization and classification through eight states are separate from the cited theorems.

The [cost analysis](lean/TetraStereo/Combinatorics/UniversalMolPortMeter.lean) charges $1+n(2L+3m+4)$ steps to evaluate one list of $m$ words with total length $L$, given a transition table with constant-cost lookups and a complete duplicate-free enumeration of states. The model charges for all letters after a failure. It excludes input preparation and selection of the tests.

## References

1. S. Kiefer. [Notes on Equivalence and Minimization of Weighted Automata](https://arxiv.org/pdf/2009.01217#page=4). 2020, Propositions 2.1 and 2.2.
2. NIST Digital Library of Mathematical Functions. [Chebyshev polynomials, trigonometric representation](https://dlmf.nist.gov/18.5#E1), equation 18.5.1.
3. Y. Wu and P. Yang. [Chebyshev polynomials, moment matching, and optimal estimation of the unseen](https://arxiv.org/abs/1504.01227). 2016 revision.
4. L. Bartholdi and P. V. Silva. [Rational subsets of groups](https://arxiv.org/pdf/1012.1532#page=5). 2010, Definition 2.1 and the following discussion.
5. H.-Y. Lin, E. Shinder and S. Zimmermann. [Factorization centers in dimension 2 and the Grothendieck ring of varieties](https://content.algebraicgeometry.nl/2023-6/2023-6-024.pdf#page=6). *Algebraic Geometry* **10** (2023), 666–693, Proposition 2.5 and Example 2.7.
6. S. Bouc. [Burnside rings](https://www.lamfa.u-picardie.fr/bouc/burnamscorr.pdf). Theorems 2.3.2 and 3.2.1, Section 3.3.
7. O. Parzanchevski. [On G-sets and Isospectrality](https://arxiv.org/pdf/1104.0315#page=2). *Annales de l’Institut Fourier* **63** (2013), 2307–2329, Section 1.1.
