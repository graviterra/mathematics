# Normalized flags admit a finite test for each fixed family

**Graviterra** · Independent composition

[Overview](README.md) · [Filtrations and alternating tests](FILTRATIONS.md) · [Failure without normalization](DELAY.md)

Fix a finite nonempty family $\mathcal F$ of filtrations on a $d$-dimensional vector space over any field. The weights are real, sorted as $\lambda_1\ge\cdots\ge\lambda_d$. Observe the full total-level tensor filtrations of their sums as in [Section 1](FILTRATIONS.md#1-two-ways-of-recording-levels).

**Theorem.** Impose either of the following conditions on every alternative and every candidate.

1. The mean and variance of the $d$ weights, counted with multiplicities, have prescribed common values.
2. The weights satisfy $\sum_j e^{\lambda_j}=1$.

There is a finite $N$ depending on the reference list of weight vectors, including repetitions, such that a candidate hidden through degree $N$ must equal a member. Thus the reference family is determined among **all** families satisfying the same normalization by finitely many degrees. No bound as a function of dimension and number of members alone works in general, even for common mean zero and variance one.

The result has three parts. First we isolate a candidate's weight list. Then we isolate the flag itself. Finally we prove the lack of a uniform bound. This argument concerns finite-dimensional flags with finite real weights. A Gaussian limit would require a further argument.

## 1. Recovering the weight list

Write $L_k(\lambda)=\sum_{j\le k}\lambda_j$, and let $L(\lambda)$ collect these partial sums through $D=d-1$ in case 1 and through $D=d$ in case 2. In case 1 the total sum is already fixed. Dimension one is immediate, so assume $d\ge2$. Use $\lambda^i$ for the distinct reference lists.

Every nonzero vector $c\in\mathbb Z_{\ge0}^D$ gives a necessary inequality for a hidden candidate of type $\lambda$,
$$
 c\cdot L(\lambda)\le\max_i c\cdot L(\lambda^i).
 \tag{1}
$$
It costs degree $\sum k c_k$. For each $k$, take an alternating $k$-form attaining the sum of the top $k$ candidate weights. Take $c_k$ copies and concatenate. No reference flag can exceed its own corresponding partial sum in any block. A strict violation gives a linear functional separating an actual cut. Positive rational rescaling of the normal does not change the test.

**A strictly exposing normal.** In case 1 take $u_k(\lambda)=\lambda_k-\lambda_{k+1}$ for $k<d$. Then
$$
 u(\lambda)\cdot(L(\lambda)-L(\eta))
 =\lambda\cdot(\lambda-\eta)=\tfrac12\|\lambda-\eta\|^2
$$
for every other admissible $\eta$, by equal sums and squared norms. If the variance is zero the only flag is already determined.

In case 2 take $p_j=e^{\lambda_j}$, $p_{d+1}=0$ and $u_k(\lambda)=p_k-p_{k+1}$. With $r_j=e^{\eta_j}$,
$$
 u(\lambda)\cdot(L(\lambda)-L(\eta))
 =\sum_j p_j\log(p_j/r_j)\ge0
$$
with equality only when $p=r$, by $\log x\le x-1$. In both cases the normal is nonnegative, continuous in the weights and strictly favors its own list among all other admissible lists.

**Finitely many integer tests near each reference list.** Fix $\eta=\lambda^i$. The normal $u(\eta)$ strictly favors $\eta$ over the finitely many *other* reference lists. Thus a small closed box with rational endpoints in the nonnegative orthant, containing a relative neighborhood of $u(\eta)$, has the same property everywhere. Use lower endpoint zero on any coordinate where the normal vanishes. Keep the box disjoint from the origin.

Test (1) at its vertices after clearing denominators. A candidate passing them satisfies $v\cdot(L(\lambda)-L(\eta))\le0$ for every $v$ in the box by convexity, since the maximizing reference is the same throughout the box. For candidates sufficiently close to $\eta$, their own normal is in this box. The strict inequality just proved forces $\lambda=\eta$.

**Away from the lists.** In case 1 the admissible weight set is compact. Remove the open neighborhoods just constructed. For each remaining point its own normal strictly beats every reference, and a sufficiently close nonnegative rational normal does too, throughout some neighborhood. Compactness gives finitely many tests.

In case 2 use the compact space of sorted probability vectors, including boundary points. The same proof works away from the boundary. At a boundary point $p$ with only $s<d$ positive entries, the normal $u_k=p_k-p_{k+1}$ is zero for $k>s$. Its comparison with every reference still has a strictly positive gap,
$$
 \sum_{j\le s}p_j\log(p_j/r_j)
 \ \ge\ 1-\sum_{j\le s}r_j\ >0.
$$
Approximate the normal rationally keeping all coordinates beyond $s$ zero. Only the first $s$ logarithms occur, so this strict test remains valid in a neighborhood in the closed simplex. Together these neighborhoods cover the compact remainder. A finite subcover again suffices. The reference lists in this argument all have finite real weights.

Consequently finitely many degrees suffice to restrict the candidate to a reference weight list. The argument leaves the directions of its subspaces unrestricted.

## 2. Recovering the actual flag

Suppose the candidate has reference type $\eta$ but differs from all $s$ alternatives of that type. By the fixed-type proof in [Section 3](FILTRATIONS.md#3-fixed-weights-and-a-sharp-finite-bound) there is a multilinear test $T$ in $b=1+(s-1)(d-1)$ slots with candidate score strictly above the scores of those $s$ alternatives. Here the score is the highest cut on which the form is nonzero. It adds under tensor products.

If there are other types, clear denominators of a rational vertex of the box for $\eta$ and use the alternating construction for (1), attaining its value on the candidate. The resulting form never favors another flag of the same type over the candidate and beats every other type by at least a fixed $\delta>0$. Concatenate sufficiently many copies with $T$. If all reference weights have absolute value at most $B$, then more than $2bB/\delta$ copies suffice, since any advantage of another type on $T$ is bounded by $2bB$. This gives a finite degree bound independent of the candidate's orientation.

Take the largest of the required degrees, also including the tests of Section 1. Equality of observations through that degree forces every competing member to belong to $\mathcal F$. To exclude proper subfamilies, also take the maximum of the bounds for the finitely many nonempty subfamilies, applying the same argument to any missing member. The empty family has zero observations even at the lowest cut, so is distinguished in degree one.

## 3. Why the bound must depend on the reference

Take split flags with coordinate weights in the plane $x_1+x_2+x_3=0$ on the sphere $\|x\|^2=3$. The mean is zero and the variance is one. Given $N$, the only tests needed for degrees through $N$ in this common basis are the dot products with the finitely many nonnegative integer count vectors $c$ of total size from one to $N$.

On the circle of allowed weights choose $g$ avoiding all stationary points of the nonconstant functions $x\mapsto c\cdot x$. Use as alternatives two sufficiently close points of the circle on opposite sides of $g$. For each nonconstant test one of them strictly improves the score and every constant test ties. The same pair works for all tests by finiteness. Thus $g$ is hidden through degree $N$ and must become visible eventually by the theorem.

For exponential normalization the same construction uses the curve $(\log x,\log(1-x))$ with $0<x<1$ in dimension two. For any finite set of counts choose $x$ avoiding the finitely many empirical frequencies. The derivatives of all the corresponding scores are nonzero there. This proves the same lack of a uniform bound.

These comparisons are between two and three alternatives. They prove failure of a uniform bound even for families of size at most three. They do not rule out useful bounds in terms of quantitative separation of the spectra.

## 4. Exact boundary for a finite family of probability laws

Here is a complete criterion allowing zero probabilities. Let $\mathcal P$ be a finite nonempty set of probability vectors on a finite alphabet $X$. For each nonempty word $w$ observe
$$
 L_{\mathcal P}(w)=\max_{P\in\mathcal P}\prod_{j=1}^{|w|}P(w_j).
$$
For arbitrary competing sets use the supremum, with value zero for the empty set. These are the exponential-normalization observations for coordinate flags with $\log0=-\infty$. No mixing weights are used here.

**Theorem.** A finite prefix of word lengths determines $\mathcal P$ among arbitrary sets of laws exactly when the distinct supports of its members form an antichain under inclusion. Repeated supports are harmless.

First, for any $Q\notin\mathcal P$, write $S=\operatorname{supp}Q$. The distribution of letter frequencies $Q$ strictly favors $Q$ in log likelihood over every $P$ positive on $S$, by the relative entropy inequality in Section 1. Approximate $Q$ by rational frequencies positive on precisely $S$ and clear denominators. The corresponding word strictly separates $Q$ from all these finitely many laws and has zero probability under the rest. Thus the full sequence always determines the family. The strict separation persists on an open neighborhood of $Q$ by continuity of word probabilities.

If $P,R\in\mathcal P$ have strictly nested supports $S\subsetneq T$, choose $x\in T\setminus S$ and consider $Q_\varepsilon=(1-\varepsilon)P+\varepsilon\delta_x$. Words using only $S$ are covered by $P$. For any prescribed finite prefix, every other word of positive $Q_\varepsilon$ probability has probability at most $\varepsilon$ and has positive probability under $R$. Choose $\varepsilon$ below the minimum of these finitely many positive probabilities and avoiding the existing laws. The new law is hidden on the prefix but eventually visible.

Conversely suppose the supports form an antichain. For every nonempty subset of $X$, test one word listing its letters once each. This forces the support of any hidden candidate to lie inside a reference support. Fix a reference $P$ on $S$. In a neighborhood of $P$ the candidate is positive on $S$, so those tests force its support to be exactly $S$. Words using every letter of $S$ exclude all reference laws with other supports.

On $S$, at frequency vector $P$ the reference $P$ strictly wins against every other reference of that support. Take a small closed box of positive rational vertices around $P$ in the positive orthant, all of whose points preserve those strict comparisons of dot products with log probabilities. Scaling the vertices to integer counts gives finitely many words. Passing their tests implies $v\cdot(\log Q-\log P)\le0$ for the candidate $Q$ and all $v$ in the box. Shrink the neighborhood so $Q$ itself belongs to the box. Setting $v=Q$ forces $Q=P$. If $S$ is a singleton this also follows directly.

Outside these open neighborhoods of the reference laws, compactness of the remaining simplex and the initial strict word separators give finitely many more tests. A competitor matching all these words is therefore a subfamily. One further separating word for each reference against the rest prevents omissions. For a one-member family a word of positive probability suffices to rule out the empty family.

For example, the two fixed laws $(1,0)$ and $(1/2,1/2)$ can hide a new law $(1-\varepsilon,\varepsilon)$ through any prescribed $N$ by taking $0<\varepsilon<2^{-N}$. This is why Section 1 specifies finite real weights. The antichain here concerns **supports of probability laws**. The laws themselves are all recovered in the limit, including those whose supports are strictly contained in others.

## 5. The same support criterion for arbitrary flags

Allow weights $-\infty$ in case 2, with $e^{-\infty}=0$. A flag's **support** is the span of its finite-weight directions. At each real threshold only tensors with every slot in the support can contribute. The support may vary in dimension and position. The theorem of Section 4 remains true verbatim with support sets replaced by support subspaces, even if the flags admit no common basis.

**Necessity.** Suppose two reference supports satisfy $S\subsetneq T$. Choose $x\in T\setminus S$. To the flag on $S$ add this direction with weight $\log\varepsilon$ and decrease all its old weights by adding $\log(1-\varepsilon)$. The result is normalized. Through any prescribed degree $N$, words using only $S$ are covered by the original flag. Words using the new direction have weight at most $\log\varepsilon$ since all weights are nonpositive. They lie in $T^{\otimes n}$, which is fully present at level $n\lambda_{\min}$, with $\lambda_{\min}$ the lowest finite weight of the flag on $T$. Take $\log\varepsilon<N\lambda_{\min}$ and avoid the finitely many existing flags. This new flag is invisible on the prescribed prefix. It becomes visible later by [Corollary 3.2](FILTRATIONS.md#normalized-weights-and-independent-probability-laws).

**Sufficiency.** Assume the distinct reference supports form an antichain. Let $m$ count the flags. The lowest cuts at degree $m$ force the candidate's support to lie in one of the reference supports, by the [subspace theorem](SUBSPACES.md#2-the-finite-theorem-and-its-sharp-degree). More explicitly, let the threshold decrease until the candidate's full support power appears. The reference sum at that level lies inside the sum of its support powers.

Use the compact sorted probability simplex again. At any point $p$ with $r$ positive entries, restrict normals to the first $r$ coordinates, taking the last coefficient strictly positive. The exposing normal $(p_1-p_2,\ldots,p_{r-1}-p_r,p_r)$ has these properties. Its comparison against every different spectrum is strict. A shorter spectrum cannot score on the required alternating $r$-block, and the other comparisons use the log inequality of Section 1 on the first $r$ entries. The inequality is strict even if the comparison spectrum has more than $r$ entries, since its first $r$ probabilities then sum to less than one. Away from neighborhoods of the reference spectra, rational approximation and compactness work exactly as in Section 1.

Near a reference spectrum $p$ of rank $r$, choose a rational box as in Section 1 in those $r$ coordinates, with last coefficient strictly positive, strictly favoring $p$ over every other reference spectrum. Clear denominators at each vertex and scale so that the test has at least $m$ alternating $r$-blocks. In a sufficiently small neighborhood the candidate has a well-defined top $r$-plane $U$, by the gap after $p_r$ when $r<d$. Its first $r$ log weights still beat all other spectra at all those vertices.

If $U$ differs from every support of spectrum $p$, use a separate alternating $r$-block for each such support, zero there and nonzero on $U$. Such forms exist by the determinant construction of [Theorem 3.1](FILTRATIONS.md#3-fixed-weights-and-a-sharp-finite-bound). Fill all other blocks to attain the candidate partial sums. This test kills every reference of spectrum $p$ and beats all others. Hence a hidden candidate must have $U$ equal to a reference support. Its whole support contains $U$ and is contained in some reference support. The antichain condition forces equality throughout.

Now the candidate has exactly $r$ positive entries. The box comparison of Section 1 in those $r$ coordinates forces its spectrum to be $p$. Finally apply the fixed-type separation on $U$ against flags of this spectrum on $U$, extending the separating test to the ambient space. For $r=1$ the spectrum and support already specify the flag. Otherwise append the vertex test enough times to beat the other spectra as in Section 2. In its $r$-blocks kill every different support of the same spectrum while attaining the full $r$-weight on $U$. For this spectrum on $U$ these blocks preserve the fixed-type advantage. The finite bounds depend only on the reference family. Applying the same proof to all nonempty reference subfamilies rules out omissions as before.

This extension applies in particular to spectral flags of positive semidefinite matrices of trace one if the observations are sums of spectral cuts of tensor powers. The [projector moment problem](LAWS.md) has a different observation and a different finite determination criterion.
