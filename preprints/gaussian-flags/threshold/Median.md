# One threshold decides extension from equal blocks

Start with **one coherent model on all uniform paths** as in [the extension theorem](Extension.md), with the restricted path axioms (O1)–(O7) and exact disjoint matrix independence (A2). Uniform here means that each individual partition has equally large cells. Two such partitions can have a very uneven joint observation. Include arbitrary finite alphabets, signed times, relabelings and all the specified replications. Measure entropy in bits. Write $F_B^0$ for the cut at zero of the positive unit-time flag of a fair binary question $B$.

**Theorem (written proof).** The uniform model extends to arbitrary paths, preserving every finite construction rank, with (O1)–(O7), (A2) and (A3), if and only if

$$
 \sup_{B\ne C}\dim(F_B^0\cap F_C^0)=\tfrac12. \tag{M}
$$

Take unordered partitions, so flipping both names of one answer does **not** produce a different question. Compare pairs on a common finite support, allowing the support to grow. The two half-rank spaces only have to get arbitrarily close for *some* distinct pairs. Equivalently one can test a fair bit against its copy flipped independently with probability $2^{-k}$ as $k\to\infty$.

The extension can replace the ambient space. All its finite matrix ranks are forced. This theorem does not construct the starting model or prove that (M) holds automatically. The local arithmetic requirements (A4)–(A6) are outside its scope.

## 1. Why a supremum controls every small flip

Orient two fair bits so their mismatch probability $t$ is at most $1/2$. Their joint table is fixed by $t$. Adding independent spectator coordinates to reach a common size and permuting the points shows that their flag distance is a function $f(t)$ of this rational number alone. Set $f(0)=0$. By (O3) the two unit normal scores have correlation $\cos\theta$, with $0\le\theta\le\pi$. In a plane with rotationally invariant standard normal law the two positive half-planes overlap in a sector of angle $\pi-\theta$. This also gives the endpoints by direct inspection. Hence

$$
 \dim(F_B^0\cap F_C^0)=\tfrac12-\theta/(2\pi),\qquad
 f(t)=2\sin(\theta/2).
$$

For $0<r\le 2t$ with $r,t\le1/2$, take two events of probability $t$ on a spectator, with intersection mass $t-r/2$. Flip a common independent bit on the first event and separately on the second. The two resulting bits disagree with probability $r$. The triangle inequality gives $f(r)\le2f(t)$. Thus (M) is equivalent to $f(t)\to0$ at zero. [Lean checks this implication in both directions](lean/TetraStereo/Combinatorics/Median.lean) from the displayed angle and comparison laws. Necessity now follows from the joint-partition triangle bound $f(t)^2\le4H_2(t)$ in any full extension.

In fact $f$ is nondecreasing. Take two independent fair-bit pairs $(X_i,Y_i)$ with mismatch rates $t,s$. The squared distance of the two joint observations is $f(t)^2+f(s)^2$ by [product convolution](Extension.md#1-necessity-and-equal-counts). Recode both observations by replacing the first digit with the XOR of the two digits. Neither partition changes. The new cross comparisons between different places are independent fair pairs, so their pairings vanish. Pairing superadditivity gives an upper bound of $f(t+s-2ts)^2+f(s)^2$ on the same squared distance. Cancel $f(s)^2$. For $t<1/2$ every rational in $[t,1/2]$ can occur as $t+s-2ts$.

## 2. A hidden copy makes a sparse permutation cheap

Fix $D\ge2$ and assume (M). First let $U,V$ be independent uniform digits of size $p\le D$, and $E$ an independent selector of probability $\epsilon$. Compare the visible digit $U$ with the result of exchanging $U,V$ on $E$. Its cost in flag distance tends uniformly to zero as $\epsilon\to0$.

Indeed the exchange on pairs of values is the product of at most $p^2$ disjoint transpositions $(a,b)\leftrightarrow(b,a)$ controlled by $E$. Permutation invariance and the triangle inequality bound the cost by the sum of their individual costs on the original partition. For each transposition append an independent *visible* fair bit $R$ on both sides. Product convolution leaves the distance unchanged. Pair the $2p$ visible values into $p$ pairs, grouping $(a,i)$ with $(b,i)$ for both $i=0,1$, pairing all others arbitrarily. The pair index is unchanged. The position within the pair is a fair bit changed with probability $2\epsilon/p^2$. The positive observation on each side is the flag sum of its independent pair index and bit by relabeling and (O5). Translation by a common summand is nonexpanding by the midpoint inequality. Hence each cost is at most $f(2\epsilon/p^2)$.

Now take an alphabet of size dividing $D^n$ and exchange it with an independent hidden copy on $E$. Factor the alphabet into at most $n\log_2 D$ prime digits of size at most $D$. Within each list these are independent uniform digits. Every digit before the swap is independent of every *different* digit after the swap, by conditioning on the selector. These zero cross pairings and superadditivity bound the squared distance by the sum of the individual squared costs, hence by $o(n)$ whenever $\epsilon=o(1)$. This step never assumes that the digit errors are independent.

Let $P$ be an equal-block partition of $D^n$ points, and $g$ a permutation moving a fraction $\delta=o(1)$ of them. Then

$$
 d(P,gP)=o(\sqrt n). \tag{S}
$$

If there are fewer than $n$ labels this follows from the norm bound. Otherwise choose a divisor $s$ of the label count in $[n,nD]$ by multiplying its prime factors until reaching $n$. Coarsen to $C$ by grouping $s$ labels at a time. Order the labels by decreasing moved fraction and distribute cyclically to the groups. The largest group average exceeds the overall average by at most $1/s$. Indeed in each round the largest entry minus the smallest telescopes against successive round maxima, with initial maximum at most one. Also $d(P,C)=\sqrt{\log_2 s}$ by comparability.

Identify the points inside each $C$ cell with a common set of hidden indices. Choose the ordering separately in every cell so every moved point has index in the same initial interval of relative length at most $\delta+1/s$. This is a selector independent of $C$. Append a further independent copy of the cell label and let $C'$ read that copy on the selector and $C$ elsewhere. The lifted $g$ fixes $C'$ because it is supported on the selector and does not move the appended copy. Thus

$$
 d(C,gC)\le 2d(C,C')=o(\sqrt n).
$$

Two coarsening costs give (S). [Lean checks the hidden-index identity and metric bound](lean/TetraStereo/Combinatorics/Sparse.lean).

## 3. Converting entropy error to sparse error

Let $P,Q$ have the same number of equal cells, each of size $L$ on $D^n$ points. Suppose $H(Q\mid P)=O(\sqrt n)$. Their conditional matrix $p_{ij}=|P_i\cap Q_j|/L$ is doubly stochastic. Put $a=n^{2/3}$. Use natural logarithms for the estimates below. If $L<\exp(a)$ the discrete common refinement already gives $d(P,Q)\le2\sqrt{\log_2 L}$. Otherwise choose a divisor $h$ of $L$ between $\exp(a)$ and $D\exp(a)$ by the same prime-factor argument.

Round $hp_{ij}$ down and fill the integer row and column deficits to reach $h$ in every row and column. This is possible by repeatedly matching surplus row demand to column demand, with equal totals. Divide by $h$ to obtain $p'$. The removed mass per entry is at most $\min(p_{ij},1/h)$. With $w=\exp(-a/2)$, entries below $w$ cost at most their total information divided by $a/2$, and each row has at most $1/w$ heavier entries. Thus the average removed mass per row is at most

$$
 2 H_{\rm nat}(Q\mid P)/a+\exp(-a/2)=o(1).
$$

[Lean checks the pointwise estimate](lean/TetraStereo/Combinatorics/Sparse.lean), using the convention $0\log0=0$.

In each row retain the common counts and reassign only the excess points to realize $p'$ as a new partition $Q'$. All counts are integral since $h$ divides $L$. The global label counts are unchanged, so a permutation of just the reassigned points carries $Q$ to $Q'$. By (S) this costs $o(\sqrt n)$. Now every intersection of $P$ with $Q'$ splits into pieces of size $L/h$. These give a **uniform** common refinement costing at most $2\sqrt{\log_2 h}=o(\sqrt n)$ in total. This proves condition (2) of [the extension theorem](Extension.md). Its chain coding, cut estimates, rank realization and replication proof give the stated extension and uniqueness.

The exact independence statement is about arbitrary finite matrix constructions on disjoint supports. At every stage these ranks already multiply exactly in the assumed uniform model. Passing to the limit keeps this equality. The sparse modifications above compare partitions **within** one support and do not supply an approximate substitute for independence.
