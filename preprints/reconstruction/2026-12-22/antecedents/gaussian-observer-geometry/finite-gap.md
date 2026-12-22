# A lower bound from disjoint dual frames

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Local research draft.** This written argument extends the [published elementary comparison estimate](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/optimal-gap/TILT.md) using frames with disjoint dual triples. The extension has not been formalized in Lean.

In the [finite signed model](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/nested-geometry/CRITERION.md), let $\Delta$ be the maximum squared distance between any two positive frame totals and $D$ the corresponding maximum allowing either sign. Then

$$
 D\ge\Delta>\frac{3325209904473683}{136825008705250914}>\frac{243}{10000}.
$$

The hypotheses are one nonzero finite-dimensional rational or real vector space with fixed flags on the seven binary points and seven dual points. For each binary basis a common splitting displays the point flags and the flags of its dual basis with scores $a,b,c,-a,-b,-c$. The three positive scores have mean zero, variance one and pairwise zero covariance under uniform dimension weights. The argument does not require full matrix independence. The new bound concerns the maximum. It does not give this number for the mean of the 84 elementary comparisons.

## 1. A common metric

A line consists of three points $p,q,p+q$ in $\mathbb F_2^3$. A frame is an unordered triple of independent points. The 21 unordered pairs form seven groups of three pairs each, one group per line. Each pair extends to four of the 28 frames.

Use the [projection and volume argument](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/arithmetic-depth/MOMENT.md) with the [pair-total potential](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/optimal-gap/TILT.md). After real scalar extension move every flag by a common invertible matrix. Represent each by the symmetric operator acting by its scores on the orthogonal differences of successive cuts. Use normalized Frobenius inner product. Projection product traces dominate intersection dimensions, so these representatives preserve norms, increase pairings weakly and contract distances. We need no additivity of the representatives.

Write $P_p,N_u,V_{pq},W_f$ for the positive singleton, negative singleton, positive pair and positive frame representatives. Use $A,B,C$ for the means of the first three families. The four families have respective squared norms $1,1,2,3$ at each member. There is a sequence of common metrics and a subsequential limit of the bounded representatives satisfying

$$
 C+2B=0. \tag{1}
$$

Indeed the potential $\phi_V+2\phi_N$ is bounded below by the volume argument. In each split frame the scores $a+b,-a,-b$ cancel pointwise. Averaging over ordered frames gives the stated coefficients. The logarithmic compactness penalty in the cited argument makes the gradient tend to zero. Include the frame representatives in the subsequence even though they do not enter the potential. Below we work with these limits.

Incident point and dual point representatives have nonnegative pairing because their rank pairing is zero. For the point-by-line incidence matrix $M$, $MM^\top=2I+\mathbf1\mathbf1^\top$. Centering the families and applying Cauchy–Schwarz gives

$$
 -3\langle A,B\rangle\le\sqrt{2(1-\|A\|^2)(1-\|B\|^2)}
 \le\sqrt2(1+\langle A,B\rangle).
$$

In particular $-\langle A,B\rangle\le\sqrt2/(3+\sqrt2)$.

## 2. The three ways to read a line

Let $F_L$ be the mean of the three pair representatives on line $L$. Set

$$
 e_{pq}=V_{pq}-F_{L(p,q)},\qquad v=\mathbb E_{pq}\|e_{pq}\|^2,
 \qquad z_L=F_L-C,\qquad Z=\mathbb E_L\|z_L\|^2=2-\|C\|^2-v.
$$

All averages are uniform. Add the same outside point to any two pair totals on a line. Its positive and opposite dual cuts split the pair totals into common spectator bins. In each bin adding the outside score shifts both scores equally, leaving the distance unchanged, as in the [spectator identity](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/arithmetic-depth/GAP.md). Thus $3v\le\Delta$ by contraction and the three-point variance identity.

Recall the line estimate. Write $m$ for the mean of the three $P_i$ on a line, $V_i$ for its pair total omitting $i$. Each total pairs to at least one with each constituent. Therefore

$$
 2\le\mathbb E\langle V_i,3m-P_i\rangle
 =2\langle C,A\rangle+2\mathbb E\langle F_L-C,m-A\rangle
 -\mathbb E\langle V_i-F_L,P_i-m\rangle .
$$

The mean squared norms of $m-A$ and $P_i-m$ are respectively $2/9$ and $7/9$ times $1-\|A\|^2$ by incidence counting. Applying Young's inequality to the last two terms gives, for $l>k>0$ and $q=2/(9k)+7/(36l)$,

$$
 2\le 2k+q+(l-k)\Delta/3+
 2\langle A,C\rangle-k\|C\|^2-q\|A\|^2. \tag{2}
$$

## 3. What a complete frame adds

For each frame $f$ average over its three unordered pairs to define

$$
 J_f=\tfrac13\sum_{pq\subset f}z_{L(p,q)},\qquad
 R_f=\tfrac13\sum_{pq\subset f}e_{pq}.
$$

The average pair representative within $f$ is $C+J_f+R_f$. It pairs to at least two with $W_f$, since each pair has rank covariance two with the full score. Both $J$ and $R$ have zero mean. Inner products of families use the uniform average over frames.

**The residual variance.** Put $d_p=\sum_{q\ne p}e_{pq}$. Then

$$
 9\sum_f\|R_f\|^2=3\sum_{pq}\|e_{pq}\|^2+\sum_p\|d_p\|^2.
$$

To see this, include the seven dependent triples in the sum on the left. Their residuals vanish. Each edge now occurs five times and each two edges sharing a vertex occur together once. Expanding the vertex squares counts each edge twice and exactly those cross terms.

Let $B_0$ be the unsigned point-by-pair incidence matrix and $\Pi$ the orthogonal projection subtracting the mean on each group of three pairs on a line. Then $B_0B_0^\top=5I+\mathbf1\mathbf1^\top$ and $B_0(I-\Pi)B_0^\top=4MM^\top/3$, since each point of a line occurs twice among its pairs. Thus

$$
 B_0\Pi B_0^\top=(7I-\mathbf1\mathbf1^\top)/3 .
$$

Since $\Pi e=e$, we obtain $\sum_p\|d_p\|^2\le(7/3)\sum_{pq}\|e_{pq}\|^2$. Dividing the expansion by $9\cdot28$ and using 21 pairs gives $\|R\|^2\le4v/9$.

**An orthogonal correction.** Identify each line with the unique nonzero functional that vanishes on it. The lines of the three pairs in $f$ form its dual frame $g=f^*$. Write $H_f=z_{\sum_{u\in g}u}$, with addition over $\mathbb F_2$, and $Y=3J+H$. The four labels summed in $Y_f$ are precisely the functionals evaluating to one on $x_f=\sum_{p\in f}p$. For a fixed pair $p,q$, the third point ranges over the four points outside its line. Adding $p+q$ permutes those four points. Consequently the average $Y_f$ conditional on that pair depends only on its line. The residuals sum to zero on each line, proving

$$
 \langle R,Y\rangle=0. \tag{3}
$$

The map $f\mapsto g$ is a bijection. A dual point belongs to 12 frames and a dual pair to four. Using $\sum_L z_L=0$ gives $\|J\|^2=2Z/9$. The XOR of the three dual points is uniform and distinct from each of them. A uniformly selected member and the XOR are uniform on ordered distinct pairs by binary linear symmetry. Thus $\|H\|^2=Z$, $\langle J,H\rangle=-Z/6$ and $\|Y\|^2=2Z$.

**Disjoint dual triples.** Let $K_0$ average over frames whose dual triples are disjoint from the given dual triple. The four remaining dual points consist of the three pairwise sums and the XOR of all three. Each of the three possible disjoint frames contains the XOR and two of the three pairwise sums. For instance the triple $a+b,a+c,a+b+c$ has XOR $a$. Each original point occurs once as the new XOR. Using $\sum_L z_L=0$ gives

$$
 K_0J=-\tfrac23 J+\tfrac19 H,\qquad K_0H=J .
$$

The operator $L=I-K_0$ is positive semidefinite since its quadratic form is half the average squared edge difference. In particular $\langle W,LW\rangle\le\Delta/2$. Choose the family $Q=(23J+H)/42$. Using the two identities for $K_0$ and the three moments of $J,H$ gives

$$
 LQ=\tfrac89J-\tfrac1{27}H=J-Y/27,\qquad
 \langle Q,LQ\rangle=3Z/28.
$$

Cauchy–Schwarz gives, for $\epsilon>0$,

$$
 \langle W,J-Y/27\rangle\le\sqrt{3\Delta Z/56}
 \le \epsilon Z+\frac{3\Delta}{224\epsilon}.
$$

The other part satisfies $\|R+Y/27\|^2\le4v/9+2Z/729$ by (3). It is centered. Therefore, for $h>0$,

$$
 \langle W,C+R+Y/27\rangle
 \le \frac{3}{2h}+\frac h2\left(\|C\|^2+\frac49v+\frac{2Z}{729}\right).
$$

Adding the last two inequalities bounds the full-frame pairing from above. Substituting $Z=2-\|C\|^2-v$ and $3v\le\Delta$, with $\eta=\epsilon+h/729<2h/9$, yields

$$
 2\le\frac{3}{2h}+2\eta+
 (h/2-\eta)\|C\|^2+
 \left(\frac{2h/9-\eta}{3}+\frac3{224\epsilon}\right)\Delta. \tag{4}
$$

## 4. Combining the two estimates

Take $k=6/13$, $l=4$, $h=32/21$ and $\epsilon=1/47$. Then

$$
 q=\frac{229}{432},\qquad \eta=\frac{16813}{719523},\qquad
 t=\frac{k-q/4}{h/2-\eta}=\frac{196962759}{442120640}.
$$

Add $t$ times (4) to (2). The coefficient of $\|C\|^2$ becomes $-q/4$. By (1) the three quadratic terms satisfy

$$
\begin{aligned}
 2\langle A,C\rangle-\tfrac q4\|C\|^2-q\|A\|^2
 &=-(4-2q)\langle A,B\rangle-q\|A+B\|^2\\
 &<(4-2q)\frac{38081}{118863}.
\end{aligned}
$$

Here $114243^2-2\cdot80782^2=1$ gives the strict rational upper bound on $\sqrt2/(3+\sqrt2)$. Hence

$$
\begin{aligned}
 \Delta&>
 \frac{2(1+t)-2k-q-t(3/(2h)+2\eta)-(4-2q)\cdot38081/118863}
 {(l-k)/3+t((2h/9-\eta)/3+3/(224\epsilon))}\\
 &=\frac{3325209904473683}{136825008705250914}>\frac{243}{10000}.
\end{aligned}
$$

The [five-level construction](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/four-directions/FOUR.md) has $D=1/2$. The exact infimum for arbitrary finite signed scores remains undetermined. This argument relies on finite-dimensional spectral representatives and common signed splittings. It is consistent with the [rational limit through finite rings](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/seven-closure/SEVEN.md).
