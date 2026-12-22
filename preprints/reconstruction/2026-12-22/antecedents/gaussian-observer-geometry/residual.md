# Keeping the unresolved bits in the four-outcome test

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Local research note · 20 December 2026 · Written proof**

Let $Z,W$ be independent fair bits, $X=Z\land W$ and $k=[X,Z]$, the rank pairing of positive unit indicators in bits. Under the unrestricted hypotheses of [the full pairing argument](full-pairing.md),
$$
\boxed{k>0.20242664834779.}
$$
The proof strengthens $Q_1$ in [the four-outcome argument](four-point.md). Its other two inequalities and their coefficients stay unchanged. The gain comes from retaining some bits of the singleton report after a balanced report and a partial description of the singleton are known. We put those bits back into the two flags being compared, with a different weight for each layer. The comparison using the second balanced report survives this change.

## 1. Two groupings of the four outcomes

Use the notation of [the four-outcome argument](four-point.md#1-the-four-outcomes). For equally likely $a,b,c,d$, let $A,B$ single out $a,b$. A bar separates cells of a report.
$$
\begin{array}{lll}
P=ac\mid bd,& U=a\mid c\mid bd,& V=b\mid d\mid ac,\\
P'=ad\mid bc,& U'=a\mid d\mid bc,& V'=b\mid c\mid ad.
\end{array}
$$
Write $T$ for the full report and set
$$
h=H_2(1/4),\qquad j=3/2,\qquad \ell=[A,B],\qquad p=[U,U'].
$$
Thus $U=(P,A)$ and $V=(P,B)$. The permutation symmetry, entropy law on chains and [conditional independence rule](full-pairing.md#1-two-consequences-of-the-axioms) give
$$
[A,P]=[B,P]=[A,V]=[B,U]=k,\qquad
[U,V]=[U',V']=1,\qquad [V,U']=[U,V']=p.
$$
We use the [midpoint identities and exact pairing with the full report](strictness.md#1-geometric-assumptions-and-identities). In particular, $[F,G\boxplus H]\ge [F,G]+[F,H]$ and $\|G\boxplus H\|^2=\|G\|^2+\|H\|^2+2[G,H]$. All sums of more than two flags have a fixed parenthesization unless a common chain or independent product makes the order immaterial.

Below we use $n$ independent trials, keeping the same letters for the strings. **All pairings and squared norms or distances on these strings are divided by $n$.** All displayed single-trial pairings of reports therefore remain exact by (O7) as in [the replication argument](full-pairing.md#1-two-consequences-of-the-axioms). For $t>0$ put
$$
S=A\boxplus tV,\qquad S'=B\boxplus tU.
$$
The cross pairing is at least $\ell+2th+t^2$, so
$$
d(S,S')^2\le 2(h-\ell)+t^2-4t(h-k). \tag{1}
$$
We also need $[S,U]\le h+t+o(1)$. Extract a uniform label $D$ of rate $1/2-o(1)$ from $V$ independently of $U$, allowing a correction on a fraction $o(1)$ of outcomes. The [random binning and correction argument](full-pairing.md#1-two-consequences-of-the-axioms) applies because $H(V\mid U)/n=1/2$. The correction may use a fresh block. Before correction the label is a function of $V$, so $[V,D]=1/2+o(1)$ by the entropy law and continuity. The product $(U,D)$ has entropy $2n-o(n)$ and conditional entropy $o(n)$ given $T$. Hence its normalized distance to $T$ is $o(1)$ by the chain bound via the joint report. Relabeling puts $U,D$ on disjoint blocks. Thus
$$
h+jt+o(1)=[S,U\boxplus D]\ge [S,U]+[S,D]\ge [S,U]+t/2-o(1).
$$
This proves the estimate. Continuity here and below follows from the four-point inequality and [metric interpolation](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md). In particular changing a summand by distance $\epsilon$ changes a fixed sum by at most $\epsilon$ by convexity of distance along geodesics.

## 2. A partial description and the cost of resampling

Fix rational $0<u_1<\cdots<u_N<1/4$. First work on a block of $m$ trials, with $m$ a multiple of the denominators. Let $C_0=A$ and use the [nested marking functions](full-pairing.md#4-a-nested-family-of-partial-reports) of $A$ for $C_i$. On words of weight within $m^{2/3}$ of $m/4$, $C_i$ gives the weight and marks $(1/4-u_i)m$ ones, retaining the coarser history. On other words it reveals the word. Each $C_i$ is a function of $C_{i-1}$. Put $R_i=(P,C_i)$, so $R_0=U$.

For a given level abbreviate $u=u_i$ and put
$$
\begin{aligned}
w&=3/4+u,& r&=1/4+u,& q&=u/w,& \rho&=u^2/(wr),\\
b&=wH_2(q),& a_*&=rH_2(u/r),&
f&=\tfrac w2 H(\rho,q-\rho,q-\rho,1-2q+\rho).
\end{aligned}
$$
Here $H$ is Shannon entropy in bits. Denote the values of $a_*,b,f$ by $a_i,b_i,f_i$ and set
$$
z_i=\sqrt{a_i(2b_i-b_i^2/f_i)},\qquad a_0=z_0=0.
$$
We claim
$$
\frac{H(A\mid C_i)}m=b_i+o(1),\qquad
\frac{H(A\mid R_i)}m=a_i+o(1),\qquad
[A,R_i]\ge h-z_i-o(1). \tag{2}
$$
Here the pairing is normalized by $m$.

The covering lists in the marking construction give $H(C_i)\le m(h-b_i)+o(m)$. Counting the remaining ones among $wm$ slots gives the matching upper bound on $H(A\mid C_i)$. Given $P$, only slots in the cell $ac$ can hold a one, leaving $rm+O(m^{2/3})$ available slots on typical pairs. This gives the upper bound on $H(A\mid R_i)$. For the reverse bound, the $bd$ positions of $P$ must all be among the unmarked slots, so $H(P\mid C_i)\le mw H_2(1/(2w))+o(m)$. Subtract this and $H(C_i)$ from $mj$. The identity $j-h+b-w H_2(1/(2w))=a_*$ follows by expanding the logarithms. All atypical contributions are $o(m)$ by the binary entropy bound and Chebyshev's inequality.

For the last inequality in (2), draw $\widehat A$ independently of $A$ given $R_i$ with the same conditional law. Then
$$
F_0=H(A,\widehat A\mid C_i)\le 2mf_i+o(m).
$$
Indeed, on the typical branch of $A$ choose a uniformly random unmarked position given $C_i$, independently of the words given $C_i$. The conditional chance of a one there given $R_i$ and the position has mean $q+o(1)$, and is zero on $bd$. The position is in $ac$ with probability $r/w+o(1)$. By Cauchy's inequality the second moment of that conditional chance, the chance of two ones, is at least $\rho-o(1)$. Both marginal probabilities tend to $q$. At fixed equal marginals the entropy of the pair decreases with overlap above $q^2$, as seen by differentiating the four-term entropy. Subadditivity over the unmarked positions and concavity of entropy now give the bound. The atypical branch is deterministic given $C_i$.

Put $B_0=H(A\mid C_i)$. Interpolate from $C_i$ to $(A,\widehat A)$ at fraction $B_0/F_0$ when $F_0>0$. Both $A$ and $\widehat A$ have squared distance $(B_0-B_0^2/F_0)/m$ to that point by the chain law. Thus
$$
d(A,\widehat A)^2\le 4(B_0-B_0^2/F_0)/m
\le 2(2b_i-b_i^2/f_i)+o(1).
$$
If $F_0=0$ the distance is zero. The two reports $(R_i,A)$ and $(R_i,\widehat A)$ have squared distance $2H(A\mid R_i)/m$ by conditional independence. Their cross pairings against $\widehat A,A$ both equal $[A,R_i]$. The [four-point inequality](full-pairing.md#1-two-consequences-of-the-axioms) applied to these reports and $A,\widehat A$ proves (2).

## 3. Independent labels for the layers

For each fixed $m$ take $M$ independent copies of the entire block, so $n=mM$. Use the same letters for the concatenated reports. All limiting statements below can be taken first as $M\to\infty$ with fixed $m,N$, then as $m\to\infty$ with fixed $N$. In particular we need no uniform typicality estimate for growing alphabets. Write $\Delta a_i=a_i-a_{i-1}$ and $\Delta z_i=z_i-z_{i-1}$.

For each $i$ bin the $M$ copies of $C_{i-1}$ against the side information $R_i$. Use a binary label $E_i$ with length
$$
\max\big(0,\lfloor M(H_{\rm block}(C_{i-1}\mid R_i)-M^{-1/4})\rfloor\big).
$$
The conditional entropy in this expression is on one $m$-trial block. It equals $H_{\rm block}(A\mid R_i)-H_{\rm block}(A\mid R_{i-1})$. By (2) the length divided by $n$ tends to $\Delta a_i$. Each $E_i$ is a function of $A$. The [binning lemma](information.md#3-a-counting-lemma) puts $(E_i,R_i)$ within $o(1)$ in total variation of the uniform label times the side law. Since $R_N,E_N,\ldots,E_{i+1}$ are functions of $R_i$, successive replacement of $E_1,\ldots,E_N$ by independent uniforms costs $o(1)$ in total. Here $N$ is fixed.

Append a fresh uniform block of the combined label size and balance the joint label inside each $R_N$ cell. The counts are divisible by the label alphabet size. This changes an $o(1)$ fraction of outcomes and makes the corrected labels $\widetilde E_1,\ldots,\widetilde E_N$ exactly uniform and mutually independent, jointly independent of $R_N$. The usual error-bit estimate gives $o(n)$ conditional entropy in either direction between raw and corrected labels. For every $i$ the product report
$$
\widetilde R_i=(R_N,\widetilde E_{i+1},\ldots,\widetilde E_N)
$$
has conditional entropy $o(n)$ given $R_i$, because the raw labels in it are functions of $R_i$. Its entropy differs from $H(R_i)$ by $o(n)$ by telescoping the label lengths. Thus the reverse conditional entropy is $o(n)$ as well. The chain bound via the joint report gives $d(\widetilde R_i,R_i)=o(1)$, including $i=0$. Each raw label has normalized distance $o(1)$ to its own correction and entropy $n\Delta a_i+o(n)$.

Take weights $\delta_1\ge\cdots\ge\delta_N\ge\delta_{N+1}=0$, and form
$$
D_A=\mathop{\boxplus}_{i=1}^N \delta_i E_i,\qquad
g=\sum_i\delta_i\Delta a_i,\qquad v=\sum_i\delta_i^2\Delta a_i .
$$
**Use the raw labels in $D_A$.** In particular $D_A$ lives on the original trials. Corrected labels serve only to prove the two estimates
$$
\|D_A\|^2=v+o(1),\qquad [S,D_A]\le\sum_i\delta_i\Delta z_i+o(1). \tag{3}
$$
Indeed after relabeling, $R_N$ and the corrected labels live on disjoint coordinate blocks. The blocks can be realized by splitting each $R_N$ cell into equal label subcells and numbering within subcells. Put $\widetilde D_A=\boxplus_i\delta_i\widetilde E_i$. The product norm law gives the first assertion by continuity. The exact product identity
$$
\delta_1\widetilde R_0
=\widetilde D_A\boxplus
\left(\mathop{\boxplus}_{i=1}^N(\delta_i-\delta_{i+1})\widetilde R_i\right)
$$
follows from the product isometry proved below. On $\widetilde E_j$ the coefficient on the right is $\delta_j+\sum_{i<j}(\delta_i-\delta_{i+1})=\delta_1$, and on $R_N$ it is $\delta_1$.

Pair the identity with $S$ and use superadditivity. Since $R_i$ refines $P$, [monotonicity](full-pairing.md#1-two-consequences-of-the-axioms) gives $[V,R_i]\ge[V,P]=1$. Thus $[S,R_i]\ge h-z_i+t-o(1)$ by (2) and replication of the block pair. The upper bound on $[S,U]$ in §1 yields
$$
[S,D_A]\le\delta_1(h+t)-\sum_i(\delta_i-\delta_{i+1})(h+t-z_i)+o(1).
$$
Telescoping proves (3).

**Why complementary lists add.** The $R_N$ block need not be uniform. Write $F_0=R_N$ and $F_j=\widetilde E_j$ for $1\le j\le N$, after relabeling each $F_j$ for $j>0$ as the full report of its own block. Drop any zero-length blocks. For coefficient lists $c$ with $c_0\ge0$ and all other entries real, let $F(c)$ be the product path image with coefficient $c_j$ on each block. A negative coefficient on a full block means the corresponding negative constant quantile there. By (O5) this image is the flag sum of the block terms in any order. Put $H_j=\|F_j\|^2$. Then
$$
\|F(c)\|^2=\sum_j c_j^2 H_j,\qquad [F(c),F(d)]\ge\sum_j c_j d_j H_j.
$$
Indeed distinct block terms pair to zero by the norm identity and (O5), including arbitrary signs on full blocks. The same block terms pair by the chain law. Expand both arguments by superadditivity.

For each $j>0$ the positive and negative unit flags on that block are opposite. The two lower bounds on their pairings with $F(c)$ are $c_jH_j$ and $-c_jH_j$. They sum to zero, so both are equalities. For two lists differing only in entry $j$, the four-point inequality against $F_j,0$ now gives $d(F(c),F(d))\ge |c_j-d_j|\sqrt{H_j}$. The preceding dot-product estimate gives the reverse inequality. Thus varying $c_j$ traces a complete geodesic line with constant speed. Fix $d$. The nonnegative difference
$$
[F(c),F(d)]-\sum_j c_jd_jH_j
$$
is concave along each of these lines by the midpoint inequality and continuity. A concave function bounded below on all of $\mathbb R$ is constant. Set the coordinates $c_j$, $j>0$, to zero successively, then do the same for $d$. The remaining two flags are multiples of $F_0$ on the same ray, where the difference is zero. This proves the isometry for arbitrary such lists. Uniqueness of metric interpolation sends arithmetic midpoints to flag midpoints, so positive scaling proves the required addition of lists.

## 4. Preserving the second comparison

Construct $D_B$ in the same way with $A,B$ and $U,V$ exchanged. Use $L=S\boxplus D_A$ and $M'=S'\boxplus D_B$. Each raw label for $B$ is a function of $B$, hence of $V$, so $[S,D_B]\ge tg-o(1)$. The reverse cross term has the same lower bound, and $[D_A,D_B]\ge0$ by superadditivity and nonnegativity for reports. Expanding the two norms using (3), then the cross pairing, gives
$$
d(L,M')^2\le 2(h-\ell)+t^2-4t(h-k)
+2v+4\sum_i\delta_i\Delta z_i-4tg+o(1). \tag{4}
$$
The gain in this upper estimate does not weaken the lower estimate using the other balanced report. Since the labels of $A$ are functions of $U'$,
$$
[L,U']\ge h+tp+g-o(1),\qquad [L,T]=h+jt+g+o(1).
$$
Also $[L,P]\ge k+t$. As in [the four-outcome argument](four-point.md#2-a-test-using-both-groupings), $U'\boxplus V'=T\boxplus P'$ and $P\boxplus P'=T$. The first identity follows from equal squared norms $5$ and cross pairing at least $5$. The second is disjoint addition after relabeling. We have $[L,T\boxplus P']=[L,T]+[L,P']$ by testing $\bar T\boxplus(T\boxplus P')=P'$ against $L$ and using the exact opposite pairing with $\bar T$. Consequently
$$
[L,U']+[L,V']\le 2[L,T]-[L,P]\le 2(h+jt+g)-(k+t)+o(1).
$$
In the difference $[L,U']-[L,V']$ the terms involving $g$ cancel. The same lower bound holds for $[M',V']-[M',U']$. Since $d(U',V')=1$, the four-point inequality gives
$$
d(L,M')\ge 2(k-2t(1-p))-o(1).
$$
For $y>0$ apply $d^2\ge4yd-4y^2$. Taking the two limits in (4) proves
$$
Q_1\ge 4\sum_i\delta_i(t\Delta a_i-\Delta z_i)-2\sum_i\delta_i^2\Delta a_i,
$$
where $Q_1=2(h-\ell)+t^2-4t(h-k)-8y(k-2t(1-p))+4y^2$. When the slopes $\sigma_i=\Delta z_i/\Delta a_i$ increase and are at most $t$, the admissible choice $\delta_i=t-\sigma_i$ yields
$$
\boxed{Q_1\ge G=2\sum_{i=1}^N\Delta a_i(t-\sigma_i)^2.} \tag{5}
$$

## 5. Numerical certificate

Use $t=1.1983$, $N=4096$ and $u_i=(28765/10^6)(i/N)^2$. The estimates are

| Quantity | Lower | Upper |
|---|---:|---:|
| Smallest $\Delta a_i$ | 0.00000004897074 | 0.00000004897075 |
| $\sigma_1$ | 1.02737117912488 | 1.02737117912489 |
| Smallest successive slope increase | 0.00002607458873 | 0.00002607458874 |
| $\sigma_N$ | 1.19828655768450 | 1.19828655768451 |
| $G$ | 0.00091268800621 | 0.00091268800622 |

For an integer check reduce each logarithm to $\log x$ with $1\le x\le2$ by powers of two. With $r'=(x-1)/(x+1)$ use the first 38 terms of $2\sum_{j\ge0}(r')^{2j+1}/(2j+1)$ and bound the omitted positive tail by $4(r')^{77}$. Use the same formula at $2$ to convert to bits. Enclose the powers by repeated multiplication by $(r')^2$, rounding outwards at $10^{-42}$. Use rational arguments for all probabilities, round subsequent entropy, square-root and slope intervals outwards at $10^{-42}$, and sum the bounds for (5). For a square root the lower integer at this scale is the integer square root of the scaled input times $10^{42}$, and the upper integer can be rounded up by one.

With the same coefficients as [§3 of the four-outcome argument](four-point.md#3-eliminate-the-other-three-pairings), $C(h)+Dk=Q_1+Q_2+\lambda Q_3\ge G$. Thus
$$
k>\frac{0.909708296696363+0.00091268800621}{4.498523253410910}
>0.20242664834779.
$$
This is a necessary bound. The estimates do not decide uniqueness or give an attaining assignment. The arithmetic checks concern the numerical inequalities only. The proof has no Lean verification here.
