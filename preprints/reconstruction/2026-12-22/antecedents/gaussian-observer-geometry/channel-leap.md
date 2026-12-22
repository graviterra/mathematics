# Exact products, public information and a catalytic obstruction

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Written theorem under unrestricted (O1)–(O7) and rank interpolation.** Work in bits. If $X,X'$ are path flags on one block and $Y,Y'$ are path flags on another disjoint block, then
$$
\boxed{[X\boxplus Y,X'\boxplus Y']=[X,X']+[Y,Y'].} \tag{1}
$$
This is the product **isometry for arbitrary paths**. The two pairs may have different laws. For (1) we use only the two-column, two-copy instance of replication and do not assume independent ranks of all matrix constructions on separate supports. The corresponding theorem assuming unary constructible independence has a [different proof by a product grid](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md#3-the-orthogonal-product-of-two-supports).

For ordinary finite rational reports $P,Q$ define the deficit
$$
\Delta(P,Q)=I(P;Q)-[P,Q].
$$
We obtain exact additivity on independent products and an exact averaging formula in the presence of a shared context. In particular an independent catalyst of **any finite size** cannot turn the AND channel into shared data at the Shannon rate by local processing with the catalyst returned. Catalysts of bounded entropy per trial cannot do so even with a public transcript of sublinear entropy. These are obstructions to a proposed evaluation by channel conversion. They do not give an exact value or prove nonuniqueness.

## 1. What doubling forces

The pairing polarizes squared flag distance. We use the [rank interpolation identities](strictness.md#1-geometric-assumptions-and-identities), including superadditivity against a midpoint sum, and the [four-point inequality](full-pairing.md#1-two-consequences-of-the-axioms)
$$
[A,C]-[A,D]-[B,C]+[B,D]\le d(A,B)d(C,D). \tag{2}
$$
Distinct blocks have zero pairing by (O5), additivity of the squared path norm, and the flag sum norm identity. For a path pair, taking two disjoint identical copies of each path and scaling by $1/\sqrt 2$ preserves their pairing. Indeed (O7) on the two equal scalar columns preserves the rank of the sum of their threshold spaces, and hence the intersection rank by modularity and the marginal laws. Use all thresholds and (O4). This fact does not presuppose (1).

First take two identical disjoint copies of a path pair $(R,S)$, writing $R_i,S_i$ for the copies. For arbitrary positive $a,b,c,d$,
$$
[aR_1\boxplus bR_2,cS_1\boxplus dS_2]=(ac+bd)[R,S]. \tag{3}
$$
The excess is nonnegative by superadditivity. It vanishes at $a=b=c=d=1$ by replication. With $c=d=1$ it is concave on $a+b=2$, since that segment follows metric interpolation. A nonnegative concave function vanishing at an interior point vanishes on the whole segment. Scale, then repeat on the other side. This proves (3).

## 2. Reciprocal weights force the product law

For the two possibly different pairs in (1) put
$$
R(u)=e^u X\boxplus e^{-u}Y,\qquad
S(u)=e^{-u}X'\boxplus e^uY',\qquad
g(u)=[R(u),S(u)]-[X,X']-[Y,Y'].
$$
Again $g\ge0$. Fix $u,v\in\mathbb R$. Apply (3) to the path pair $R(u),S(u)$ with
$$
(a,b,c,d)=(e^v,e^{-v},e^{-v},e^v).
$$
The left and right lists each have four disjoint blocks. Group the first copy of the $X$ block with the second copy of the $Y$ block, and the other two together. This regrouping is exact by (O5). The two new pairs have parameters $u+v$ and $u-v$. Cross terms vanish because the new blocks are disjoint. Superadditivity yields
$$
2g(u)\ge g(u+v)+g(u-v).
$$
A nonnegative midpoint-concave function on the whole real line is constant. Indeed any strictly decreasing step would continue decreasing by at least the same amount along its arithmetic progression, and a strictly increasing step works in the reverse direction.

We first evaluate this constant when $Y'=0$. Then $S(u)=e^{-u}X'$, so (2) applied to $(R(u),e^uX)$ and $(S(u),0)$ gives
$$
0\le g(u)\le d(R(u),e^uX)\|S(u)\|=e^{-2u}\|Y\|\|X'\|.
$$
The distance identity follows from the two-flag sum formulas and orthogonality of disjoint blocks. Letting $u\to+\infty$ and setting $u=0$ proves
$$
[X\boxplus Y,X']=[X,X']. \tag{4}
$$
By symmetry we can also remove a separate summand on the other side.

For general $Y'$ apply (2) to $(R(u),e^uX)$ and $(S(u),e^uY')$. By (4) the left side is exactly $g(u)$, since the two subtracted pairings are $[X,X']$ and $[Y,Y']$. The two distances are $e^{-u}\|Y\|$ and $e^{-u}\|X'\|$. Thus
$$
0\le g(u)\le e^{-2u}\|Y\|\|X'\|.
$$
The constant must again be zero. Setting $u=0$ proves (1). The same result applies to any finite number of blocks by induction. In particular the pairing of $n$ disjoint identical copies scales by $n$, even if the replication hypothesis was supplied only for doubling.

**Converse for two columns.** Given the other laws, (1) implies (O7) with any two columns and every replication datum. Indeed (1) adds the two variances and the covariance over blocks. Replicating the $j$th block $q_j$ times with scale $q_j^{-1/2}$ preserves those three quantities. Axiom (O3) therefore preserves all two-cut intersection ranks. Two nonzero proportional columns then give the desired sum-rank identity by modularity. Independent columns give a direct sum, and zero columns can be discarded. Thus the single scalar doubling test, the product isometry and the entire two-column replication law are equivalent here. This does not address arbitrary matrices with more columns.

## 3. Public context and a failure of the chain rule

For ordinary reports let $K(P,Q)=[P,Q]$. For a shared finite report $C$ we have
$$
\boxed{K((C,P),(C,Q))=H(C)+\sum_c\Pr(C=c)\,K(P_c,Q_c),} \tag{5}
$$
where $(P_c,Q_c)$ has the conditional joint law given $C=c$. Reports of the same joint law have the same pairing by relabeling after adjoining unused coordinates.

Take $n$ independent copies. In the context word keep the first $m_c=\max(0,\lfloor n\Pr(C=c)-n^{2/3}\rfloor)$ occurrences of each value $c$. If any are insufficient, replace the whole retained list by fresh pairs of the required conditional laws, using an independent finite uniform enlargement. Conditional on every context word the resulting list has the same product law. Thus it is independent of the context word. On success the order is known on both sides from the context, and the discarded positions have total size $o(n)$. Failure has probability $o(1)$ by Chebyshev. Each new report, including the context, has conditional entropy $o(n)$ given its old counterpart and conversely. The normalized distance changes by $o(1)$, hence so does the normalized pairing by (2). Apply (1) to the retained independent groups and the common context word, then divide by $n$ and use replication. This gives (5).

In particular $\Delta$ adds on independent products and averages in shared contexts. Write $K(P,Q\mid C)$ for the expectation in (5). The gap has two opposite expressions as a defect of a putative chain rule. For $G$ a function of $P$, define
$$
B(P,Q;G)=K(P,Q)-K(G,Q)-K(P,Q\mid G).
$$
Then $B((P,Q),Q;P)=\Delta(P,Q)$ exactly by nesting. In the other direction, bin $P^n$ against $Q^n$ at rate $H(P\mid Q)-o(1)$ by the [binning lemma](information.md#3-a-counting-lemma), retaining the uncorrected label $G_n$ so it is a function of $P^n$. We have $I(G_n;Q^n)=o(n)$ by the [error-bit comparison with a corrected independent uniform label](information.md#4-from-approximate-labels-to-exact-coordinates). Also $H(P^n\mid G_n,Q^n)=o(n)$ by the chain rule. Hence $K(G_n,Q^n)=o(n)$ by the [information bound](information.md). On each conditional law the chain distance estimate gives
$$
K(P,Q)\ge H(P)-H(P\mid Q)-\sqrt{H(P\mid Q)H(Q\mid P)} .
$$
Apply this on each $G_n$ cell and average by Cauchy's inequality. Together with the mutual information upper bound it gives $K(P^n,Q^n\mid G_n)=nI(P;Q)+o(n)$. Consequently
$$
\lim_{n\to\infty}\frac{B(P^n,Q^n;G_n)}n=-\Delta(P,Q).
$$
For the AND pair the [strict deficit](strictness.md) therefore forces both signs of the chain-rule error, even allowing a vanishing error per trial in a proposed universal one-sided rule.

## 4. Cancellation of catalysts

Take two parties holding $P^n$ and $Q^n$, together with an independent catalyst pair $(C_n,D_n)$. Allow independent private randomness and local processing. Suppose the output consists of a pair $L_n,R_n$ together with a returned copy of the catalyst having its initial joint law and independent of the output pair. By [data processing](full-pairing.md#1-two-consequences-of-the-axioms) and (1),
$$
K(L_n,R_n)+K(C_n,D_n)\le nK(P,Q)+K(C_n,D_n).
$$
The catalyst cancels exactly, with no entropy restriction. Thus the mutual information rate $I(P;Q)$ cannot be preserved while reducing the residual conditional dependence to $o(n)$ given a deterministic common report $W_n$ of the outputs whenever $\Delta(P,Q)>0$. Indeed
$$
K(L_n,R_n)\ge H(W_n)=I(L_n;R_n)-I(L_n;R_n\mid W_n).
$$
This applies to the AND pair. It also excludes approximate outputs at total variation distance $o(1)$ from the claimed independent product laws when their joint log alphabet sizes are $O(n)$. Couple to coincide except on an $o(1)$ event and use conditional entropy and (2).

If $H(C_n)+H(D_n)=O(n)$, allow also a public interactive transcript $F_n$ with $H(F_n)=o(n)$. Write $L=(P^n,C_n)$ and $R=(Q^n,D_n)$. At a fixed transcript and fixed inputs the consistency conditions on the two private seeds separate, since each sent message depends only on the sender's own input, seed and preceding messages. The conditional seed laws therefore factor, with each depending only on that side's input and the transcript. Outputs are obtainable by separate local channels from $(L,F_n)$ and $(R,F_n)$. By (2) and the chain law,
$$
K((L,F_n),(R,F_n))-K(L,R)
\le\sqrt{H(F_n)H(R,F_n)}+\sqrt{H(L)H(F_n)}=o(n).
$$
The same obstruction survives. All stochastic experiments above may be taken finite with rational laws, as in the original report framework.

## What remains undetermined

The channel laws alone do not give uniqueness. If one full assignment exists, every mixture $(1-\theta)K+\theta I$ for $0\le\theta\le1$ has the same independent-product law, common-context formula, data processing, nested normalization, independence and information bounds. They differ on the AND pair by strictness. These scalar mixtures need not be rank pairings. In particular $I$ itself violates the geometric strictness theorem. Resolving the value still requires information beyond these channel identities, or actual different full assignments. The arguments are written proofs with no Lean verification here.
