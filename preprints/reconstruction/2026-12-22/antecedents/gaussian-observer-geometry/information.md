# How much can two flags have in common?

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Local research note · 19 December 2026 · Written argument under explicit hypotheses**

A report $P$ is a partition of a finite uniform sample space. Write $F_P$ for the flag of its positive unit-time indicator. Use bits throughout, dividing squared distances and rank pairings in natural units by $\log 2$. Put

$$
[P,Q]=\frac{H(P)+H(Q)-d(F_P,F_Q)^2}{2}.
$$

Let $G$ be any deterministic common report of $P,Q$ and $J=(P,Q)$ their joint report. Under the assumptions below,

$$
\boxed{\frac{I(P;Q)+H(G)}{2}\ \le\ [P,Q]\ \le\ I(P;Q).}
$$

If $P,Q$ are conditionally independent given $G$, this forces

$$
[P,Q]=H(G),\qquad d(F_P,F_Q)^2=H(P\mid G)+H(Q\mid G).
$$

Indeed $I(P;Q)=H(G)+I(P;Q\mid G)$. Also, zero pairing of positive indicators is equivalent to ordinary independence of the reports. This argument does not establish independence of all matrix constructions. These deductions have no Lean verification here and imply no unrestricted existence or priority claim.

## 1. Assumptions

* On each chain of nested reports weighted paths have their entropy metric. In particular $\|F_P\|^2=H(P)$ and $d(F_P,F_J)^2=H(J)-H(P)$ when $J$ refines $P$. Linear interpolation of entropy quantiles on one chain maps to metric interpolation of the flags.
* The flag distance is a metric with the squared midpoint inequality. Testing a flag sum against a third flag is superadditive for the rank pairing.
* The upper bound uses every finite partition on arbitrarily many independent copies of the support, rank-preserving equivariance under every permutation of the finite product outcomes, and flag addition on disjoint supports. Reports on separate coordinate blocks add to their joint report. Copying a pair by a change of coordinate names preserves its pairing.

These conditions use the chain, relabeling and disjoint addition laws of [Ulam.ai, §§2–4](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=7) and the [rank interpolation argument, §§1–2](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md). For flags $U,V$ their two-flag interpolation has midpoint $M$ with

$$
\|M\|^2=(\|U\|^2+\|V\|^2)/2-d(U,V)^2/4.
$$

Combined with $d(W,M)^2\le(d(W,U)^2+d(W,V)^2)/2-d(U,V)^2/4$, this gives $2\langle W,M\rangle\ge\langle W,U\rangle+\langle W,V\rangle$. Scaling gives superadditivity for $U\boxplus V=2M$. We use the norm identity here. We assume no simultaneous classical realization of three flags. Matrix replication (O7) is unnecessary.

## 2. Lower bound on a single support

Interpolate halfway between $G$ and $J$, giving a flag $Z$. Each of $P,Q$ lies on a chain with these endpoints. In entropy coordinates the difference between either intermediate indicator and the interpolant has absolute value $1/2$ on the interval of length $H(J)-H(G)$ and vanishes elsewhere. Thus

$$
d(F_P,Z)^2=d(F_Q,Z)^2=\tfrac14(H(J)-H(G)).
$$

Triangle inequality gives $d(F_P,F_Q)^2\le H(J)-H(G)$. Substitute $I(P;Q)=H(P)+H(Q)-H(J)$. Taking $G$ constant gives nonnegativity for every pair, including reports of different entropies.

## 3. A counting lemma

Let $(S,Y)$ be finite random variables. For $m$ independent copies and $h=H(S\mid Y)>0$, put $\delta_m=m^{-1/4}$. Suppose $K_m\le 2^{m(h-\delta_m)}$ for all sufficiently large $m$. There is a deterministic label $b(S^m)$ in $K_m$ bins whose joint law with $Y^m$ is within $o(1)$ in total variation of the product of the uniform bin law and the law of $Y^m$. For $h=0$ use one bin.

This is an elementary case of [output statistics of random binning](https://arxiv.org/abs/1203.0730). Here is the proof for this rate sequence.

Assign independent uniform labels to the possible $S$-words, once for all values of the side information. At a fixed side word discard atoms of conditional mass above $\tau=2^{-m(h-\delta_m/2)}$ and denote their total mass by $e$. For the retained masses $p_s$ the variance of the mass in one bin is at most $\sum_s p_s^2/K_m\le\tau/K_m$. Thus the expected sum of absolute deviations from uniform is at most $\sqrt{K_m\tau}+2e$, including discarded mass and its effect on the mean. Averaged over side words, the discarded fraction tends to zero by Chebyshev applied to the average of the independent variables $-\log_2 p_{S|Y}(S_i\mid Y_i)$. Their variance is finite and $m\delta_m^2\to\infty$. Also $K_m\tau\to0$. Some deterministic labeling therefore works.

## 4. From approximate labels to exact coordinates

Let the original uniform support have $N>1$ outcomes. The one-outcome case is immediate. For $m$ copies abbreviate $P^m,Q^m$ by $P_m,Q_m$. Choose integers $k,\ell$ by rounding $m(H(P)-\delta_m)/\log_2 N$ and $m(H(Q\mid P)-\delta_m)/\log_2 N$ down, clipping at zero. Then $k+\ell\le m$ since $H(P,Q)\le\log_2 N$.

Apply the lemma twice. The first label $U_0(P_m)$ has $N^k$ bins and is nearly uniform. The second label $W_0(Q_m)$ has $N^\ell$ bins and is nearly uniform independently of $P_m$. Applying the deterministic map $U_0$ to the side information cannot increase total variation, so the joint label is within $\varepsilon_m=o(1)$ of uniform.

Each of the $N^{k+\ell}$ cells should contain exactly $N^{m-k-\ell}$ individual outcomes. Move surplus outcomes to deficient cells. This changes the joint label on just the total variation fraction of outcomes. Call the corrected labels $U,W$. Numbering within each cell gives a third label $Z$ such that $(U,W,Z)$ is a permutation of the $m$-fold uniform product, in blocks of $k,\ell,m-k-\ell$ copies. Empty blocks are constant.

After correction $U$ need no longer be a function of $P_m$, and $W$ need no longer be a function of $Q_m$. What survives is

$$
H(U\mid P_m)\le 1+\varepsilon_m k\log_2 N=o(m),\qquad
H(W\mid Q_m)\le 1+\varepsilon_m\ell\log_2 N=o(m).
$$

Record one error bit and the corrected label only on error. Since $H(U)=mH(P)-o(m)$, also $H(P_m\mid U)=o(m)$.

## 5. From counting to distances

For any reports $L,R$, pass through their joint report and use the chain distances to obtain

$$
d(F_L,F_R)\le\sqrt{H(R\mid L)}+\sqrt{H(L\mid R)}.
$$

It follows that $d(F_U,F_{P_m})=o(\sqrt m)$. All relevant norms are $O(\sqrt m)$, so the reverse triangle inequality and the difference of squares give

$$
[Q_m,U]=[Q_m,P_m]+o(m).
$$

Applying the same chain estimate to $W,Q_m$ gives $d(F_W,F_{Q_m})^2\le H(Q_m\mid W)+o(m)$, hence $[Q_m,W]\ge H(W)-o(m)=mH(Q\mid P)-o(m)$.

Superadditivity on disjoint blocks in both arguments gives

$$
[P_m,Q_m]\ \ge\ \sum_{i,j=1}^m[P^{(i)},Q^{(j)}]\ \ge\ m[P,Q].
$$

Here the superscripts denote individual copies. Each diagonal term is preserved by relabeling and every other term is nonnegative by §2. Relabel all reports together by the permutation in §4, carrying $Q_m$ along with $U,W,Z$. The latter three are now separate coordinate blocks and the pairings are unchanged. Write $T$ for the full outcome. Since $Q_m$ is coarser than $T$,

$$
\begin{aligned}
mH(Q)=[Q_m,T]&\ge[Q_m,U]+[Q_m,W]+[Q_m,Z]\\
&\ge m[P,Q]+mH(Q\mid P)-o(m).
\end{aligned}
$$

Divide by $m$ and pass to the limit. This proves the upper bound. Every report used has finite support.

## 6. When the question depends on the answer

Let $X$ be a context of $k$ fair bits and $B,C$ two fresh independent fair bits. A rule $f$ chooses one of $B,C,B\oplus C$ at each value of $X$. Let $P_f$ report both $X$ and the answer to the chosen question. Put $p=\Pr(f(X)\ne g(X))$.

The common report $G$ keeps $X$ and reveals the extra answer exactly on the contexts where the choices agree. Given $G$, the two reports are conditionally independent. On agreement they are determined, and on disagreement the two different binary questions are independent. Thus

$$
\boxed{[P_f,P_g]=k+1-p,\qquad d(F_{P_f},F_{P_g})^2=2p.}
$$

Here the probability counts **different choices of question**, even if their numerical answers happen to agree. For $k$ context bits the squared metric is twice the normalized Hamming distance on $3^{2^k}$ rules. With one context bit the nine rules form the $3\times3$ grid in the local [conditional grid note](../../../../gaussian-flags/conditional-grid/Conditional.md). Each row and column is a tripod of arm length $1/2$.

### Direct proof on one finite support

No large products are needed for this example. The joint report has entropy $k+1+p$ and the common report has entropy $k+1-p$, so §2 gives the upper bound $2p$ on squared distance. Choose $u(x)=g(x)$ whenever $f(x)\ne g(x)$, and a question different from $f(x)$ elsewhere. The reports $P_f,P_u$ choose different questions everywhere. Their two answers together with $X$ are independent coordinates after a permutation within each context.

Writing their answer bits as $B',C'$, disjoint addition gives $F_{P_f}=F_X\boxplus F_{B'}$ and $F_T=F_{P_f}\boxplus F_{C'}$, where $T$ is the full report. Testing against $P_u$ gives $k\le [P_u,P_f]\le [P_u,T]-[P_u,C']=k$ by superadditivity, nonnegativity and the chain law. Thus $F_{P_f},F_{P_u}$ have squared distance two. Their common midpoint must be the midpoint of $F_X,F_T$, since each has squared distance $1/2$ from it. The same squared distance holds for $P_g$. The midpoint inequality now yields

$$
d(F_{P_g},F_{P_f})^2+d(F_{P_g},F_{P_u})^2\ge2.
$$

The two upper bounds are $2p$ and $2(1-p)$. Each is forced to equality.

### More than two fresh coins

For a uniform binary vector $Y$ independent of $X$, let $P_F$ reveal $X$ and the values of linear forms with row space $F_X$ on $Y$. Here $F_X$ denotes a binary row space, separate from the flag notation above. The row spaces and their ranks may vary with context. The report of $X$ and the intersection readings $F_X\cap G_X$ is common to $P_F,P_G$. Conditional on it, extending an intersection basis separately on the two sides supplies independent residual coordinates. The general bound therefore gives

$$
[P_F,P_G]=H(X)+\mathbb E\dim(F_X\cap G_X).
$$

This last deduction uses the full support and product hypotheses of §§1–5. A model limited to linear reports need not have the intervening partitions or the permutations used in this proof.
