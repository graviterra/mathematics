# Keeping part of both reports

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Local research note · 20 December 2026 · Written argument**

For independent fair bits $Z,W$ put $X=Z\land W$, $h=H_2(1/4)$ and $k=[X,Z]$. Here brackets mean the rank pairing of positive unit indicator flags, in bits. We strengthen the [earlier lower bound](full-pairing.md) under exactly its unrestricted hypotheses. In combination with [the upper bound](strictness.md),
$$
 \boxed{0.20222884840 < k \le h/2-1/8 = 0.2806390622\ldots.}
$$
This is a necessary interval. Its endpoints are not claimed to be sharp.

The proof has two applications. With many marking levels it improves the lower bound on the pairing of disjoint quarter events. A single marking level suffices to strengthen the second inequality of the [four-outcome argument](four-point.md). That application gives the displayed bound for $k$.

## 1. Mark both strings

Let $A,B$ single out two different outcomes among the four, with $\ell=[A,B]$. Their joint entropy is $j=3/2$. We will show
$$
 \ell>0.06660088. \tag{1}
$$
Use $m$ independent copies, writing the strings as $A_m,B_m$. On each string separately take the nested deterministic marking functions of [§4 of the first proof](full-pairing.md). For $0<u_1<\cdots<u_N<1/4$, each level retains the history of all coarser levels and marks $(1/4-u_i)m$ ones. The label records the weight. If the weight differs from $m/4$ by more than $m^{2/3}$ the whole string is recorded instead. Take $m$ through multiples clearing the denominators. Write $D_i$ for the label on $A_m$, $G_i$ for the label on $B_m$, and $R_i=(D_i,G_i)$. Set $R_0=(A_m,B_m)$.

Fix a level, omit its subscript and write $u=u_i$. Put
$$
 w=3/4+u,\quad r=1/2+2u,\quad
 b=wH_2(u/w),\quad a=rH_2(u/r),\quad
 d=rH(u/r,u/r,1-2u/r).
$$
Here $H$ denotes Shannon entropy of the probability vector in parentheses. The one-sided count in (5) of the earlier proof gives
$$
 H(A_m\mid D)=mb+o(m),\qquad
 H(A_m\mid B_m,D)=m(1/2+u)H_2\big(u/(1/2+u)\big)+o(m)
$$
and the same with $A_m,D$ and $B_m,G$ exchanged. We need
$$
 H(A_m,B_m\mid R)=md+o(m),\qquad
 H(A_m\mid R),\ H(B_m\mid R)\ \le ma+o(m). \tag{2}
$$
The last two bounds follow by counting. On the typical branches the two sets of marks are disjoint, leaving $rm$ available positions with $um+O(m^{2/3})$ ones for either word.

**Why the joint entropy has the asserted value.** Choose an independent uniform index $I$ in $1,\dots,m$. In this paragraph $A_I$ and $B_I$ denote individual letters at that index. Let $\mathcal F$ record $I,R$ and both words strictly before $I$. Denote the conditional chances of $A_I=1,B_I=1$ given $\mathcal F$ by $p,q$ respectively. Write $M_A,M_B$ for the marked sets, taking the corresponding set empty when the entire word was recorded instead.

First give the observer all of $B_m$ as well, and write $\widehat p$ for the resulting conditional chance of $A_I=1$. On $I\in M_A$ it is one, and on $B_I=1$ it is zero. The event $E=\{I\notin M_A,\ B_I=0\}$ has probability $1/2+u+o(1)$ and the mean of $\widehat p$ there tends to $\alpha=u/(1/2+u)$. The entropy chain rule gives
$$
 \mathbb E H_2(\widehat p)=m^{-1}H(A_m\mid B_m,D)
 =(1/2+u)H_2(\alpha)+o(1).
$$
Thus the conditional Jensen gap on $E$ tends to zero. Since $H_2''(x)\le-4/\log 2$ in the interior, the conditional variance tends to zero as well. So $\widehat p$ differs from $\mathbf 1_{\{I\in M_A\}}+\alpha\mathbf 1_E$ by $o(1)$ in mean absolute value.

Take conditional expectations given $\mathcal F$ and do the same for the other word. On positions unmarked by both we obtain
$$
 p=\alpha(1-q)+o_{L^1}(1),\qquad q=\alpha(1-p)+o_{L^1}(1).
$$
Since $\alpha<1$, both $p$ and $q$ converge there in mean to $\alpha/(1+\alpha)=u/r$. On either set of marks the pair is determined. The unmarked fraction tends to $r$. The entropy chain rule for the pair, disjointness and bounded continuity of entropy now give
$$
 m^{-1}H(A_m,B_m\mid R)=\mathbb E H(p,q,1-p-q)=d+o(1).
$$
This proves (2). The argument does not assume independent marking histories.

## 2. A bound on the joint test

Draw $A_m'$ independently of $A_m$ conditional on $R$, from the same conditional law. They share $D$. Define
$$
 Q=u/w,\qquad \rho=Q^2w/r,\qquad
 f=\frac w2 H(\rho,Q-\rho,Q-\rho,1-2Q+\rho).
$$
Then $H(A_m,A_m'\mid D)\le 2mf+o(m)$. Indeed, on the typical branch for $A_m$ choose a position uniformly outside $M_A$. Given $R$ and the position, the conditional chance that $A_m$ has a one there vanishes on $M_B$. Its overall mean tends to $Q$, and the position is outside both marked sets with probability $r/w+o(1)$. Thus its second moment, the overlap probability for two resampled words, is at least $\rho-o(1)$ by Cauchy. Subadditivity on the unmarked positions and the decrease of joint binary entropy with overlap above $Q^2$ prove the claim as in [the earlier overlap estimate](full-pairing.md). The atypical branch of $A_m$ is fully revealed by $D$.

For clarity, a small refinement of that estimate is useful. Let $B_0=H(A_m\mid D)$ and $F_0=H(A_m,A_m'\mid D)$. If $F_0>0$, interpolate from $D$ to $(A_m,A_m')$ at fraction $B_0/F_0$. The chain law puts both $A_m,A_m'$ at squared distance $B_0-B_0^2/F_0$ from that point. By triangle inequality,
$$
 d(A_m,A_m')^2\le 4(B_0-B_0^2/F_0)
 \le 2m(2b-b^2/f)+o(m).
$$
If $F_0=0$ the distance is zero. The [resampling argument in §3](full-pairing.md) applies with $R$ containing $D$. In that argument the two joint reports are $(R,A_m),(R,A_m')$ and the squared distance between them is $2H(A_m\mid R)$. Thus
$$
 [A_m,R]\ge mh-m\sqrt{a(2b-b^2/f)}-o(m).
$$
The argument for $B_m$ is identical.

## 3. The resulting bound on disjoint quarters

Use $z_i=2\sqrt{a_i(2b_i-b_i^2/f_i)}$ and $z_0=d_0=0$. For $S=A_m\boxplus B_m$ we have
$$
 \|S\|^2=2m(h+\ell),\quad [S,R_i]\ge m(2h-z_i)-o(m),\quad
 H(R_i)=m(j-d_i)+o(m).
$$
Apply [the chain test of §5](full-pairing.md) with
$$
 s_i=(z_i-z_{i-1})/(d_i-d_{i-1}),\qquad c=(2h-z_N)/(j-d_N).
$$
If $0\le s_1\le\cdots\le s_N\le c$ then
$$
 2(h+\ell)\ge E=(j-d_N)c^2+\sum_{i=1}^N (d_i-d_{i-1})s_i^2.
$$
Indeed take the weighted sum of the $R_i$ with coefficients $s_1,s_2-s_1,\ldots,s_N-s_{N-1},c-s_N$. Its squared norm is $mE+o(m)$ by the chain law, and its pairing with $S$ is at least $mE-o(m)$ by telescoping. Use nonnegative squared distance and divide by $m$.

Take $N=64$, $u_i=(i/64)^2/5$. The same rational interval method as in [the one-sided proof](full-pairing.md) gives

| Quantity | Lower | Upper |
|---|---:|---:|
| $s_1$ | 1.01961613 | 1.01961614 |
| Smallest successive slope increase | 0.00036056 | 0.00036057 |
| $s_N$ | 1.10282741 | 1.10282742 |
| $c$ | 1.10364737 | 1.10364738 |
| $E$ | 1.75575801847 | 1.75575801848 |
| $E/2-h$ | 0.06660088477 | 0.06660088478 |

This proves (1). By itself it gives $k>0.20108256$ via the four-point estimate (3) of the earlier proof.

## 4. A sharper second inequality for the four-outcome test

Use the notation and rational parameters of [§3 of the four-outcome argument](four-point.md). Here $w=1.21$ and $u=0.1242$ refer to the coefficients in $Q_2$. Choose **one** level with marking parameter $v=1/160$ in place of $u_i$ in §§1–2. Denote its entropy and cost there by $d,z$. Let $R$ be the corresponding report, $J_m=(A_m,B_m)$, and $P_m,T_m$ the $m$-copy balanced and full reports of the four-outcome test. Put
$$
 L=(w-\eta)J_m\boxplus\eta R,\qquad \eta=157/10000 .
$$
We need the inequality $[P_m,L]\le w[P_m,J_m]$. Here is a general justification that avoids assuming additivity against a weighted chain.

If $R$ is coarser than $J$, let $L=(w-\eta)J\boxplus\eta R$ with $0\le\eta\le w$. For $n$ independent copies, (O7) applies to the weighted path itself and a test report $P$. Their unnormalized pairing multiplies by $n$. The sum of the path copies is $(w-\eta)J^n\boxplus\eta R^n$ by the product path definition. As in [the data processing proof](full-pairing.md), use binning to replace $J^n$ within $o(\sqrt n)$ in distance by $K=(R^n,D)$, with $D$ an exactly independent uniform label relative to $R^n$. In particular, $K=R^n\boxplus D$. In the two-coordinate splitting
$$
 ((w-\eta)K\boxplus\eta R^n)\boxplus\eta D=wK .
$$
Indeed $K$ has scores given by the sum of the two independent-coordinate scores on the two-flag grid. Both successive sums use nonnegative combinations of those same scores, hence their cuts are upper sets on that grid. Equivalently these are ordinary product paths on disjoint blocks. Test against $P^n$. The $D$ term has nonnegative pairing, and changing $K$ back to $J^n$ costs $o(n)$ by the Lipschitz property of the flag sum and polarization. Divide by $n$ to prove $[P,L]\le w[P,J]$ for arbitrary $P$. This auxiliary limit is taken for each fixed $m$.

Now compare $A_m\boxplus B_m$ to $L\boxplus uP_m$ in (3) of the four-outcome proof, using the full report $T_m$ of squared norm $2m$. The chain law gives
$$
 m^{-1}\|L\|^2=jw^2-(2w\eta-\eta^2)d+o(1),\qquad
 m^{-1}[L,T_m]=jw-\eta d+o(1).
$$
By §2 the cross pairing divided by $m$ is at least $2wh+2uk-\eta z-o(1)$. The internal cross term in the second norm divided by $m$ is at most $2uwe$ by the preceding paragraph. Substitute, divide the whole inequality by $m$ and take the limit. With $\alpha=2h-jw-u$ this yields
$$
 Q_2\ge g_2,\qquad
 g_2=\eta\left((2w+\alpha)d-2z-\eta d(1-d/2)\right).
$$
Rational interval evaluation as above gives
$$
 0.09728135492308<d<0.09728135492309,\qquad
 0.10085348446592<z<0.10085348446593,
$$
$$
 0.00002288038437<g_2<0.00002288038438 .
$$
Consequently $C(h)+Dk=Q_1+Q_2+\lambda Q_3\ge g_2$ with the same $C(h)$ and $D$ as in the four-outcome certificate. This gives $k>0.20222884840$. Any independent lower bound on $Q_1$ at the same parameters can be added to $g_2$ before dividing by $D$.

All arguments are in writing. The interval calculations check the finite substitutions only.
