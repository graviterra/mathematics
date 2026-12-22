# A four-outcome lower bound for the AND pairing

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Local research note · 20 December 2026 · Written proof**

Let $Z,W$ be independent fair bits and $X=Z\land W$. Under the unrestricted partition and rank hypotheses of [the full pairing argument](full-pairing.md), the rank pairing of positive unit indicators, in bits, satisfies
$$
\boxed{k=[X,Z]>0.20222376221.}
$$
The proof compares two ways of grouping the same four outcomes. It needs no numerical estimates on the other pairings. The use of unrestricted supports enters through the conditional independence rule in [(2) of the full pairing argument](full-pairing.md#1-two-consequences-of-the-axioms).

## 1. The four outcomes

Write reports for their flags. Name the outcomes $a,b,c,d$, and let $A,B$ single out $a,b$ respectively. Let $J_{ij}$ distinguish $i$ and $j$ individually and merge the other two outcomes. Set
$$
\begin{array}{c|ccc}
&\text{balanced report}&\text{first refinement}&\text{second refinement}\\ \hline
&P=ac\mid bd&U=J_{ac}&V=J_{bd}\\
&P'=ad\mid bc&U'=J_{ad}&V'=J_{bc}.
\end{array}
$$
Put $J=J_{ab}$ and let $T$ be the full report. Singleton, balanced and three-cell reports have entropies $h=2-\tfrac34\log_2 3$, $1$ and $j=3/2$ respectively.

By permutation symmetry every singleton paired with any balanced report gives $k$. Write
$$
\ell=[A,B],\qquad p=[U,U'],\qquad e=[U',P]=[J,P].
$$
Any two three-cell reports sharing exactly one singleton pair to $p$. A three-cell report and a balanced report it does not refine pair to $e$.

Given $P$, only one of $U,V$ varies on either cell. Conditional independence, using rule (2) cited above, and the entropy law for nested reports give
$$
[U,V]=[U,P]=1,\qquad [A,V]=[A,P]=k,\qquad [B,U]=[B,P]=k.
$$
The same identities hold with primes on $P,U,V$. In particular $d(U',V')=1$.

For any flags $L,M$, twice their midpoint $L\boxplus M$ has squared norm $\|L\|^2+\|M\|^2+2[L,M]$. Testing this sum against a third flag gives at least the sum of the two pairings. By [(1) of the full pairing argument](full-pairing.md#1-two-consequences-of-the-axioms) with the other pair $T,0$,
$$
0\le d(L,M)^2-\tfrac12([L,T]-[M,T])^2. \tag{3}
$$

We will also use exact addition against $T$. Let $\bar T$ be the constant negative unit quantile on this support. Its pairing with every report $D$ above is $-H(D)$, and $T\boxplus\bar T=0$ by the chain law. For any sum $L$ of nonnegative multiples of reports, superadditivity against $T$ and $\bar T$ gives lower bounds that cancel. Since $[L,T]+[L,\bar T]\le0$, both bounds are exact. In particular
$$
[L,T\boxplus P']=[L,T]+[L,P'].
$$
Indeed the reverse inequality to superadditivity follows by testing $\bar T\boxplus(T\boxplus P')=P'$ against $L$. This last flag identity is addition of quantiles on one chain.

## 2. A test using both groupings

For $t>0$ put $S=A\boxplus tV$, $S'=B\boxplus tU$ and $\delta=d(S,S')$. Expand the norms and bound the cross pairing from below by $\ell+2th+t^2$. Then
$$
\delta^2\le 2(h-\ell)+t^2-4t(h-k).
$$
The permutation $(a\,b)(c\,d)$ swaps $S,S'$ and also $U',V'$. Applying the four-point inequality (1) to these two pairs gives
$$
2([S,U']-[S,V'])\le\delta.
$$
Since $[S,U']\ge h+tp$, we get $[S,U']+[S,V']\ge 2h+2tp-\delta/2$.

For the upper bound, $U'\boxplus V'=T\boxplus P'$. Both sides have squared norm $5$, and their cross pairing is at least $j+j+1+1=5$ by the chain law and superadditivity. Also $T=P\boxplus P'$ since $P,P'$ are independent coordinates after relabeling. Consequently
$$
\begin{aligned}
[S,U']+[S,V']&\le [S,T]+[S,P']\\
&\le 2[S,T]-[S,P]\\
&\le 2(h+jt)-(k+t).
\end{aligned}
$$
Comparing the two estimates yields $\delta/2\ge k-2t(1-p)$. For any $y>0$, use $\delta^2\ge4y\delta-4y^2$ to conclude
$$
Q_1=2(h-\ell)+t^2-4t(h-k)-8y\big(k-2t(1-p)\big)+4y^2\ge0.
$$

## 3. Eliminate the other three pairings

Take positive $w,u,s,r,x$. Apply (3) to $A\boxplus B$ and $wJ\boxplus uP$. The cross pairing is at least $2wh+2uk$, so
$$
Q_2=2h+2\ell+jw^2+u^2+2wu e-4wh-4uk-\tfrac12(2h-jw-u)^2\ge0.
$$
Next use $sU\boxplus rU'$ and $xA\boxplus P$. Both refinements reveal $A$, giving cross pairing at least $s+re+xh(s+r)$. Thus
$$
Q_3=j(s^2+r^2)+2srp+x^2h+1+2xk
-2\big(s+re+xh(s+r)\big)-\tfrac12\big(j(s+r)-1-xh\big)^2\ge0.
$$

Choose
$$
\lambda=\frac{wu}{r},\qquad y=\frac{swu}{8t}.
$$
In $Q_1+Q_2+\lambda Q_3$ the coefficients of $\ell,e,p$ are respectively $-2+2$, $2wu-2\lambda r$ and $-16yt+2\lambda sr$. All vanish. We have obtained
$$
0\le C(h)+Dk,\qquad D=4t-8y-4u+2\lambda x,
$$
where $C(h)$ is the same sum evaluated at $\ell=e=p=k=0$.

For a rational certificate take
$$
(t,w,u,s,r,x)=(1.1983,1.21,0.1242,2.2676,1.1483,1.8587).
$$
Substitution gives
$$
\begin{aligned}
-0.909708296696365&< C(h)<-0.909708296696363,\\
4.498523253410908&< D<4.498523253410910.
\end{aligned}
$$
For an integer check use $0.8112781244591328<h<0.8112781244591329$. This follows from $h=5/4-3\log(3/2)/(4\log 2)$ by enclosing each $\log z$, with $v=(z-1)/(z+1)$, between $2\sum_{i=0}^{24}v^{2i+1}/(2i+1)$ and that sum plus $2v^{51}/(51(1-v^2))$. The polynomial $C$ has derivative between $-5.58$ and $-5.57$ on this interval, so evaluating the two rational endpoints suffices. Even the two upper endpoints for $C,D$ give $C+0.20222376221D<-2.4\cdot10^{-12}$. This proves the claim.

The bound is necessary. Sharpness and uniqueness of the unrestricted pairing remain open in this argument. No Lean verification is claimed.
