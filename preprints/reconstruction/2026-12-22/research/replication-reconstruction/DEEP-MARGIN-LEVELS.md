# How many score levels are needed to attain the largest missed margin?

**Graviterra** · Independent composition

[Sharp rounding bound](MARGINS.md) · [Probe levels](CHANNELS.md) · [One-root geometries](ONE-ROOT.md)

Take $d\ge2$ real probes, a root $z$, and $m\ge1$ rivals. Use the
[margin convention](MARGINS.md#1-sharp-bound). Each row $v_i$ is the
rival's score minus the root's score, across the $d$ probes. Set
$$
 F(w)=\max_i v_i\cdot w,\qquad
 \gamma_\infty=-\min_{w\in P_d} F(w),\qquad
 \gamma_N=-\min_{q\in Q_{d,N}} F(q),
$$
where $P_d$ is the probability simplex and $Q_{d,N}$ consists of all
word frequencies through the positive integer budget $N$. Write
$$
 R=\max_i(\max v_i-\min v_i)>0,\qquad
 k=\min(N,\lfloor d/2\rfloor),\quad
 \rho=\frac{k(d-k)}{dN}.
$$
The largest possible loss $\gamma_\infty-\gamma_N$ is $R\rho$. Here and in the level optimization we allow the number of rivals to vary. With fewer than $\binom dk$ rivals the equality pattern is impossible.

**Theorem 1.** Require the root to be hidden at $N$ and capable of a
strict win later, so $\gamma_N\le0<\gamma_\infty$. Require every
singleton to be closed in the limiting geometry. The fewest distinct
score levels per probe permitting the **full loss** $R\rho$ are

| Parameters | Minimum number of levels |
|---|---:|
| $d=2$ or $N\le\lceil d/2\rceil$ | 3 |
| $d=3$ and $N>2$ | 4 |
| $d\ge4$ and $N>\lceil d/2\rceil$ | 5 |

A level count is a bound on the number of different scores in each
individual probe, including the root. Spacings may vary by probe.
Every bound is attained with nonnegative integer scores, every rival
already a unique winner by $N$, exactly one rooted circuit at $N$, and
the identity closure at $N+1$. At equality $\gamma_N$ must actually be
**strictly negative**, even with arbitrarily many levels.

In the five-level regime, four levels approach the bound arbitrarily
closely. Three levels leave a positive gap quantified in Section 3.
Section 4 proves a different restriction. Losing even a fixed positive
fraction of the maximum requires exponentially many rivals in
$\min(N,d-1)$, with matching exponential order. Section 5 exhibits such
a loss with only three levels and a single temporary implication.

These are written results. The scores and counts are finite and the
tests concatenate freely. We divide all scores by $R$ in the proofs
and so take $R=1$ unless explicitly restored.

## 1. A restriction from the shorter denominators

Suppose $\gamma_\infty-\gamma_N=\rho$. Write $\eta=-\gamma_N$, so
$\gamma_\infty=\rho-\eta$. By the
[equality argument for rounding](MARGINS.md#1-sharp-bound), an optimal
frequency has the form
$$
 w=\frac{h+(t/d)\mathbf1}{N},\qquad
 h\in\mathbb Z_{\ge0}^d,\qquad
 \sum_i h_i=N-t,\qquad t(d-t)=k(d-k),\quad 1\le t\le N .
 \tag{1}
$$
In particular $d\ge2t-1$. Moreover
$\operatorname{TV}(w,q)=\tfrac12\|w-q\|_1\ge\rho$ for **every**
$q\in Q_{d,N}$, since $F(q)-F(w)\ge\rho$ and each row has range at
most one. For every $t$-element set $T$ the table contains the row
$$
 v_T=\mathbf1_T+\left(\eta-\frac{h(T)+t}{N}\right)\mathbf1,
 \qquad h(T)=\sum_{i\in T}h_i .
 \tag{2}
$$
Indeed at $(h+\mathbf1_T)/N$ the full variation bound must be attained
by a row at its maximum on $T$ and minimum off $T$.

**Lemma.** Every $w$ of the form (1) at distance at least $\rho$ from
all of $Q_{d,N}$ satisfies $|\operatorname{supp}h|\le t$.

**Proof.** Suppose more than $t$ coordinates of $h$ are positive.
Put $M=N-t>t$. First use the shorter word $q=h/M$. Since
$w=(M/N)q+(t/N)\mathbf1/d$, its distance condition gives
$$
 \sum_i\min(h_i/M,1/d)\ \le\ t/d .
 \tag{3}
$$
Here we used $\operatorname{TV}(p,q)=1-\sum_i\min(p_i,q_i)$.
If $M\le d$ every positive coordinate contributes $1/d$, a
contradiction. Thus $M>d$.

Next take any $(t-1)$-set $J$ and use the word
$q=(h+\mathbf1_J)/(N-1)$. We have
$$
 N(N-1)(q_i-w_i)=h_i+N\mathbf1_J(i)-(N-1)t/d .
 \tag{4}
$$
There cannot be $t$ or more nonnegative entries on the right.
Indeed the total magnitude of the negative entries would then be
at most $(d-t)(N-1)t/d$. This inequality is strict if fewer than
$d-t$ entries are negative. If exactly $d-t$ are negative, at least
one has $h_i>0$ by our supposition, again making the inequality
strict. Both cases violate the distance bound.

All $t-1$ positions of $J$ are strictly positive in (4). It follows
that these are the only positive entries. In particular $t\ge2$,
since the entries sum to zero and the distance is positive. Summing
over $J$ and using $\operatorname{TV}(w,q)\ge\rho$ gives
$$
 d\,h(J)\ \ge\ (d-t)M-t(t-1).
 \tag{5}
$$
Let $a$ count indices with $h_i\ge M/d$. There is at least one, and
(3) implies $a\le t$ and that the other indices carry total mass at
most $M(t-a)/d$. There are at least $d-t\ge t-1$ such other indices.
Take $J$ to consist of the $t-1$ smallest entries. Then
$$
 d\,h(J)\le (t-1) M\frac{t-a}{d-a}
 \le (t-1)M\frac{t-1}{d-1}\le (t-1)M/2 .
 \tag{6}
$$
Combining (5) and (6) and using $d-t\ge t-1$ gives $M\le2t$.
But $M>d\ge2t-1$, so $M=2t$, $d=2t-1$, and all bounds must be
equalities. This would give $h(J)=t(t-1)/(2t-1)$, impossible because
$2t-1>1$ is coprime to both $t$ and $t-1$. $\square$

Now suppose $\gamma_N\le0<\gamma_\infty$, hence $0\le\eta<\rho$.
Some $T$ in (2) contains the entire support of $h$. The associated
rival has maximum coordinate $\eta$. If $\eta=0$ the root dominates
that rival coordinatewise, contradicting the closed singleton at the
root. This proves strict blocking at $N$.

**When the minimum number of rivals is used.** If $m=\binom dk$,
then (2) exhausts the rows. In fact $h$ has at most one positive
coordinate. Otherwise choose a $(t-1)$-set $J$ such that
$J\cup\operatorname{supp}h$ has at least $t+1$ elements. This is
possible by including as many indices outside the support as possible.
At $q=(h+\mathbf1_J)/(N-1)$, put $b=h+N\mathbf1_J$. Then
$$
 v_T\cdot q-\eta
 =\frac{b(T)-\sum_i b_i}{N(N-1)}<0
$$
for every $T$, since $\sum_i b_i=t(N-1)$ and the support of $b$ has
more than $t$ entries. This contradicts $F(q)\ge\eta$.
Thus up to permutations, scaling, and translating each probe across
all labels, the [concentrated construction](MARGINS.md#2-a-construction-achieving-equality)
accounts for every equality table with the minimum number of rivals,
allowing both maximizing choices of $t$ when applicable.

## 2. Counting the levels

Every row in (2) has a positive high value and a negative low value,
since
$$
 0<\eta<\rho<t/N\le(h(T)+t)/N\le1.
$$
At every probe some forced rows are high and some low. Including
the zero root requires at least three levels.

If $N>\lceil d/2\rceil$, the entries of $h$ are nonconstant. Indeed
they sum to $N-t>0$ and the lemma gives a zero entry. For $d\ge3$
choose a probe $j$ such that two of the **other** entries of $h$
differ. Among $t$-sets containing $j$, there are at least two
different values of $h(T)$ if $2\le t\le d-1$. Swap the two differing
entries while keeping $j$ and the other $t-2$ chosen indices fixed.
Among $t$-sets omitting $j$ the same argument works for
$1\le t\le d-2$. Thus for $d\ge4$ both the high values and the low
values at probe $j$ require at least two levels each. When $d=3$,
one group requires two levels and the other requires at least one.
Counting the root gives the claimed lower bounds.

For attainability take $h=(N-t)e_1$ in (2) and
$0<\eta<1/(N(N+1))$. As shown in the
[one-circuit construction](MARGINS.md#3-exactly-one-temporary-rule),
these rows give the full loss, every rival wins by $N$ and the root
first wins against all rivals at $N+1$. The two possible thresholds
$(h(T)+t)/N$ are $1$ and $t/N$, giving at most four rival levels and
the zero root. For $N\le\lceil d/2\rceil$ use the maximizing choice
$t=N$. Then both thresholds equal one. For $d=2,3$ the number of
rivals itself bounds the total number of levels by three and four,
respectively. Rational $\eta$, translation and common rescaling
suffice for nonnegative integer tables. This proves Theorem 1. $\square$

## 3. Four levels approach the maximum and three stay below it

Assume $d\ge4$ and $N>\lceil d/2\rceil$.

**Four levels.** Use the concentrated construction with $t=k$.
For sets containing 1 replace the score $q(T)-1+\eta$ by
$q(T)-1+\eta q_1$. For sets omitting 1 retain $q(T)-k/N+\eta$.
The root scores zero. At probe 1 there are at most three levels.
At each other probe the possibilities are
$$
 -1,\qquad 0,\qquad -k/N+\eta,\qquad 1-k/N+\eta.
$$
Every frequency through $N$ still has a strictly positive rival score.
If at least $k$ coordinates outside 1 are positive, use those
coordinates. Otherwise a set containing 1 covers the support and
earns $\eta q_1$ if $q_1>0$. If $q_1=0$, a set omitting 1 covers
the support and earns $1-k/N+\eta$. At the exposing frequencies
$(h+\mathbf1_T)/N$ the designated rival still scores strictly
positively and every other rival negatively. The winning word at
$N+1$ for the root still works because all changes decreased rival
scores weakly. As $\eta\downarrow0$ the range $R=1+\eta$ tends to
one and the normalized loss tends to $\rho$ by continuity. Theorem 1
shows the supremum is unattained under the closed-singleton condition.

**Three levels.** Even without any singleton or transition assumptions,
$$
 \boxed{\displaystyle
 \frac{\gamma_\infty-\gamma_N}{R}<\rho-\frac1{40N^2}}
 \tag{7}
$$
if every probe has at most three levels.

To prove it, normalize $R=1$ and suppose the loss is at least
$\rho-\xi$ for $\xi=1/(40N^2)$. Let $w$ minimize $F$. Write
$Nw=h+r$, $0\le r_i<1$, $t=\sum r_i$ as in the rounding proof.
Since $\xi<1/(dN)$, the integer $t(d-t)$ must attain its maximum
$k(d-k)$. For the set $T$ of the $t$ largest remainders the first
rounding bound also gives
$$
 \sum_{i\in T}(r_i-t/d)\le N\xi .
$$
Put $w^0=(h+(t/d)\mathbf1)/N$. We have
$\operatorname{TV}(w,w^0)\le2\xi$. In fact for any zero-sum vector
the sum of its $t$ largest entries is at least
$\min(t,d-t)/(d-1)$ times the total of its positive entries.
If there are at least $t$ positive entries use their average, and
otherwise use the average of the nonpositive entries to bound the
$d-t$ smallest from above. Here $\min(t,d-t)=k\ge(d-1)/2$.

The entries of $h$ cannot all coincide, for then $N>t$ would give
$N\ge d$ and $w^0$ would be the attainable uniform frequency.
The loss would be at most $2\xi$, whereas $\rho\ge1/(2N)>3\xi$.

For every $t$-set $T$ take $q_T=(h+\mathbf1_T)/N$, let $v$ attain
$F(q_T)$ and set $u=v-(\min v)\mathbf1$. Now $0\le u_i\le1$ and
$\operatorname{TV}(q_T,w^0)=\rho$. Put $\eta=-\gamma_N$ with either
sign allowed. The loss assumption and the bound on $w-w^0$ imply
$$
 \eta\le F(q_T)\le\eta+3\xi,\qquad
 v\cdot(q_T-w^0)\ge\rho-3\xi .
$$
Indeed $F(w^0)\le F(w)+2\xi\le\eta-\rho+3\xi$. The error in the
second inequality has an exact expression,
$$
 \rho-v\cdot(q_T-w^0)=
 \frac{(d-t)\sum_{i\in T}(1-u_i)+t\sum_{i\notin T}u_i}{dN}.
$$
Thus $\|u-\mathbf1_T\|_\infty\le3dN\xi/k$. Subtracting the values at
$q_T$ from both the actual row and the model row in (2) shows that
their sup distance is at most
$$
 6dN\xi/k+3\xi\le16N\xi<1/(2N),
$$
using $d/k\le5/2$ and $N\ge3$.

Choose $j$ with two differing entries of $h$ outside it, as in
Section 2. At $j$ the model rows have at least four distinct values,
two on sets containing $j$ and two on sets omitting it. Even without
sign assumptions the first group is at least $\eta$ and the second
at most $\eta-t/N$. All four values differ by multiples of $1/N$.
The corresponding actual entries therefore remain distinct. This
contradicts three levels and proves (7).

**Near equality still forces the full rival count.** More generally
take arbitrary $d\ge2$ and $N\ge1$, with no level restriction. If
the normalized loss exceeds
$$
 \rho-\min\left(\frac1{dN},\ \frac{k^2}{4d^2N}\right),
$$
there must be at least $\binom dk$ distinct rival profiles. Indeed
write the normalized loss as $\rho-\xi$. The integer maximum argument
again fixes $t(d-t)=k(d-k)$, now with $\min(t,d-t)=k$. The same
zero-sum estimate gives $\operatorname{TV}(w,w^0)\le(d-1)\xi/k$.
Thus the error $\rho-v\cdot(q_T-w^0)$ is at most
$(1+(d-1)/k)\xi$, so
$$
 \|u-\mathbf1_T\|_\infty
 \le \frac{dN}{k}\left(1+\frac{d-1}{k}\right)\xi
 <\frac12 .
$$
Different $T$ therefore require distinct rows.

## 4. A fixed fraction already requires exponentially many rivals

Write $r=\min(N,d-1)$. The following estimate uses natural logarithms,
$$
 \boxed{\displaystyle
 \gamma_\infty-\gamma_N\ \le\ \frac{R}{N}
     \sqrt{\frac{r\log m}{2}} .}
 \tag{8}
$$
For $N\le d-1$ this is the [independent sampling bound](MARGINS.md#4-what-a-finite-prefix-certifies).
For larger $N$ one can round only the fractional coordinates of an
optimal frequency. We give the proof, using the pairwise operation
from [randomized pipage rounding](https://arxiv.org/abs/1307.2274).

Start with $Nw$ for an optimal $w$ and preserve its sum. Choose any two
nonintegral entries, adding a random amount $s$ to the first and
subtracting it from the second. Allow the full interval that keeps each
entry between its current floor and ceiling. This interval contains zero
in its interior and has length at most one. Choose one of its endpoints
with probabilities giving mean zero. At least one more entry becomes
integral. In at most $d-1$ steps all entries are integral, since the sum
is integral. Pad with zero moves if needed.

For a fixed row $v$, the change at a step is $s(v_i-v_j)$. Conditional
on the past, it has mean zero and lies in an interval of length at
most $R$. By [Hoeffding's lemma](https://people.math.wisc.edu/~roch/grad-prob/gradprob-notes7.pdf#page=8),
its conditional exponential moment at parameter $\lambda>0$ is at
most $\exp(\lambda^2R^2/8)$. Iterating, applying Markov's inequality and
optimizing in $\lambda$, the final frequency $q$ satisfies
$$
 \Pr\{v\cdot(q-w)\ge a\}\le
 \exp\left(-\frac{2N^2a^2}{(d-1)R^2}\right),\qquad a>0 .
$$
For every possible $q$ some row has increased by at least
$\gamma_\infty-\gamma_N$ because $F(q)\ge-\gamma_N$. A union bound
gives (8) when the loss is positive, with the zero case immediate.
If desired one can also replace $r$ in (8) by $\min(r,m-1)$ by
starting with an optimizer supported on at most $m$ probes as in
[the support bound](MARGINS.md#4-what-a-finite-prefix-certifies).
For $m=1$ an optimal vertex is already available.

**Consequence.** For any fixed $0<\alpha<1$, among systems with loss
at least $\alpha R\rho$ the smallest possible number of rivals is
$$
 \exp\!\big(\Theta_\alpha(\min(N,d-1))\big).
 \tag{9}
$$
This holds even if one requires every rival to win by $N$, the full
rival set to be the only minimal premise at $N$, and identity at
$N+1$. For the lower bound note that $N\rho\ge 2r/9$. Indeed it is
at least $N/2$ when $N\le\lfloor d/2\rfloor$, and otherwise at least
$2d/9$ by the central product. Equation (8) implies
$\log m\ge8\alpha^2 r/81$.

For the upper bound use the equality construction of Section 2 on the
smaller dimension
$$
 d'=\min\big(d,\max(2N,\lceil N/(1-\alpha)\rceil)\big)
$$
and duplicate probes to reach $d$. Copies of the same test introduce
no new frequencies after their counts are combined. When $d'<d$,
the smaller system has radius $1-N/d'\ge\alpha\ge\alpha\rho$.
Otherwise it attains the desired radius directly. Since $d'=O_\alpha(r)$,
the number of rivals is at most $2^{O_\alpha(r)}$, as required.
This upper bound allows repeated tests. The lower bound allows arbitrary
scores and tests.

## 5. A three-level construction with a constant fraction of the loss

Take $r=\min(N,d-1)\ge2$, using $r+1$ probes and duplicating probes
if needed. Put $p=\lfloor r/2\rfloor$, $t=p/N$ and choose
$0<\epsilon<1/(4N(N+1))$. Write $u=t-\epsilon$, $s=t-2\epsilon$.
Index the probes by $0,1,\ldots,r$.
At a frequency $q$ write $\alpha=1-q_0$. The root has score zero.
Use one rival $B$ and one rival for each $p$-set $T$ of the remaining
indices, with scores
$$
 b=s-\alpha,\qquad v_T(q)=(1-u)q(T)-u q_0 .
 \tag{10}
$$
On probe 0 the three levels are $-u,0,s$. On any other probe
they are $s-1,0,1-u$. All difference rows have range one.

Through budget $N$, if $\alpha<t$ then $\alpha\le t-1/N^2$ by the
separation of distinct rational numbers with denominators at most $N$.
Thus $b>\epsilon$. Otherwise some $T$ has $q(T)\ge t$, by using
$p$ supported indices or covering the outside support if smaller. Then
$v_T(q)\ge\epsilon$. At frequencies with one slot on each index of $T$
and $N-p$ on 0, this last value equals $\epsilon$ and every other
rival scores negatively. On probe 0 only $B$ scores positively.
Consequently $\gamma_N=-\epsilon$, all rivals win uniquely by $N$,
and the only nontrivial implication at $N$ is the full set generating
the root.

At $N+1$ any word beating $B$ must spend at least $p+1$ slots outside 0
because $s>p/(N+1)$. Some $T$ then captures at least $p$ slots, giving
$(N+1)v_T(q)\ge p-Nu>0$. At $N+2$ spend one slot on each of $p+1$
different nonzero indices and put the rest on 0. Now
$\alpha=(p+1)/(N+2)\ge t$ and
$(N+2)v_T(q)\le p-(N+1)u<0$ for every $T$. So the very same circuit
remains at $N+1$ and disappears at exactly $N+2$.

Finally, for fixed $\alpha$ distributing its mass uniformly outside 0
minimizes the largest $q(T)$ by averaging. Thus the best continuous
margin is
$$
 \gamma_\infty=\frac{u-sA}{1+A},\qquad
 A=u+(1-u)p/r\le 3/4 .
$$
Indeed this is the negative of the common value of the two lines
$s-\alpha$ and $A\alpha-u$ at their intersection in $(0,1)$. Hence
$$
 \gamma_\infty-\gamma_N
   =\frac{t(1-A)+3\epsilon A}{1+A}
   \ge\frac{t}{7}\ge\frac{\rho}{21},
$$
since $p\ge r/3$ and $N\rho\le r$. This realizes a fixed fraction
of the maximum with only three levels and $1+\binom{r}{p}$ rivals.
With rational $\epsilon$ the scores can again be made nonnegative
integers by translation and scaling.

**Finite check.** For $2\le r\le6$, $r\le N\le9$ and
$\epsilon=1/(8N(N+1))$, I enumerated the 116,711 count vectors of
length 1 through $N+2$ over these 30 tables, multiplying the scores
by $8N(N+1)$ for integer comparisons. In all cases the best margin
through $N$ was $-\epsilon$ before scaling, each rival could be the
sole positive scorer, and the root first beat all rivals at $N+2$.
This checks those inputs only.
