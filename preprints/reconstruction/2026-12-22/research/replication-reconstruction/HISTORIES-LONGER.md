# How expensive is a first joint win after a long delay on pairs?

**Graviterra** · Independent composition

[Full histories and the exact two-slot result](HISTORIES.md)

Fix $m$ leaves and a root. No word of length at most $h\ge2$ lets the
root beat two of the leaves together. Let $T_h(m)$ be the shortest
possible first joint win against all $m$ in any such experiment.
Allow arbitrarily many real additive probes. Private probes can expose
every leaf without affecting the root comparisons.

For $m\ge2$ the following bounds are uniform in both parameters.

$$
 \boxed{\displaystyle h^{m/12}\le T_h(m)\le
 1+h+\cdots+h^{m-1}.}
$$

Thus $\log T_h(m)=\Theta(m\log h)$. We also prove that the displayed
upper bound is **exact** when the winning word uses the same positive
gain every time it beats a given leaf individually. The gain may
differ between leaves, and the losses against rivals can be arbitrary.
In particular this solves the case of one winning probe type per leaf.

For unrestricted scores the exact answer is known here for $h=2$
by [the directed-path theorem](HISTORIES.md#2-a-sharp-formula-when-the-first-two-budgets-are-prescribed)
and for $m=2$ by definition and the construction. I have no general
equality proof for $h>2$ with varying positive gains.

## 1. The construction

Write $q=h-1$. Give probe $i$ root gain one against leaf $i$,
gain $-q$ against each later leaf and zero against earlier leaves.
The gain is the root score minus the leaf score. For a pair $i<j$
we need $c_i\ge1$ and $c_j>q c_i$, requiring at least $h+1$ slots.
For all leaves together, minimizing recursively gives
$c_j=1+q\sum_{i<j}c_i=h^{j-1}$.

## 2. Arbitrary gains

Suppose a word of $n$ slots wins against all $m$ leaves. Delete any
slots with no positive gain. Every remaining slot has positive gain
against exactly one leaf. Write $P_i$ for the disjoint sets of slots
positive against leaf $i$. Scale the gains against each leaf so that
its positive gains $p_{iu}$, $u\in P_i$, sum to one. Write
$\ell_{iv}\ge0$ for its losses at every other slot. Thus
$\sum_{v\notin P_i}\ell_{iv}<1$.

Independently for each leaf choose a slot $U_i\in P_i$ with
probability $p_{iU_i}$. Denote the chosen positive gain by $p_i$.
The random variable

$$
 Z=\sum_{i\ne j}\frac{\ell_{iU_j}}{p_j}
$$

has expectation strictly below $m$ by cancellation of the sampling
probabilities. Meanwhile $\mathbb E\sum_i1/p_i=\sum_i|P_i|\le n$.

**Each pair with $1/q\le p_i/p_j\le q$ contributes at least one
to $Z$.** Put $a=\ell_{iU_j}/p_i$ and $b=\ell_{jU_i}/p_j$.
The one-copy-each comparison forces $a\ge1$ or $b\ge1$. Exchange
the names to take $a\ge1$. If $a\ge q$, the contribution
$a p_i/p_j+b p_j/p_i$ is at least one. Otherwise
$k=\lfloor a\rfloor+1\le q$ copies of the chosen $i$ slot and one
of the chosen $j$ slot beat $i$. Hence $b\ge1/k$ to prevent beating
both. Then $ab\ge(k-1)/k\ge1/2$, so the contribution is at least
$2\sqrt{ab}\ge\sqrt2$.

For $h\ge3$ let $K=\max(1,\lceil\log_q n\rceil)$. Divide $[1/n,1]$
into $K$ intervals of multiplicative ratio at most $q$, assigning
any common endpoint to only one. Let $X$ count the chosen $p_i$
in these intervals. The expected number below $1/n$ is at most
$\mathbb E\sum_i(1/p_i)/n\le1$. By counting same-interval pairs and
using Cauchy–Schwarz on the interval occupancies,

$$
 m>\mathbb E Z\ge
 \tfrac12\mathbb E(X^2/K-X)
 \ge\tfrac12\left((m-1)^2/K-m\right).
$$

Since $n\ge h+1$ this yields

$$
 \log_q n>\frac{(m-1)^2}{3m}-1 .
$$

For $m\ge10$ use $q\ge\sqrt h$ to get $\log_h n\ge m/12$.
For $m<10$ use $n\ge h+1$. The exact two-slot result covers $h=2$.

## 3. Exact count for constant positive gains

Scale each leaf's positive gains to one and put $x_i=|P_i|$.
For $i\ne j$ let $a_{ij}$ be the least loss against $j$ from a
slot in $P_i$. Thus

$$
 x_j>\sum_{i\ne j}a_{ij}x_i .
 \tag{1}
$$

For any pair we can choose the two minimizing slots independently.
The one-copy-each comparison implies at least one of their two losses
is at least one. Thus all $x_i$ are distinct by (1). Index them in
increasing order, so $a_{ij}\ge1$ for $i<j$.

Call $i<j$ exceptional if $a_{ij}<q$. Then
$a_{ij}a_{ji}\ge1/2$ by the comparison with $\lfloor a_{ij}\rfloor+1$
copies from Section 2. In (1) each member of an exceptional pair
accounts for **more than half** the other's count. Indeed
$a_{ij}x_i>a_{ij}a_{ji}x_j\ge x_j/2$, and conversely. Consequently
exceptional pairs are disjoint. They are consecutive in the order,
since any intervening index would force two nonexceptional steps,
giving $x_j>q^2 x_i$, whereas $a_{ji}\ge1/q$ forces $x_j<q x_i$.

Process singletons and exceptional pairs in order. With $S$ the sum
of counts already processed, a singleton adds at least $qS+1$,
taking the total to at least $h S+1$.

For an exceptional pair write $x=x_i$, $y=x_j$. Among the positive
reduced fractions with numerator plus denominator at most $h$,
choose the neighbors

$$
 a/b\le a_{ij}<c/d.
$$

They exist since $1\le a_{ij}<q$. We have $bc-ad=1$ and
$a+b+c+d\ge h+1$. For completeness, send $u/v$ to $u/(u+v)$.
This gives the fractions in $(0,1)$ with denominator at most $h$.
Include $0,1$ as endpoints. Starting with only these endpoints,
each neighboring pair of determinant one has every interior reduced
column equal to a **positive integer** combination of its two
columns, by matrix inversion. Thus the first possible insertion
is its mediant, and both new determinants are one. Induction on
the denominator bound proves the claims.

Using $d$ copies of the $i$ slot and $c$ of the $j$ slot would beat
$j$, so $a_{ji}\ge d/c$. With (1) and integrality this gives

$$
 c x-d y\ge c qS+1,\qquad b y-a x\ge b qS+1.
$$

Inverting the determinant-one system gives

$$
 x+y\ge a+b+c+d+(bd+ac+2bc)qS
 \ge(h+1)(1+qS).
$$

For the last inequality use $bd\ge d$, $ac\ge a$, and $2bc\ge b+c$.
The total therefore grows to at least $h^2 S+h+1$, exactly the
bound for two successive singleton steps. Starting at zero now
proves $n\ge1+h+\cdots+h^{m-1}$. ∎

For arbitrary gains, [ordering the sampled gains](HISTORIES-ENERGY.md) improves the lower bound to $h^{m/4}$ and gives the exact exponential base three for a three-slot prohibition.
