# Linear-size integer scores for an immediate change

**Graviterra** · Independent composition

[Uniform theorem](FINITE-UNIFORM.md) · [One more copy](ABRUPT.md) · [Generator and verifier](checks/construct.py) · [A table with 53 rivals](checks/six-probes.json)

**Theorem.** The uniform equivalence $J(d,N)\sim P(d,N)$ of [the abrupt-change theorem](ABRUPT.md) still holds if every score is an integer in
$$
 \boxed{[0,21(N+2)].}
$$
This bound is independent of the number of probes $d$ and the number of rivals. It gives a sufficient range and makes no claim about the smallest possible range.

## 1. From linear forms to a single implication

Put $B=N+2$. Our old words are nonzero integer count vectors $w\ge0$ of cost $|w|\le N$. We will give integer linear forms $G_v$, called gains, and one new word of cost $N+1$. We require three conditions.

1. On each old word, at least one gain is strictly negative.
2. For each gain $G_v$ some old word makes it strictly negative and all other gains strictly positive.
3. All gains are strictly positive on the new word.

Use root scores zero and one rival of scores $-G_v(e_j)$ for each form. At its witness each rival beats every other label, and the root beats every remaining rival if this one is removed. The full family of rivals hides the root on every old word, and the new word exposes it. Thus at $N$ the sole nontrivial rule needs all the rivals, and at $N+1$ the closure is the identity. Translating each probe to have minimum zero preserves every comparison. If the absolute gain coefficients are bounded by $M$, the resulting scores are at most $2M$.

## 2. Large binary supports

Assume $N<d$. Use as designated contacts the indicators of the retained supports from [the block construction](FINITE-UNIFORM.md#2-the-geometric-step) or simply all $N$-subsets. Each has size greater than $N/2$. For every $S$ of size at most $N$ containing designated supports, they all contain a common coordinate $j(S)$. For the new word use any $N+1$ distinct probes once each.

Construct a form for every old word $w$. If $w_i\ge2$ for some $i$, take
$$
 G_w(c)=4|c|-(2N+1)c_i .
$$
It is negative at $w$ and positive at all contacts and the new word. It never vanishes at an old word, since that would force $4$ to divide $c_i$ and hence $|c|\ge 2N+1$.

Otherwise $w$ is the indicator of $S$. If no contact lies inside $S$, take $G_w(c)=B\sum_{i\notin S} c_i-|c|$. In the remaining case put $j=j(S)$ and take
$$
 G_w(c)=3\left(B\sum_{i\notin S}c_i+|S|c_j-|c|\right)-c_j .
$$
Both forms are negative at $w$ and positive on every other contact and the new word. In the second case a contact strictly inside $S$ uses $j$ once and has length less than $|S|$. A word with any outside letter and length at most $N+1$ yields a positive value, since $3|S|-1>0$ and $B>N+1$. A zero on an old word inside $S$ would force $c_j$ to be a positive multiple of three, giving $|c|\ge3|S|-1>N$ since $|S|>N/2$.

Discard repeated forms and delete any form whose removal leaves a strictly negative gain at every old word. Continue until irredundant. Each contact needs its own form, since all forms from other words are positive there. Each remaining form has a private word where it is negative and all others positive, since none vanishes there. This gives all three required properties. No coefficient exceeds $3B$ in magnitude.

## 3. A larger translated cube, one form per vertex

Use [the coordinates of the translated cube](FINITE-THRESHOLD.md#1-a-family-of-empty-polytopes) with $2r-1\le\min(d,N)$ and $d\ge2$. Write
$$
 b=d-2r+1,\quad k=N-2r+2,\quad K=(k,1,\ldots,1)\in\mathbb Z^r.
$$
A physical count vector $c$ has $r$ initial positions followed by $d-r$ positions $x$. Its transformed coordinates are $(a,x)$ where
$$
 a_1=c_1+\sum_{s=1}^b x_s,\qquad
 a_i=c_i+x_{b+i-1}\quad(2\le i\le r).
$$
Thus $|c|=\sum_i a_i$, $\sum_s x_s\le |c|$, $\sum_i K_i=N-r+1>N/2$ and $\sum_i(K_i+1)=N+1$.

**Contacts.** Select all feasible old corners with $a_i\in\{K_i,K_i+1\}$ and $x$ binary and nonzero. At least one anchor $a_i$ must be low, meaning $a_i=K_i$. For $x=0$ select the old corners with $a_2=1$ when $r\ge2$, and the single old corner when $r=1$. For the new word take $a=K+\mathbf1$ and $x=e_1$.

This enlarges the previous count. When $a_1=k+1$, we may use $k+1$ of the first $b$ bits, provided another anchor is low. The number of contacts, hence a lower bound on $J(d,N)$, is
$$
 \boxed{
 (2^r-1)h\sum_{j=0}^{\min(b,k)}\binom bj-h+1
  +h(h-1)\binom b{k+1},\qquad h=2^{r-1}.} \tag{1}
$$
Indeed there are $h$ choices for the last $r-1$ bits, $h-1$ possibilities for the other anchors in the added layer, and the original count is [formula (4)](FINITE-THRESHOLD.md#1-a-family-of-empty-polytopes). For $d=6,N=4,r=2$ the count increases from 41 to [43](checks/six-probes-four.json). For $d=9,N=7,r=3$ it increases from 417 to 429.

### The forms

For a contact $v$ choose linear functions $z,D$ and an integer $M$.

* For $x(v)\ne0$, choose any active bit $s$ of the contact and any low anchor $j$ of the contact. Put $z=x_s$, $D=a_j-K_j z$, $M=\lceil2B/K_j\rceil$.
* For $x(v)=0$ and $r\ge2$, put $z=a_2$, $D=\sum_s x_s$, $M=B$.
* For $x(v)=0$ and $r=1$, use $G_v=B\sum_s x_s-|c|$ directly. It is negative on the zero-bit ray and positive on all other contacts and the new word.

In the first two cases put
$$
 f_v=\sum_{i\,\mathrm{low}}(a_i-K_i z)
     +\sum_{i\,\mathrm{high}}((K_i+1)z-a_i)
     +\sum_{s:x_s(v)=0}x_s+\sum_{s:x_s(v)=1}(z-x_s),
 \qquad G_v=2(f_v+MD)-z.
$$
Low and high refer to the contact, while $a_i$ and $x_s$ are evaluated on the variable word $c$.

On the contact $z=1$, $D=f_v=0$ and $G_v=-1$. On other contacts and the new word, $D\ge0$. With $z=1$, $f_v$ is Hamming distance in the cube and therefore positive. For a nonzero-bit contact evaluated where $z=0$, $D\ge K_j$ and $f_v\ge-\sum_i a_i-\sum_s x_s\ge-2(N+1)$, covered by the penalty $2B$ or more. For a zero-bit contact evaluated where $z=2$, the word has a nonzero bit, so $D\ge1$. Each low term is at least $-K_i$, and high and bit terms are nonnegative. Thus $f_v+MD\ge B-\sum K_i=r+1>1$. This proves strict positivity wherever required.

### Why every old word is blocked

Fix an old word and evaluate the following choices of contact on it. There is an index with $a_j\le K_j$ because $\sum_i(K_i+1)=N+1$.

**Nonzero binary bits.** Choose the contact anchor low exactly where $a_i\le K_i$, and high otherwise. Use the word's bits, dropping only enough of the first $b$ bits to fit the contact's first anchor. A nonzero bit remains since the first anchor has capacity at least one. All anchor terms are nonpositive. If bits are dropped, then $a_1\ge\sum_{s\le b}x_s>k+1$, so the negative first-anchor term covers all dropped bits. Thus $f_v\le0$, $D\le0$ and $z=1$, giving a negative gain.

**A repeated bit.** Pick $s$ with $x_s\ge2$ and $j$ with $a_j\le K_j$. Use the feasible contact whose only active bit is $s$ and whose only low anchor is $j$. This forces both choices in its form. Hence $z=x_s\ge2$ and $MD\le-2B(z-1)$. Also
$$
 f_v=(N-2K_j)z+2a_j-|c|+\sum_{t\ne s}x_t
 \le (N-2K_j)z+2K_j\le Nz .
$$
Since $2(z-1)\ge z$, the gain is negative.

**All bits zero.** The case $r=1$ was handled directly. Otherwise $D=0$ and $z=a_2$. If $z=1$, choose anchors by the same low/high rule as for nonzero binary bits. If $z\ge2$ use all low, giving $f_v=|c|-z\sum K_i<0$. If $z=0$ use all high except anchor two, giving $f_v=-|c|<0$. All cases give a negative gain.

### Coefficient size

On a physical unit vector $e_j$, $z$ is zero or one. The sum of the absolute values of the anchor terms is at most $1+\sum_i(K_i+1)=B$. The bit terms contribute at most one plus the number of active bits of the contact, at most $N+1$. Thus $|f_v(e_j)|\le2B$. For a nonzero-bit contact $M|D(e_j)|\le2B+K_i\le3B$ where $i$ is its chosen low anchor. For a zero-bit contact this term is at most $B$. Therefore $|G_v(e_j)|\le10B+1$ in all cases. Translating scores gives entries at most $20B+2\le21B$.

The large binary supports and the cube cover the two cases of [the proof of the uniform limit](FINITE-UNIFORM.md#4-proof-of-the-uniform-limit). Both include an explicit winning word of cost $N+1$, which proves the theorem. ∎

## 4. Two fully specified instances

For $d=N=6$ and $r=3$, the [integer table](checks/six-probes.json) has 53 indispensable rivals. Its largest entry is 75. On each of the $\binom{12}{6}-1=923$ nonempty count vectors through cost six, some rival strictly beats the root. For each rival the certificate gives a word on which that rival alone beats the root, with all others strictly below it. On the word $(2,2,2,1,0,0)$ of cost seven, the root scores 192 and the best rival scores 178. An [earlier table](checks/six-probes-earlier.json) has the same properties with maximum entry 520 and totals 1,017 against 952.

Thus $53\le J(6,6)\le H(6,6)\le62$. The example establishes the lower bound. The [missing parity](NEAR-PARITY.md#1-missing-parity-classes) gives the upper bound. It also gives a concrete change in [the minimum number of probes needed to realize the geometry permanently](DUALITY.md#3-a-sharp-obstruction-with-only-one-possible-dependent-point), from 53 to two. The physical table uses six probes throughout.

For $d=6,N=4,r=2$, the [second table](checks/six-probes-four.json) has 43 rivals and maximum entry 57. On $(2,2,1,0,0,0)$ the root scores 96 and the best rival scores 86. The [instructions for the exact checks](checks/README.md) explain how to reproduce both current tables.
