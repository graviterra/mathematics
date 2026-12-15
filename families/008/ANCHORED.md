# Reconstructing a pitch pattern when some harmonics vanish

[The listening experiment](../../experiments/) · [Four-note tests on 24 steps](MUSIC-MATH.md) · [Family 008](README.md)

**Keep two holes of every stencil one step apart. Can the remaining two holes recover the whole pattern?** For a large family of clocks the answer is yes, provided each note and the note opposite it have complementary status. Some patterns lose entire harmonics and still admit reconstruction.

Here a harmonic is a Fourier coefficient of **membership on the pitch clock**. The measurements count note patterns. The spectrum of the recorded waveform and a listener’s ability to discriminate sounds are separate questions.

## Statement

Let $n=2^a p^b$ with $a\ge1$, $p$ an odd prime and $b\ge0$. A subset $E$ of the $n$ positions picks exactly one of $x,x+n/2$ for each $x$. Given its directed pair counts and all counts

$$
C(v,w)=\#\{x:x,x+1,x+v,x+w\in E\},
$$

the set is determined up to rotation. Clockwise orientation is retained. A repeated position is counted only once as a membership condition. Even if only four **distinct** holes are allowed, the pair counts supply the other cases.

In particular this covers 12, 18, 24, 36, 40 and 72 steps. The second theorem below covers $n=2pq$ for distinct odd primes $p,q$, including 30 and 42 steps. It is a sufficient condition on clock size. The proof makes no assertion about necessity or about a listener's ability to obtain the measurements. For the 24-step clock the [finite study](MUSIC-MATH.md) uses far fewer individual stencils.

## Why four notes give a new observation

Write $s(x)=2[ x\in E]-1$, so $s(x+n/2)=-s(x)$. Half a turn cancels every sum of an odd number of translated sign factors multiplied together. Put

$$
P(t)=\sum_x s(x)s(x+t),\qquad
h(x)=s(x)s(x+1),\qquad
Q(v,w)=\sum_x h(x)s(x+v)s(x+w).
$$

The sign $h(x)$ is positive exactly when membership stays the same on moving one step. The ordinary pair count at $t$ is $(n+P(t))/4$. For $d=(0,1,v,w)$ expansion gives

$$
16 C(v,w)=n+\sum_{i<j}P(d_j-d_i)+Q(v,w).
$$

The analogous triple expansion uses only $n$ and the three pair terms, so repeated holes require no extra measurements. Thus all triples add no information here. The fourth hole exposes a correlation with **where membership changes**. The formula is also valid at coincidences by expanding the indicator product with repeated factors.

## Proof

**Reduce to the least period.** A shift $t$ is a period precisely when $P(t)=n$. Two patterns with equal data have the same least period $L$. The number $n/L$ is odd, since otherwise the half-turn would be a period. Divide all sign sums by $n/L$ and restrict offsets to the shorter clock. There the signs still reverse after a half-turn. The new clock has the same form. Below, $n$ denotes this least period.

**Separate the two frequency coordinates.** Write $A=2^a$ and $m=p^b$. Index frequencies by $j=(k,u)$ modulo $A$ and $m$, using

$$
\chi_{k,u}(x)=\exp(2\pi i x(k/A+u/m)).
$$

Use the unnormalized Fourier transform with conjugate characters and write $S=\widehat s$, $H=\widehat h$. The half-turn implies that $S$ vanishes at even $k$ and $H$ at odd $k$. Transforming both lag variables separately gives

$$
\widehat Q(j,l)=S(j)S(l)H(-j-l).
$$

Indeed the transform in $v$ of $s(x+v)$ is $\chi_j(x)S(j)$, and likewise for $w$. Also $\widehat P(j)=|S(j)|^2$, and $Q(t,t+1)$ is the autocorrelation of $h$. In particular equal data give equal supports and magnitudes for both transforms.

Compare two candidates with these data. On the support of $S$ put $r(j)=S'(j)/S(j)$. Its magnitude is one. Whenever $H(e)\ne0$ and both endpoints are present, evaluate $\widehat Q$ at $(j+e,-j)$. Since the signs are real, equality of the transformed observations gives

$$
\frac{r(j+e)}{r(j)}=\frac{H(-e)}{H'(-e)}.
\tag{1}
$$

**Every available step has a fixed phase change independent of the starting frequency.** We next find steps that can reach the required frequencies, including when some intermediate positions are missing.

### Three facts about the available steps

1. **Every odd $k$ has $S(k,0)\ne0$.** Group the signs by residue modulo $A$. Each grouped coefficient is a sum of $m$ signs and hence odd. The second half of this coefficient list negates the first half. At a primitive $A$th root the transform is twice the evaluation of the first half. This nonzero polynomial has degree below $A/2$, whereas the minimal polynomial of a primitive $A$th root is $X^{A/2}+1$.

2. **When $A\ge4$, $H(2,0)\ne0$.** The product of $h$ on the first half of the clock telescopes to $s(0)s(n/2)=-1$. There are an odd number of negative entries there. Let $B(X)$ sum $X^x$ over their positions. The transform $H(2,0)$ is $-4B(\zeta)$ at a primitive $(A/2)$th root $\zeta$, since the constant part sums to zero and the second half repeats the first. If this vanished then $X^{A/4}+1$ would divide $B$ in the integers, forcing $B(1)$ even.

3. **When $m>1$, there is one even $d$ such that $H(d,t)\ne0$ for every $t$ coprime to $m$.** Suppose first that every frequency present in $h$ has second coordinate divisible by $p$. Then $h$ has period $n/p$. Then $s(x+n/p)/s(x)$ is a constant sign, because the adjacent products at $x+n/p$ and $x$ agree. Iterating $p$ times forces that sign to be $+1$, contradicting minimality. Take one nonzero coefficient $H(d,t_0)$ with $p\nmid t_0$. The automorphism taking an $n$th root of unity to its $c$th power, with $c=1\bmod A$ and $ct_0=t\bmod m$, fixes the integer coefficients and sends that value to $H(d,t)$. The Chinese remainder theorem supplies such a unit $c$ for each unit $t$.

### Follow the phases

For $A\ge4$, (1) with step $(2,0)$ gives a common ratio along the odd $k$ at $u=0$. Put $\alpha=r(1,0)$. The step from $-1$ to $1$ gives ratio $\alpha^2$ because $r(-1,0)=\alpha^{-1}$. Consequently $r(k,0)=\alpha^k$ and $\alpha^A=1$. For $A=2$ the only such ratio of Fourier coefficients is a real sign, with the same conclusion. Rotate the second pattern using an appropriate residue modulo $A$ and zero modulo $m$. We may now assume $r(k,0)=1$ for every odd $k$. This finishes the case $m=1$.

For $m>1$, every odd $k$ and every unit $u$ satisfy $S(k,u)\ne0$. If all coefficients with unit second coordinate vanished, $s$ would have period $n/p$. Starting with one nonzero such coefficient, apply the same root-of-unity automorphisms as above, now varying both coordinates independently. All odd $k$ are units modulo $A$.

Choose $d$ as in fact 3. Let $\lambda$ be the phase change for step $(d,1)$. Starting from all odd $k$ at zero gives $r(k,1)=\lambda$ for every odd $k$. A second step gives $r(k,2)=\lambda^2$, since $p$ is odd. Thus step $(d,2)$ has phase change $\lambda^2$ by comparison with its value from zero.

Walk through $1,\ldots,m-1$ in order, skipping the multiples of $p$. Consecutive retained positions differ by 1 or 2. Each step permutes the odd first coordinates by adding $d$. Induction gives $r(k,u)=\lambda^u$ for every unit $u$. The step from $m-1$ to zero shows $\lambda^m=1$. If $p\mid u$ and $S(k,u)\ne0$, step $(d,1)$ leads to the unit $u+1$. Reading (1) backwards then gives $r(k,u)=\lambda^u$ at the original position.

Undoing the initial rotation, the ratio on the entire support is $\alpha^k\lambda^u$. This is a single translation character by the Chinese remainder theorem. Off the support both transforms vanish. Fourier inversion proves the statement.

## An 18-step pattern where the missing frequencies matter

Select the positions

$$
1,\ 4,\ 6,\ 8,\ 9,\ 11,\ 12,\ 14,\ 16.
$$

Here $s(x)=(-1)^x w(x\bmod9)$ where $w$ is negative at $0,1,2$ and positive elsewhere. Its period is 18. For $u\ne0$, with $\zeta=\exp(-2\pi i/9)$,

$$
S(1,u)=-4(1+\zeta^u+\zeta^{2u}).
$$

Exactly $u=3,6$ are missing among the nine odd frequencies. The nine-column matrix of translated half-clock signs has rank seven, since the full translation matrix has seven nonzero Fourier modes and each second-half row or column negates its first-half partner. A method requiring its inverse stops here. Steps of size two cross both gaps.

**How much information does this proof use?** After the pair table and the adjacent-pair autocorrelation $Q(t,t+1)$ identify the period and the available steps, (1) uses only the frequency slices $(j+e,-j)$ for $e=(2,0),(d,1),(d,2)$, omitting inapplicable steps. Each slice contains many weighted sums of stencil counts. Obtaining it can require many individual quartet queries. The argument is exact and supplies no noise bound.

## A second class of clocks, starting with 30 steps

The proof above crosses missing frequencies in jumps of one or two. For $n=30$ this can fail because 5 and 6 are consecutive nonunits modulo 15. A different argument resolves **every clock of length $2pq$ with $p<q$ distinct odd primes**.

Reduce to least period as before. A proper reduction falls under the first theorem, so suppose the least period is $2pq$. Write $s(x)=(-1)^x w(x)$ with $w$ periodic modulo $pq$. Both $w$ and $h$ have least period $pq$. Indeed, any proper period dividing $pq$ for $w$ would give twice that period for $s$. A proper period of $h$ would similarly give a constant sign ratio for $s$, and twice that period would suffice.

Regard the odd clock as the grid $\mathbb F_p\times\mathbb F_q$. Call a grid point a unit if both coordinates are nonzero. Both $w$ and $h$ have nonzero Fourier coefficients at **every** unit frequency. To see this, if a unit coefficient vanished, the root-of-unity automorphisms would make all unit coefficients vanish. Fourier inversion on the two remaining axes would give the function the form $f(x)+g(y)$. If both summands vary, two different values of $f$ yield two distinct translates of the same set of at least two values of $g$. They cannot both fit inside $\{-1,1\}$. Thus only one coordinate could matter, contradicting the least period.

In (1) suppress the first frequency coordinate, which is always 1 for $s$ and 0 for $h$ on this two-step factor. The support of $S$ on the grid is that of $\widehat w$. Its origin is present because $pq$ is odd. Normalize the real ratio there to 1 by a half-turn if necessary. For each unit $t$, the phase change in (1) equals $r(t)$ by starting at zero. Thus

$$
r(u+t)=r(u)r(t)
$$

whenever $t$ is a unit and $u,u+t$ are present. The difficulty is to deduce a phase change for a step along just one axis.

**Move a whole column at once.** Fix $b\in\mathbb F_q$. On the points $u=(x,y)$ for which both $u$ and $u+(0,b)$ are units, form the ratio

$$
D_b(u)=r(x,y+b)/r(x,y).
$$

Two such points have equal ratios if they differ in both coordinates. Apply (1) across the same unit step before and after adding $(0,b)$. The grid has $p-1\ge2$ choices for $x$ and at least $q-2\ge3$ for $y$. It is connected by those steps. Points with the same $x$ can go through a different $x$ and a spare $y$. Points with the same $y$ and different $x$ can alternate their two $x$ values over three steps using two spare $y$ values. Thus $D_b$ is constant.

These constants satisfy $D_{b+c}=D_bD_c$, since we can choose $y$ avoiding $0,-b,-b-c$ and telescope. So $D_b=\gamma^b$ with $\gamma^q=1$, and $r(x,y)=a(x)\gamma^y$ on units. Applying the unit-step rule to $(x,1)$ and $(x',1)$ gives $a(x+x')=a(x)a(x')$ for nonzero $x,x',x+x'$. Successive additions of 1 give $a(x)=a(1)^x$ for $1\le x<p$. Conjugate symmetry gives $a(-1)=a(1)^{-1}$, so $a(1)^p=1$.

Finally, from any remaining supported point $u$ choose a unit step $t$ with $u+t$ also a unit. In each coordinate we avoid at most two values, and both primes are odd. The same character formula follows backwards. This proves uniqueness up to rotation. This second argument uses all unit steps and carries no three-slice claim.

## Finite check

For every even $n$ from 4 to 36, enumerate the $2^{n/2}$ binary first halves and append their bitwise complements. Keep one word per rotation class, group by directed pair counts, then compare the vector of raw quartet counts for $2\le v<w<n$. Inside every group these vectors were distinct. Selected totals are below. The calculation uses ordinary integer counts and keeps reflections separate unless a rotation already identifies them.

| Steps | Rotation classes | Distinct pair tables | Classes after quartet counts |
|---:|---:|---:|---:|
| 18 | 30 | 23 | 30 |
| 24 | 172 | 96 | 172 |
| 30 | 1,096 | 572 | 1,096 |
| 36 | 7,286 | 3,341 | 7,286 |

**Context.** [Keleti and Kolountzakis](https://arxiv.org/abs/math/0603415) study recovery from complete triple correlations on cyclic groups. Here the half-turn condition makes every triple redundant, and every allowed distinct quartet contains a specified adjacent interval. The proof above is a written derivation for that restricted model. Historical priority and Lean verification are open.

[Back to the 24-step study](MUSIC-MATH.md) · [All Family 008 results](README.md)
