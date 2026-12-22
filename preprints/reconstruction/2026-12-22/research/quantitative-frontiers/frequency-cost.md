# How many copies does a positive winning margin guarantee?

**Graviterra** · Quantitative convex geometry

This note sharpens the private-frequency results in [How much does a longer measurement buy?](panels.md). The dimension, size bound and margin can all vary. All proofs are mathematical arguments on paper.

## 1. The simultaneous scales

A hidden family $A\subset[0,B]^d$ consists of between one and $m$ distinct real profiles. Here $d\ge2$, $2\le m\le\infty$, and $m=\infty$ allows any finite size. A word is a nonzero vector of nonnegative integer counts, of length $\|p\|_1$. Its exact reading is
$$
                     H_A(p)=\max_{x\in A}p\cdot x .
$$
For each $x\in A$ there must be a real probability vector $q$ on the $d$ coordinates with $q\cdot(x-y)\ge g$ for **every** other $y$. We have $0<g<B$. The experimenter is given $d,m,g,B$ and seeks the entire family.

Put $R=B/g$, $s=\min(d,m-1)$ and use natural logarithms. For finite $m$, let $u>0$ be the unique root of
$$
                         u=R^2\log(2+m/u).
$$
Use $u=\infty$ when $m=\infty$. Write
$$
 \begin{aligned}
 h&=\min(s,u),  & \beta(v)&=\min\{v,\log(2+m/v)\},\\
 W&=R\sqrt{h\,\beta(h)}, &
 E&=h\log(ed/h)+(h-1)\log(1+W/h).
 \end{aligned}
$$
Here $e$ inside the logarithm is Euler's number. Always $1\le h\le W$. For $h=s$ the scale is $W=R\sqrt{s\,\beta(s)}$. For $h<s$ we have $W=h=u$. In the second regime $u\asymp R^2\log(2+m/R^2)$. Indeed $v=u/R^2$ satisfies $\log 2\le v=\log(2+(m/R^2)/v)$, and $\log(2+m/R^2)\le v+\log\max(1,v)\le2v$.

**Theorem.** For any fixed $\xi>0$, uniformly for $R\ge1+\xi$,

1. The minimum worst-case maximum length for exact recovery is
   $$
                                L_*\asymp_\xi W .                  \tag{1}
   $$
   The lower bound allows arbitrary adaptation and any number of measurements. The upper bound is a fixed panel.
2. Write $N(t)$ for the minimum count of fixed measurements that withstand deletion of any $t$ positions. Then
   $$
                \log\left(\frac{N(t)}{d+t}\right)\asymp_\xi E .     \tag{2}
   $$
   The lower bound allows nonnegative real directions. The upper bounds in (1) and (2) can be met by the same integer panel. For $e_0$ known erasures and $b$ arbitrary corruptions, take $t=e_0+2b$. Repetition leaves (1) unchanged.

Only the lower bounds use the restriction $R\ge1+\xi$. The constants are absolute, for example throughout $R\ge2$. The logarithm in (2) matters. This statement bounds a measurement count between two exponentials with absolute constant factors in their exponents. For fixed $s$ and sufficiently large $R$ the sharper count up to a factor depending on $s$ is given in Section 6 of the companion note.

Some special cases illustrate the difference.

| Promise | Optimal length up to constants |
|---|---|
| $m=2$ | $R$ |
| $m=d+1$ and $R\ge\sqrt d$ | $R\sqrt d$ |
| $m\ge e^d$ | $Rd$ |
| Fixed $R>1$ | $\min\{d,\log(2+m)\}$, with constants allowed to depend on $R$ |

A third profile already makes long words alone insufficient to keep the number of fixed observations bounded as $R$ grows. Conversely, with an unrestricted finite family, a large real margin and the ability to use all sufficiently short words suffice for exact recovery, including all numerical coordinates.

## 2. Upper bounds by rounding and halving

Fix a true profile $x$. Stack the vectors $(x-y)/B$ as rows of a matrix $A_x$ with entries in $[-1,1]$. By optimizing the minimum gain in the simplex, a witnessing $q$ can be chosen with at most $s$ nonzero coordinates. Indeed at a vertex of the linear program for the best lead, $j$ positive frequencies require at least $j$ active rival inequalities, counting the lead as one more unknown. A singleton uses any axis.

We use the standard matrix version of [Spencer's discrepancy bound](https://www.cs.toronto.edu/~anikolov/Prague18/Lectures/lect2.pdf#page=1). With $r$ bounded columns in $[-1,1]^m$ one can choose signs making the $\ell_\infty$ norm of their signed sum at most $C\sqrt{r\log(2+m/r)}$. Padding by zero rows covers $m<r$. The elementary bound $r$ also applies. The second argument below is the balanced halving method of [Reis and Rothvoss, Theorem 2 and Corollary 5](https://arxiv.org/pdf/2207.03614#page=5).

### When $h=s$

There exists a nonnegative integer $w$ of total $n$, supported on the same face as $q$, with
$$
                   \|A_x(w-nq)\|_\infty\le C\sqrt{s\beta(s)}.       \tag{3}
$$
To see this, append the all-ones row and first suppose $nq$ is dyadic. At denominator $2^j$, apply discrepancy to the columns with odd numerators and add a sign times $2^{-j}$ to each corresponding entry. None can go negative. Proceed down to integers. At each step there are at most $s$ columns, and $r\log(2+m/r)$ increases with $r$. Summation of the geometric errors gives the bound including the error in the total. Repair any wrong total by adding or removing that many units on the chosen face. This at most doubles the bound. Approximation by nonnegative dyadic vectors and finiteness of the integer words of length $n$ give (3) for real $q$. For unrestricted $m$ the elementary bound suffices.

### When $h<s$

There exists such a $w$ with
$$
      \|A_x(w/n-q)\|_\infty\le C\sqrt{\log(2+m/n)/n}.              \tag{4}
$$
Approximate the frequency by a multiset of $2^j n$ coordinates and halve repeatedly. To pass from $2r$ columns to $r$, form any pairing. Apply discrepancy to their half-differences and select one column in each pair according to the sign. The mean changes by at most $C\sqrt{\log(2+m/r)/r}$ in every component. Summing at $r=n,2n,\ldots$ and passing to the limit proves (4).

### The actual panel

Take $n=\lceil C_1 W\rceil$ with $C_1$ large enough. In the first regime (3) and in the second regime (4) give $A_x w\ge\mathbf1$. In the latter case use $W=R^2\log(2+m/W)$ and $n\ge C_1 W$. Thus $x$ beats every other profile by at least $B$ at $w$.

Take all candidate words $w$ of total $n$, restricting to support at most $s$ in the first regime. For each, query $w$ and all $w+e_i$. The vector with entries $H_A(w+e_i)-H_A(w)$ dominates a winner at $w$. For the word just established it equals $x$, since $x$ continues to win on all the extensions, with ties allowed. Every profile appears, and the distinct coordinatewise minimal vectors give exactly the family.

The number of anchors $w$ is at most
$$
 \binom ds\binom{n+s-1}{s-1}\quad(h=s),\qquad
 \binom{n+d-1}{n}\quad(h<s).
$$
The elementary bound $\binom{v}{k}\le(ev/k)^k$ gives logarithm $O(E)$ in each case, with the second binomial in the first formula equal to one for $s=1$. Multiplying by $(d+1)(t+1)$ handles the extensions and repetitions. After division by $d+t$ this contributes at most $\log(2d)$ to the log bound, absorbed by $E$. This proves both upper bounds.

## 3. A set of signed tests

We record a standard random-polytope ingredient and the additional separations needed for the profiles. For a large enough integer $D$, and $m\ge K_0D$ with $K_0$ an absolute constant, there is a set $\mathcal V\subset\{-1,1\}^D$ of size at most $m-1$ satisfying
$$
 \begin{aligned}
 |v\cdot\mathbf1|&\le D/16,\\
 v\cdot v'&\le D/16\qquad(v\ne v'),\\
 \max_{v\in\mathcal V}v\cdot z&\ge c_0\sqrt{\beta(D)/D}\,\|z\|_1
                       \qquad(z\in\mathbb R^D).
 \end{aligned}                                                    \tag{5}
$$
The last inequality means that their convex hull contains a scaled cube. Compare the stronger inclusion in [Litvak, Pajor, Rudelson and Tomczak-Jaegermann, Theorem 4.6](https://websites.umich.edu/rudelson/papers/rand-matr.pdf#page=27). Here is an elementary argument for the particular form needed.

Take $M=\lfloor\min\{(m-1)/2,\exp(\kappa D)\}\rfloor$ independent uniform sign vectors and include their negatives. Take $\kappa>0$ sufficiently small. By [Hoeffding’s exponential bound](https://doi.org/10.1080/01621459.1963.10500830) for sums of independent signs, a union bound gives the first two lines with probability tending to one, since two independent rows also have a sign sum as dot product. Antipodal pairs meet the one-sided bound automatically. Let $\sigma=\tfrac14\sqrt{\log(M/D)/D}$, decreasing $\kappa$ if necessary so $2\sigma<1$.

For any nonzero $z$ a random sign row $v$ satisfies
$$
             \Pr(v\cdot z\ge \tfrac12\sigma\|z\|_1)
                    \ge c_1\exp(-4\sigma^2D).                     \tag{6}
$$
If $\|z\|_2\ge\sigma\|z\|_1$, the fourth moment is at most $3\|z\|_2^4$. The second-moment inequality on the square and symmetry give probability at least $3/32$. Otherwise bias the signs independently to means $2\sigma\,\operatorname{sign}z_j$. Under this law the mean of the dot product is $2\sigma\|z\|_1$ and its variance is at most $\sigma^2\|z\|_1^2$. Chebyshev gives probability at least $5/9$ for the desired event. The biased density relative to the original law has second moment at most $(1+4\sigma^2)^D$. Cauchy–Schwarz now gives (6).

Failure of full span has probability at most $\binom{M}{D-1}2^{-(M-D+1)}$. A proper subspace contains at most half the sign vectors, as seen by conditioning on all but one coordinate in a nontrivial linear equation. In full dimension the symmetric convex hull has zero in its interior. If the cube of radius $\sigma/2$ is not contained, some facet has support height strictly below $(\sigma/2)\|z\|_1$ in its normal direction $z$. Its plane is determined by $D$ affinely independent signed sample points, all with different underlying indices. Conditional on these choices, (6) rules out each remaining independent row with probability at least $c_1(M/D)^{-1/4}$. Thus the bad-facet probability is at most
$$
      2^D\binom MD \exp\{-c_1(M-D)(M/D)^{-1/4}\}.
$$
The exponential dominates the prefactor for sufficiently large $M/D$. Increasing $K_0$ and the minimum $D$ ensures this. Since $\log(M/D)\gtrsim\beta(D)$ the result follows.

## 4. Matching obstructions for large $R$

Choose a large absolute constant $K$ and let $D=\lfloor h/K\rfloor$. First assume $D$ is large enough for Section 3 and $R\ge R_0$, where $R_0$ is another large absolute constant. Take $K$ large enough that $m\ge K_0D$ and $D+1\le d$. A useful common error scale is
$$
            \delta=16/R,\qquad
            \epsilon=\frac{\delta}{c_0}\sqrt{\frac D{\beta(D)}} .
$$
We can ensure $\epsilon\le1/1024$ by choosing $K,R_0$ appropriately. Indeed $\beta(D)\ge\min(D,\beta(h))$. If $\beta(D)=D$ use $R_0$, and otherwise use $D\le h/K$ and $h\le R^2\beta(h)$. Moreover
$$
                D/\epsilon\asymp R\sqrt{D\beta(D)}
                                \gtrsim W,                       \tag{7}
$$
since $D\ge h/(2K)$ and $\beta(D)\ge\beta(h)/(2K)$. All constants here are absolute.

### Hiding a profile from every short word

Distinguish $D$ active coordinates and one reserve. Put $p_i=2\epsilon/D$ on the active coordinates, the remaining mass on the reserve, and zero elsewhere. Let $p_T$ denote the vector on the active set $T$. Extend each $v$ in (5) by zeros. Define
$$
 \begin{aligned}
 x^0&=(B/2)\mathbf1,\qquad \lambda=B/8,\\
 y^v&=x^0+\lambda\big(v-(v\cdot p_T)\mathbf1\big)
                         -\tfrac32g\,\mathbf1 .
 \end{aligned}                                                    \tag{8}
$$
The notation $v\cdot p_T$ uses only the $D$ original entries. Vary $x$ within the open box $\|x-x^0\|_\infty<g/4$. All scores are in $[0,B]$. The profile $x$ wins by at least $5g/4$ at $p$.

Every rival is also protected. Use the uniform frequency on the positive entries of its own sign row $v$. There $v$ has mean one, while any different row $w$ has mean
$$
           \frac{w\cdot\mathbf1+w\cdot v}{D+v\cdot\mathbf1}
                         \le 2/15.
$$
The offsets have absolute value at most $2\epsilon$. This gives a lead of at least $g$ over the candidate and every other rival for $R_0$ sufficiently large. In particular these obstructions persist when all the competitors themselves must be observable with a margin.

If a normalized measurement $q$ allows $x$ to win, even in a tie, (8) requires $v\cdot(q_T-p_T)\le\delta$ for all $v$. Hence by (5)
$$
                          \|q_T-p_T\|_1\le\epsilon .
$$
For a word of length at most $D/(4\epsilon)$, every active frequency is either zero or at least $4\epsilon/D$. Its total distance is at least $2\epsilon$. Thus **every** such reading comes entirely from the fixed rivals throughout the moving box. This proves (1) from (7), even against an adaptive search.

### Hiding many different locations from a fixed panel

Use $D$-subsets $T$ of the $d$ coordinates with pairwise intersections at most $D/2$. One can retain at least $\exp(cD\log(ed/D))$ sets. For a fixed $T$ the probability that another uniform $D$-set contains more than half of it is at most $2^D(D/d)^{D/2}$ by the union bound. Greedy deletion gives the stated size since $d/D\ge K$ is large.

Within each $T$ allow any probability vector
$$
           p=(1-\alpha)\,\mathbf1_T/D+\alpha p',
                  \qquad \alpha=1/32,\qquad p'\in\Delta_T.
$$
Keep $x^0,\lambda$ and the moving box as in (8). Replace the rivals by
$$
       y^v=x^0+\lambda
          \big(v-(v\cdot p_T)\mathbf1_T+\mathbf1_{T^c}\big)
            -\tfrac32g\,\mathbf1 .                              \tag{9}
$$
The same verification works, since $|v\cdot p_T|\le1/16+\alpha<1/8$. For a direction $q$ to allow any candidate to win, with $w=\sum_{j\notin T}q_j$, we need
$$
            \max_v v\cdot(q_T-(1-w)p_T)+w\le\delta.
$$
This forces $w\le\delta$ and $\|q_T-(1-w)p_T\|_1\le\epsilon$. Extending $p$ by zeros gives $\|q-p\|_1\le3\epsilon$, since $\delta\le\epsilon$ after taking $c_0\le1$. The uniform distributions on distinct chosen sets have distance at least one. Consequently $q$ can serve at most one chosen $T$.

For fixed $T,q$, the relative volume of compatible $p$ among the allowed $p$ is at most $(6\epsilon/\alpha)^{D-1}$. In $D-1$ free coordinates the $\ell_1$ ball of radius $3\epsilon$ has volume $(6\epsilon)^{D-1}/(D-1)!$, whereas the allowed simplex has volume $\alpha^{D-1}/(D-1)!$. At each $T,p$, all compatible measurements must span after $t$ deletions, because $x$ varies in a full open box and every incompatible measurement comes entirely from the fixed rivals. Therefore
$$
          \frac{N(t)}{d+t}\ge
             \exp(cD\log(ed/D))
                 \left(\frac{\alpha}{6\epsilon}\right)^{D-1}.
$$
Here $\alpha/(6\epsilon)>2$ and by (7) it is at least an absolute positive multiple of $W/h$. Taking logarithms gives the lower half of (2).

### The bounded-$h$ cases

If $D$ is below the absolute threshold used above, $h$ is bounded. When $h<s$, $R$ is also bounded since $h=R^2\log(2+m/h)$. When $h=s$ we have $W\le sR=O(R)$. The lower bound $L_*\gtrsim R$ follows from the earlier pair obstruction, because every word below the shortest cap misses a varying coordinate at some strong winner. For fixed panels the pair lower bound $d(d+t)$ handles the term $O(\log d)$. If $h=s\ge2$ and $R$ is large, the fixed-$s$ estimate (3) in the companion note supplies the remaining $(s-1)\log R$ order. All constants are absolute here since only boundedly many $s$ occur.

## 5. Strong leads, including $g>B/2$

It remains to prove the lower bounds for $1+\xi\le R\le R_0$. Constants in this section may depend on $\xi$. In this range $h\asymp\min(d,\log(2+m))$ and $W\asymp h$. This follows from the definition of $u$, with $m=\infty$ interpreted as before. Take $D=\lfloor c_\xi h\rfloor$ for a sufficiently small constant. Bounded $D$ is handled by the pair argument. Assume $D$ is large.

Set $\zeta=1-1/(1+\xi)$, so $g/B\le1-\zeta$. Reserve $D$ coordinates for a common code and let the other $d-D$ coordinates be a pool $P$. There exist at least $\exp(c'_\xi D)$ equal-size nonempty subsets of the reserved block with pairwise relative intersection at most $\zeta/4$. Indeed choose subset size $\lfloor \rho D\rfloor$ for sufficiently small fixed $\rho$. For a fixed subset of size $l$ the probability of intersection above $\zeta l/4$ is at most $2^l(l/D)^{\zeta l/4}$. Greedy selection suffices.

Choose a small fixed $\theta>0$ so that for $j=\lfloor\theta D\rfloor$ one has $j/D\le\zeta/4$ and $\binom Dj\le\exp(c'_\xi D)$. By decreasing $c_\xi$ we also have $\binom Dj+1\le m$ and can choose at least $\exp(c''_\xi D\log(ed/D))$ different $D$-subsets $T\subset P$ with pairwise intersection at most $j$. For the last assertion, given one $T$ the fraction with intersection at least $j+1$ is bounded by
$$
          \binom D{j+1} (D/|P|)^{j+1}.
$$
Use $\binom D{j+1}\le(eD/(j+1))^{j+1}$, take $|P|/D$ sufficiently large and apply greedy selection again.

Fix $T$ and work in units of $B$. Index rivals by all $j$-subsets $S$ of $T$, assigning each a distinct reserved codeword $C_S$. With $\varepsilon=\zeta/32$, set the scores as follows.

| Position | Candidate | Rival indexed by $S$ |
|---|---:|---:|
| In $T$ | $1-\zeta/4$ | $1$ on $S$, $0$ elsewhere in $T$ |
| In $P\setminus T$ | $\varepsilon$ | $1$ |
| In the reserved block | $\varepsilon$ | $1$ on $C_S$, $2\varepsilon$ elsewhere |

Allow every candidate entry to vary by less than $\varepsilon/2$. The uniform distribution on $T$ exposes the candidate by more than $1-\zeta$. The uniform distribution on $C_S$ exposes the corresponding rival by more than $1-\zeta$ because the other codewords have relative intersection at most $\zeta/4$.

When the candidate can win, comparison with every $S$ gives
$$
         q(P\setminus T)+q(S)<q(T),                             \tag{10}
$$
where $q(E)$ denotes mass on $E$. Indeed $q(T)>0$, the reserved block has strictly negative gains, and the coefficient $1-3\varepsilon/2$ on $q(P\setminus T)$ in the rival's advantage exceeds the candidate's maximum entry on $T$. This also proves (10) for ties. Any word using at most $j$ active positions of $T$ violates (10) for some $S$. Thus the length must exceed $j=\Omega_\xi(h)$.

A normalized direction can serve at most one chosen $T$. If it served both $T$ and $T'$, arrange $q(T')\ge q(T)$ and take $S$ containing $T\cap T'$. Then $q(P\setminus T)+q(S)\ge q(T')$, contradicting (10). The open candidate box again requires $d+t$ directions per location. The number of locations gives $\log(N(t)/(d+t))\gtrsim_\xi h\log(ed/h)$, completing (2) since $W/h$ is bounded here. ∎

## 6. What the bounds do and do not recover

The optimal length measures when the numerical profiles can first be forced, even with all shorter words available. In the lower construction the invisible profile can move through a full-dimensional open set. In the upper construction one additional copy in each coordinate reads out an exposed profile. Neither argument assumes access to the identity of a winner.

The discrepancy bounds and random-polytope estimates are earlier mathematics. The deductions here impose a positive exposure margin on every rival, allow all shorter words in the lower bound, and track the cost of locating each possible frequency with a single fixed panel. No external priority claim is made. The [exact three-copy result](three-copies.md) resolves part of the range near $g/B=1$. The estimates here leave the general constants as $g/B$ approaches one unresolved, and they do not identify the smallest adaptive query count at the optimal length cap.

