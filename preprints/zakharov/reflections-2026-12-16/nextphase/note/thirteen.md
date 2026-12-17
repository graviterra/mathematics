# A stronger parity inequality with one private site per carrier

Assume the 123-vertex setting and notation of [the twelve-carrier exclusion](twelve.md), with a single private site on each carrier. This proposed written argument gives **at least fifteen carriers**. The first estimate excludes thirteen, and the refinement below excludes fourteen. It uses the same slot conventions, so $H$ counts vertex pairs in this slot with a midpoint on exactly two carriers, but $e$ counts sites of this color on exactly two carriers, regardless of the color of their endpoints. The charge $\sum H\le4\sum e$ is global.

We prove, for each remaining slot,
$$
 10n+28e\le 24+10w+7H,\qquad w=D+8-4n. \tag{1}
$$
Summing gives $50\cdot123\le104(32-M)+320M=3328+216M$. At thirteen carriers this would say $6150\le6136$.

## Small slots

If $e>0$, use the bounds in the twelve-carrier proof. At $e=1$ we have $n\le3$. With $n=3$, the vertex meeting both carriers of the pair site has degree at least three, and the other vertices each have degree at least two. When $D=7$ those other vertices have degree exactly two. Each meets the both-carrier vertex on a further carrier, since its private midpoint with the pair site is already used. Hence $H\ge2$ here. For $n=2$ we have $D\ge4$, and for $n\le1$ even $D\ge0$ suffices.

At $e=2$ we have $n\le2$. With $n=2$ and $D=5$ the patterns must be $ABC,BC$ for the pair sites $AB,AC$, so $H\ge1$. For $n=1$ the degree is at least two. At $e=3$ we have $n\le1$, with degree at least three when occupied. These give (1).

For $e=0$ and $n\le3$ use $w\ge2$. For $n=4,5$ let $b$ count degree-two vertices. All degrees are at least two and $b\le3$. At $b=3$ use $D\ge3n-3$ and $H\ge3(n-3)$ from the triangle argument. Otherwise $D\ge3n-b$ suffices at four. At five, each degree-two vertex has at least two pair contacts, so $H\ge2$ for $b=1$ and $H\ge3$ for $b=2$. This proves (1) in these cases.

## Large slots with at least one degree-three vertex

Now $n\ge6$, $e=0$, and all degrees are at least three. Write $m$ for the number of degree-three vertices and $z$ for the number with degree at least five. Thus $w\ge8-m+z$, so it suffices to show
$$
 10(n+m)\le104+10z+7H. \tag{2}
$$

For $m>0$ we use the established estimates $m\le6$, $n\le13$ and $2H\ge m(n-7)$. Also
$$
 H\ge m(n-7)-\binom m2 ,
$$
since summing the pair contacts required at degree-three vertices counts at most $\binom m2$ contacts twice. Use the further lower bounds $H\ge3,6$ at $m=5,6$, respectively. These suffice except at the following five profiles, as checked by the short integer calculation below. In each listed case $z=0$ and $H$ is the minimum allowed by those bounds.

~~~python
from math import comb
exceptions = []
for m in range(1, 7):
    for n in range(6, 14):
        h = max(0, (m*(n-7)+1)//2, m*(n-7)-comb(m, 2),
                {5: 3, 6: 6}.get(m, 0))
        gap = 10*(n+m)-104-7*h
        if gap > 0:
            assert gap <= 7
            exceptions.append((m, n, h))
assert exceptions == [(4,7,0),(4,8,2),(5,8,3),(5,9,5),(6,9,6)]
~~~

The triples must be distinct in these profiles. Indeed a triple occurring at least three times would exclude every vertex not containing it, since a common proper intersection permits at most two midpoints. At most four vertices contain the triple. A doubled triple together with two or three other triples forces at least four or six pair contacts respectively.

For each degree-three vertex $x$ let $c_x$ count all vertices containing its triple, including itself. At most three partners meet it in just one letter, so $\sum_x c_x\ge m(n-3)-2H$. With distinct triples each degree-four vertex contains at most four triples. If it contains $k$ of them, then $\binom k2\le H$, since any two contained triples meet in two letters.

| $m,n,H$ | lower bound on $\sum c_x$ | upper bound $m+(n-m)k_{\max}$ |
|---|---:|---:|
| $4,7,0$ | 16 | 7 |
| $4,8,2$ | 16 | 12 |
| $5,8,3$ | 19 | 14 |
| $5,9,5$ | 20 | 17 |
| $6,9,6$ | 24 | 18 |

Each profile is therefore impossible.

## Degree four and higher

For $m=0$, restrict to the $r=n-z$ vertices of degree four. Write $H_4\le H$ for the number of pairs among these meeting in exactly two carriers. We prove $10r\le104+7H_4$, which suffices for (2). This argument refines the omission count in [the two-private-site proof](eleven.md).

Call two vertices close if their four-letter sets share at least three letters. At any vertex $x$ there are at most four single-letter contacts, and at most twelve close neighbors. The latter follows since each of its four triples lies on at most four vertices including $x$. Thus $r\le29$ from the additional twelve possible pair contacts, using two sites on each of the six pairs. Write $h_x$ for the number of pair contacts at $x$ among the degree-four vertices.

Suppose $10r>104+7H_4$, so $r\ge11$. The average of $h_x$ is below $2(10r-104)/(7r)$, less than two through $r=29$. Choose $x$ with $h_x\le1$. When $r\le16$ this average is below one, so choose $h_x=0$ there.

Two vertices $x,y$ meeting in one letter have disjoint close neighborhoods. A common close neighbor would force them to share at least two letters. Counting these neighborhoods among the other $r-2$ vertices gives
$$
 (r-5-h_x)+(r-5-h_y)\le r-2,\qquad h_x+h_y\ge r-8.
$$
For $r\ge17$ the chosen $x$ has at least three single-letter neighbors since it has at most twelve close neighbors and at most one pair contact. Any three of them give $H_4\ge3(r-9)-3$ by subtracting possible double counts, contradicting the supposed violation.

For $11\le r\le16$ even one single-letter neighbor would give $H_4\ge r-8\ge(10r-104)/7$. Thus all other vertices are close to $x$. Write $a$ for the number with its identical pattern. If $a\ge2$, grouping nonidentical neighbors by their omitted letter gives $r\le a+4(4-a)\le10$, impossible. Hence $a=1$, $r\le13$ and two omission groups have three members each.

Each nonidentical pattern in a group occurs at most twice. Indeed a four-letter set of normalized normals spans dimension at least three. If it spans only three, the corresponding face of the hull of normals is a quadrilateral. Any other carrier set containing three of those letters must then contain the entire quadrilateral, since any three vertices span its plane. This is impossible for two different close patterns of size four. Thus a nonidentical pattern spans dimension four and cuts out at most a line of original vertices, giving the bound two.

In each full omission group the three extra letters therefore have multiplicities at most two. Across two full groups, at most five of the nine cross-pairs can have equal extra letters, since the maximum dot product of the two multiplicity lists is $2^2+1^2=5$. Every other cross-pair meets in exactly two letters. Hence $H_4\ge4$, impossible at $r\le13$ under the supposed violation. This finishes (2), hence (1) and the exclusion.

## Further refinement excluding fourteen

Assume $M=14$. Then there are 18 slots and $\sum w\le 32\cdot14+8\cdot18-4\cdot123=100$. We sharpen the charge on pair sites and keep track of a particular equality pattern among degree-four vertices.

For a slot write $u$ for the number of its $e$ pair sites whose carrier pair has only one pair site in the entire hull. We have
$$
 \sum H\le \sum(3e+u).
$$
Indeed a pair with only one site gives at most four vertex pairs. For a carrier pair with two sites, the two corresponding matchings together form disjoint paths on at most four vertices each. The edges alternate between the two midpoints, so every two steps give the same nonzero translation, excluding cycles. A fifth vertex on a path would give three collinear vertices. There are at most nine vertices on both carriers. Each path of at most four vertices uses at most three quarters as many edges as vertices, so at most six edges occur in total.

We prove the inequality
$$
 n+2e+\tfrac23 u\le 1+w+\tfrac23 H+\epsilon, \tag{3}
$$
where $\epsilon=0$ except for the following pattern. After deleting vertices of degree at least five there are exactly ten vertices, all of degree four, with two copies of each four-subset of a fixed set of five carriers. For such a slot allow $\epsilon=1$.

There are at most four slots with this pattern. Each pair of the five carriers contains six of the ten vertices, so two slots cannot use carrier sets with two letters in common, by the nine-vertex cap. Five sets of size five among fourteen letters would have at least $25-14=11$ repeated incidences. But each pair of sets can intersect at most once, and $\sum_i(d_i-1)_+\le\sum_i\binom{d_i}2\le10$ for the letter multiplicities $d_i$. Thus (3) suffices. On summing we would obtain $123\le18+100+4=122$.

### Verification for small slots

If $e>0$ and $u>0$, no matching vertex can contain both letters of a carrier pair counted by $u$. Its midpoint with that site would be a second pair site. The bounds in the [twelve-carrier note](twelve.md) therefore give the following possibilities.

* For $e=1$ we have $n\le2$, with $w\ge4$ at two.
* For $e=2$ we have $n\le1$, with $w\ge6$ at one.
* For $e=3$ we have $n=0$.

These imply (3), even with $u=e$. If $u=0$ and $e>0$ the small-slot bounds from (1) suffice directly. In particular at $e=1,n=3,w=3$ the two pair contacts there are used.

For $e=0,n\le3$ use $w\ge2$. At $n=4$ a degree-two vertex needs at least one pair contact. If there are three degree-two vertices the triangle gives $H\ge3$ and $w\ge1$. With two degree-two vertices they cannot have the same pattern $AB$. Any third vertex meeting them in one letter gives two private midpoints there, and one meeting them in both gives three midpoints on the pair including that of the original double. Hence their required contacts are distinct and $H\ge2$, $w\ge2$. In the remaining cases $w\ge3$.

At $n=5$ use the count $b$ of degree-two vertices again. Each such vertex needs exactly two pair contacts, and one private contact at each letter. As above, no degree-two pattern can repeat.

* At $b=3$ the triangle gives $H\ge6$.
* At $b=2$ write the two patterns as $AB,AC$. We have $H\ge4$. If $w=1$ the other vertices all have degree three. Both pair partners of $AB$ must contain $C$, since the vertex on $AC$ already has its private midpoint on $A$ with $AB$. Thus both have pattern $ABC$. The last vertex contains $BC$ and misses $A$, giving two further pair contacts with the $ABC$ vertices.
* At $b=1$ we have $w\ge2,H\ge2$. When $w=2$ the other four vertices all have degree three. The two partners containing $AB$ each have to meet the partner on $A$ but not $B$ beyond $A$, since that partner has already used its private midpoint with $AB$. Such contacts are pair contacts, giving $H\ge4$.
* At $b=0$ we have $w\ge3$. Equality requires five triples, which give $H\ge3$.

This proves (3) in all small slots.

### Deleting the vertices with at least five carriers

For $n\ge6$ we have $e=0$ and all degrees at least three. Deleting a vertex of degree $d\ge5$ lowers $w$ by $d-4\ge1$ and cannot increase $H$. Thus proving (3) on the remaining vertices is sufficient. In this count reuse $n,H,w$ for the restriction, allowing $n$ to become small. With $m$ degree-three vertices the task is now
$$
 3(n+m-9)\le2H+3\epsilon ,
$$
since the other vertices have degree four. This holds for $n\le4$.

### At least one triple

Assume $n\ge5,m>0$. A triple occurring three times would exclude every vertex meeting it in a proper subset, and at most four vertices contain it. If a triple occurs twice, every vertex meeting it in a proper subset must have a pair contact with each of its two copies. Thus $H\ge2(n-4)$, which suffices since $m\le5$ with a repeated triple.

For distinct triples use $m\le6$ and $n\le13$. Write $h$ for the number of pair contacts among the $m$ triples. Thus
$$
 \binom m2-\lfloor3m/2\rfloor\le h\le\min(H,\tbinom m2).
$$
At a triple $x$, write $s,t,g$ for its numbers of partners meeting it in one, three and two letters respectively. Then
$$
 s+t+g=n-1,\qquad s\le3,\quad t\le\min(3,n-m),\quad g\le6 .
$$
In addition **$g+st\le H$**. Each of the $s$ partners has used its private contact with $x$. It must meet each of the $t$ containing vertices on another letter as well. These vertices have just one extra letter beyond the triple, so all $st$ contacts are pair contacts distinct from the $g$ at $x$.

Sum over the $m$ triples. We have $\sum g\le H+h$, since only contacts among the triples are counted twice. A degree-four vertex containing $k$ of the triples requires $\binom k2\le h$. With $k_*$ the largest such integer through $\min(m,4)$,
$$
 H+h\ge m(n-4)-\min(3m,k_*(n-m)).
$$
Indeed $\sum t\le\min(3m,k_*(n-m))$ and $s\le3$.

The following finite arithmetic check exhausts just the integer bounds above for a hypothetical strict violation of $3(n+m-9)\le2H$. It does not enumerate configurations.

~~~python
from math import comb

tested = 0
for m in range(1, 7):
    for n in range(max(m, 5), 14):
        for H in range(max(0, (3*(n+m-9)+1)//2)):
            for h in range(max(0, comb(m, 2)-3*m//2), min(H, comb(m, 2))+1):
                tested += 1
                k = max(j for j in range(min(m, 4)+1) if comb(j, 2) <= h)
                if H+h < m*(n-4) - min(3*m, k*(n-m)):
                    continue
                contacts = [g for s in range(4) for t in range(min(3, n-m)+1)
                            for g in range(7) if s+t+g == n-1 and g+s*t <= H]
                assert not contacts or H+h < m*min(contacts)
assert tested == 771
~~~

### Only degree-four vertices

Use the close-neighbor count from the preceding section with $r=n$, $H_4=H$. We need $2H\ge3(r-9)$ apart from the specified exception. Suppose this fails, so $10\le r\le29$. Choose $x$ minimizing $h_x$. The average is below $3(r-9)/r$, so $h_x=0$ through $r=13$, $h_x\le1$ through $r=27$, and $h_x\le2$ always. The last bound already forces $r\le19$ by the twelve close neighbors and four single-letter partners, so $h_x\le1$.

Let $s$ count the single-letter partners of $x$. With $s\ge2$ any two such partners have at least $r-8-h_x$ pair contacts each, by disjoint close neighborhoods. Hence $H\ge2(r-8-h_x)-1$. For $r\le13$ use $h_x=0$ and otherwise $h_x\le1$. Both contradict $2H<3(r-9)$. With $s=1$ the single-letter partner $y$ cannot be close to any of the $r-2-h_x$ close neighbors of $x$. Since one of its four singleton contacts is already used with $x$, it has at least $r-5-h_x$ pair contacts. None are counted by $h_x$. Hence $H\ge r-5$, enough since $r\le15$ by the twelve close neighbors of $x$.

Thus $s=0$. The subfamily consisting of $x$ and its close neighbors has size $R=r-h_x$, with $10\le R\le13$. As before group by omitted letter, with $a$ copies of $x$'s pattern, $R\le a+4(4-a)$ and each particular replacement pattern used at most twice. For $R\ge11$ we have $a=1$ and at least $R-9$ full groups of three. Each pair of full groups contributes at least four contacts. This gives $H\ge4,12,24$ for $R=11,12,13$ respectively, enough even when $r=14,R=13$.

Finally $R=10$ forces $r=10,h_x=0$ and $H\le1$. If $a=1$, some group of three must coexist with another of size at least two. Their cross-pairs give at least two contacts since one replacement letter appears at most twice in the full group. Hence $a=2$, and each of the four groups has size two. Different replacement letters across two groups would give at least two contacts. Thus all replacements are identical, yielding exactly the exceptional configuration in (3). The allowed $\epsilon=1$ suffices and completes the proof.
