# The exact eventual size of a disappearing premise

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [Geometric equivalence](DESCENT.md) · [Parity upper bound](NEAR-PARITY.md) · [Integer verifier](checks/ceiling.py) · [Run log](checks/ceiling.log)

**Theorem.** Keep a single label across copies. Add the probe scores and take the maximum over labels. Let $H(d,N)$ be the largest number of rivals in a minimal premise hiding one root through $N$ copies with $d$ probes. Let $J(d,N)$ additionally require this to be the sole nontrivial implication and to disappear at the next copy. Write $C_d=\max_{N\ge1} H(d,N)$. Then
$$
 \boxed{
 C_d =
 \begin{cases}
 1 & d=1,\\
 2 & d=2,\\
 5 & d=3,\\
 2^d-2 & d\ge4 .
 \end{cases}} \tag{1}
$$
For $d\ge2$ both finite-budget maxima eventually equal $C_d$. In dimensions two and three the [exact small-dimensional theorem](FINITE-STABILIZATION.md) gives all values. In dimension one the ordering is fixed, so no nontrivial implication can disappear.

Here is a quantitative statement for every $d\ge4$. Set
$$
 T_0(4)=30,\qquad T_0(d)=9d+12\quad(d\ge5),
 \qquad S=\langle3,7,11\rangle=\{0,3,6,7\}\cup\{n\in\mathbb Z:n\ge9\}.
$$
For every $T\in T_0(d)+S$ we have
$$
 \boxed{J(d,T-1)=H(d,T-1)=2^d-2.} \tag{2}
$$
In particular all budgets $N\ge38$ work for $d=4$, and all $N\ge9d+20$ work for $d\ge5$. These are **sufficient** cutoffs. The exact set of exit times in (2) is optimal for the specific family of signed cubes below, even allowing separate choices of signs for each tail coordinate. Optimality of these times among all possible configurations remains open here.

The [upper bound](NEAR-PARITY.md#1-missing-parity-classes) is independent of the construction. The lower bound is a written proof with a fixed integer certificate. All dependence on dimension enters through vertices of ordinary cubes. The simple cases are worth spelling out.

| Probes | Old budget | Indispensable rivals | Unique winning count vector at the next copy |
|---:|---:|---:|---|
| 4 | 29 | 14 | $(11,7,3,9)$ |
| 5 | 56 | 30 | $(11,7,3,9,27)$ |
| 6 | 65 | 62 | $(11,7,3,9,27,9)$ |

The [four-probe scores](checks/four-probes-fourteen.json) give a direct check on 40,919 old and 5,456 next vectors. The first win scores 4,261 against 4,220. For the [six-probe scores](checks/six-probes-62.json) the proof avoids enumeration of the large budget grid.

## 1. A fixed list and a cube over each entry

Use coordinates $p=(a,b,c,u,v)\in\mathbb Z^5$ and, for $d=5+k$, an additional $t\in\mathbb Z^k$. Write $p_i$ for entry $i$ in the following list. Each five-digit string gives the five coordinates. Indices start at zero. Entries 34 and 35 are **candidates only**.

~~~text
 0– 9   11100 11200 21311 12222 01200 12111 02111 02211 11211 21211
10–19   12100 02300 03122 11111 11110 11210 12221 12210 11101 02112
20–29   11201 02101 02212 02201 21212 12112 21201 12101 03123 21312
30–35   12211 02102 02202 21202 01101 02301
~~~

Let $q=(p_{30},0)$ be the designated first win. For $0\le i\le33$ put
$$
 \sigma_i=-1\quad\text{on }\{2,10,17,18,20,26,27,29,30,33\},
 \qquad \sigma_i=1\quad\text{elsewhere}.
$$
Take as contacts $(p_i,t)$ with $t\in\{0,\sigma_i\}^k$, subject to two changes.

* At 4 and 11 retain only the zero tail.
* At 30, 31, 32 and 33 omit the zero tail. In particular for $k=0$ none of these four rows contributes a contact.

The count is $28\cdot2^k+2+4(2^k-1)=2^d-2$. With tail zero, the first 30 projections together with $0,p_{30}$ give all five-bit parity classes. At any nonzero tail parity the 32 indices other than 4 and 11 give all classes. Thus $D=\{0\}\cup V\cup\{q\}$ represents all parities exactly once.

**Dimension four.** Use the first fourteen entries and $p_{30}$ on the slice $u=v$, dropping the last coordinate. These and zero give all sixteen parities. They are a subset of the five-dimensional set. Every property proved below about emptiness and the contact rays therefore passes to this slice. In all dimensions $2p_{30}=p_0+p_6+p_8$ uses only available zero tails.

## 2. A small projected calculation

We must show that the convex hull of $D$ has no additional lattice point and every contact is outside the cone on all the others, including $q$. The only fixed calculation uses the five projected coordinates. For a geometric verification by hand see [the coordinate faces](FACES.md).

Put $H(p)=6a+10b+3c-3u+v$. Each of $p_0,\ldots,p_{33}$ has $16\le H\le30$. The following 22 forms, written as rows in the same order of coordinates, are nonnegative on all 34 projections.

~~~text
 3  4 -2 -2 -1       0  2 -1  1  0
 1  2 -1  1 -1       2  2 -1 -2  0
 4  3 -1 -4  0      -1  1  0  0  1
-1  2  0  0  0       0  0  0  0  1
 0  0  0  1  0       0  1  0 -1  0
 1  0  0 -1  1       1  0  0  0  0
 1  2  0  0 -2      -1  0  1  0  0
 0  2  1 -2 -1       1 -1  1 -1  2
 1 -1  1  0  1      -1  0  2 -1  0
-1  0  2  1 -1       4 -3  2 -2  6
-1 -1  3 -1  1      -1 -1  3  0  0
~~~

Here are the two checks. Each uses only addition, multiplication and comparisons of small integers.

1. Any nonzero integral projection in the hull is in the box
   $$
   0\le a,u\le2,\quad 1\le b,c\le3,\quad 0\le v\le3.
   $$
   Indeed $b,c$ are positive on every nonzero generator. Projection zero can only come from the origin. Of the $3^4\cdot4=324$ box points, keeping $H\le30$ and nonnegativity on all 22 forms leaves exactly $p_0,\ldots,p_{35}$.
2. For each $i$ sum all displayed forms that vanish at $p_i$ and call the sum $F_i$. A nonnegative conic expression for $p_i$ can use only $p_j$ with $F_i(p_j)=0$. Apart from $i=30$ and the following table, the only possible index is $i$ itself. The second column lists the possible **other** indices. The final columns give extra forms used below.

| $i$ | Other indices $A_i$ | $B_i$ | $U_i$ |
|---:|---|---|---|
| 18 | 27, 33 | $-2a+b$ | $a+b$ |
| 19 | 22, 28, 31, 32 | $c+4u-3v$ | $2b+c-u$ |
| 20 | 4, 33 | $-2a+b$ | $a+b$ |
| 23 | 4, 11, 21, 31, 32 | $2b-c-3v$ | $2b-c+v$ |
| 34 | 32 | $-v$ | $v$ |
| 35 | 4, 32 | $-v$ | $v$ |

For an ordinary projection the total weight at its sole possible index is one. An integral convex combination of corners of a signed unit cube is one of the corners, and every contributor with positive weight has the same tail. This proves both assertions for the ordinary projections, including when the zero corner was omitted.

## 3. The exceptional projections

For each row in the small table consider a conic representation of $p_i$ using only $A_i$. Direct substitution gives the following facts.

* $B_i(p_i)=-1$ and $B_i(p_j)\ge0$ for $j\in A_i$ unless $j$ belongs to $\{31,32,33\}$. Hence a positive weight on a compulsory nonzero tail is necessary.
* $U_i(p_i)>0$. On $A_i$ the form $U_i$ is nonnegative, and it is strictly greater than $U_i(p_i)$ except possibly at 4 and 11, where only the zero tail is allowed. Thus the sum of weights capable of carrying nonzero tails is strictly less than one.
* All tails in $A_i$ are in the same signed cube as the target, treating 34 and 35 as positive.

Consequently at least one tail coordinate is strictly between zero and the signed unit endpoint, and all coordinates have magnitude strictly less than one. If $k=0$ the compulsory indices are unavailable, so no such representation exists. This excludes candidates 34 and 35 altogether.

For the first four exceptions, a representation may also give mass $\theta$ to the target projection itself. Positivity of $H$ gives $0\le\theta\le1$. If $\theta<1$, dividing the remaining sum by $1-\theta$ gives the alternative just analyzed. Mixing its tail with the target cube still leaves a strictly fractional coordinate. For $\theta=1$ only the target cube occurs. Thus all integral points here are the chosen corners and each is extreme in the conic sense.

**At $p_{30}$.** For the convex hull, equality $H=30$ restricts contributors to $27,28,29,30,33$. All except 30 have $v>u$, so only 30 can contribute. Its tails, including the designated zero, are the entire negative unit cube.

For extremality in the cone we also need to exclude other conic representations of a nonzero corner there. Put
$$
 U_{30}=8a+6b-7u-v .
$$
It has value 12 at $p_{30}$, is strictly positive on all generating rows, and takes value at least 13 at all other indices with negative tails. In an expression using other projections, negative tails can therefore have total weight at most $12/13$. Every tail coordinate is strictly greater than $-1$. This remains true on mixing with a proper fraction of the target cube. A nonzero negative corner is impossible. This completes both geometric checks.

## 4. Physical counts and the exit time

Use the following row forms in the projected variables, and let $E=v-u$.
$$
\begin{array}{ll}
 R_1=2a+4b+c-u,& R_2=a+2b+c,\\
 R_3=a+b,& R_4=2a+3b+c-u .
\end{array}
$$
Their values at $p_{30}$ are $(11,7,3,9)$. On the slice $v=u$ they are a unimodular system. Indeed $b=R_1-R_4$, $a=R_3-b$, $c=R_2-a-2b$ and $u=2a+3b+c-R_4$. For $d=4$ use the four rows themselves. For $d=5+k$ take the following $d$ rows in order,
$$
 \boxed{R_1,\ R_2,\ R_3,\ R_4,\ R_1+R_2+R_4+E,\ (R_4+t_j)_{j=1}^k .} \tag{3}
$$
Subtracting rows recovers $E$ and all $t_j$, so the map is unimodular.

**Every contact is coordinatewise bounded above by the winner in these coordinates.** The small checks from the list are as follows. On all 34 rows, $1\le R_i(p)\le R_i(p_{30})$, $1\le R_1+R_2+R_4+E\le27$, and $R_4\ge2$. Moreover $R_4\le8$ at every projection allowing a positive tail coordinate. Thus every count coordinate is positive and no larger than the corresponding one at $q$. At least one inequality is strict by injectivity. The cost of $q$ is $30$ in dimension four and $30+27+9k=9d+12$ in higher dimensions.

To increase the exit time by $11\alpha+7\beta+3\gamma$ for arbitrary nonnegative integers $\alpha,\beta,\gamma$, add $\alpha R_1+\beta R_2+\gamma R_3$ to row four in dimension four or row five otherwise. This preserves unimodularity, positivity and all coordinatewise comparisons. It gives precisely the offsets in $S$, since $9,10,11$ are attainable and one can always add three.

By the [descent theorem](DESCENT.md) these points suffice. In brief, assign each contact its own gain negative there and positive at every other nonzero point of $D$. Adjust the gain by a positive multiple of the cost to make its value zero there. Every weak win of positive cost is now strict for the adjusted gains. Average it with the member of $D$ of its parity, repeatedly. Integrality and strictness persist. Distance to the hull at least halves, so the process lands at $q$. Reversing the steps shows that the starting vector is $q$ plus a nonnegative integer combination of the $q-p$ with $p\in D$. Every coordinate is therefore **at least** the prescribed winning count. This proves the unique first win, (2), and then (1). ∎

## 5. Explicit scores without optimization

For a contact with projection $p_i$ and tail $\sigma_i\mathbf1_I$, put $L=R_3$. Use $B_i,U_i$ from the small table when present. For other rows put $B_i=-L$ and $U_i=L$, retaining the special $U_{30}$ of Section 3. Set $h=21$ except at 30 where $h=21(k+1)$. A pre-transport gain on $(p,t)$ is
$$
 4 B_i(p)+L(p)
 +21\sum_{j\notin I}\sigma_i t_j
 +h\sum_{j\in I}\big(U_i(p)-U_i(p_i)\sigma_i t_j\big)+M F_i(p). \tag{4}
$$
Choose $M$ large enough to dominate the other terms wherever $F_i(p)>0$ on the list. For instance if the first terms are $g(p)+b\cdot t$, use the maximum of zero and $1+\|b\|_1-g(p_j)$ over those projections with $F_i(p_j)>0$.

At the target the first two terms are negative, of magnitude at most nine, and the others vanish. At any different corner over the target, at least 21 is gained. On another active projection in one of the four exceptional rows, all terms after $L$ are nonnegative. The first two terms together are positive except possibly at 31, 32 or 33, where they are at least $-19$. At those indices some tail coordinate must be nonzero, so if $I$ is empty the first sum contributes at least 21. If $I$ is nonempty the second sum contributes at least 21 by the strict upper form bound. Finally, at index 30 we have $I\ne\varnothing$. Over every other projection each summand in the second sum is at least one before multiplication by $h$, covering even the possible loss $21k$ in the first sum. This proves the private signs.

In four dimensions restrict (4) to $u=v$ and take $k=0$. In every dimension one may divide each row by the gcd of its entries. Compose on the right with the inverse of the physical count map. The result is integral. In each column use the largest of zero and all gain entries as the root score, and subtract the gain row for the score of its rival.

The [verifier](checks/ceiling.py) implements these formulas. Its default mode checks the finite arithmetic in Sections 1–4 and 6, exercises (4) through nine dimensions, and exhausts the four-dimensional count grid at the first specified exit. The universal assertions use the arguments above. The finite runs alone would not prove them.

## 6. Which costs are possible for these cubes?

This is an exact obstruction for the projections and omissions in Section 1. We allow a separate sign at every index in every coordinate. We assume only that each contact lies outside the cone on the others and that an integral cost has $0<\ell(x)<T=\ell(q)$ at each contact. Section 4 shows attainability by physical counts for every allowed $T$.

**Four dimensions.** The forms $R_i$ on the slice are a lattice basis. At indices $2,10,11,12$, respectively, the vector of differences $R(p_{30})-R(p_i)$ is the corresponding unit vector. Thus each of the four coefficients of $\ell$ is at least one. This gives $T-30\in S$ since $9\in S$.

**Sign constraints when $d=5+k$.** Flip each tail axis as needed so that index 30 has negative sign. For $k>0$ fix one tail coordinate. The following identities are read directly from the list.
$$
 \begin{aligned}
   3p_{18}&=p_{27}+p_{33},\\
   4p_{19}&=2p_{28}+p_{32},\\
   4p_{23}&=2p_4+2p_{21}+p_{32}.
 \end{aligned}
$$
In the first equation the signs on 27 and 33 must coincide. Opposite unit tails would cancel, contradicting extremality of $(p_{18},0)$. If the sign on 18 differed, lift both right-hand terms with their unit tails and add two copies of 18 with its opposite unit tail. This decomposes $5(p_{18},0)$ using other contacts. Hence 18, 27, 33 agree. In the second equation use one unit lift of 28 and one of 32 to rule out opposite signs. If 19 differs, use just the unit lift of 32 and add one opposite lift of 19. The third equation works in exactly the same way with both terms at 4 kept at zero. Thus 19, 28, 32, 21 and 23 agree in that coordinate.

Two further identities give
$$
 \begin{aligned}
 6p_{30}&=p_2+3p_{17}+p_{18}+2p_{19},\\
 21p_{30}&=11p_{17}+3p_{21}+p_{26}+3p_{28}+4p_{29}.
 \end{aligned}
$$
If 17, 27 and 28 were all negative, lift every term except 2 in the first identity with negative unit tail. This would decompose the corresponding corner over 30. If 17, 28 and 29 were all negative, the second identity gives the same contradiction by leaving only 26 at zero. All other tail coordinates can be zero. Thus in every coordinate **17 is positive, 28 is positive, or 27 and 29 are both positive**.

**Cost.** Write
$$
 \ell=A R_1+B R_2+C R_3+F R_4+s E+\sum_{j=1}^k \tau_j t_j,\qquad
 T=11A+7B+3C+9F .
$$
These are integer coefficients because the rows form a lattice basis. The negative unit lifts of 30 give $\tau_j\ge1$. Let $h_i$ be the sum of the $\tau_j$ where the sign of index $i$ is positive. At 17, 27, 28, 29 and 11 the zero-tail gaps from $T$ are respectively $s,B-s,F-s,A-s,C$. The required strict gaps therefore give
$$
 s\ge1+h_{17},\quad B\ge s+1+h_{27},\quad F\ge s+1+h_{28},
 \quad A\ge s+1+h_{29},\quad C\ge1 .
$$
Substituting, with the nonnegative integer remainders contributing elements of $S$, shows that
$$
 T\in 57+27h_{17}+7h_{27}+9h_{28}+11h_{29}+S .
$$
For each coordinate let $m_j$ be the sum of the corresponding weights $27,7,9,11$ on its positive indices. The sign argument forces $m_j$ to include $27$, $9$ or $7+11=18$. Each differs from 9 by a nonnegative multiple of three, and every additional term is in $S$. Hence $\tau_j m_j-9=(m_j-9)+(\tau_j-1)m_j\in S$. Summing proves
$$
 T\in57+9k+S=9d+12+S .
$$
At $k=0$ the tail sums are empty and the same proof holds. At the earliest time all remainders vanish, every $\tau_j=1$, and the only positive index among the four in each coordinate is 28. The oriented cost is forced to have $(A,B,C,F,s)=(2,2,1,k+2,1)$. The signs on unrelated indices need not be determined. ∎

## 7. Scope of the result

For fixed $d\ge4$ the largest finite minimal premise tends to $2^d-2$. At unlimited budget the [continuous separation argument](FINITE-HELLY.md) gives only $d$. Every **fixed finite score table** nevertheless stabilizes. Taking the maximum over tables before taking the limit changes the answer. The construction varies its table with the desired exit.

The proof of (2) is independent of results on small four-dimensional budgets. The [thirteen-rival design](THIRTEEN.md) works much earlier, at seven copies and at every four-dimensional budget from nine onward. The [small-budget exclusions](FOUR-PROBES.md) give additional information on the approach to the ceiling. The [Lean checks](lean/README.md) cover the general upper bound. The signed cubes, the transport in this note and its optimality for that family are written arguments supported by exact arithmetic.
