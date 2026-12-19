# The exact price of seven lines

**Theorem.** Take a finite abelian group $H$. Write $2H$ as a direct sum of cyclic groups of prime-power order, discarding trivial factors. Give each factor weight $\log_2$ of its order. Distribute the factors among seven bins. The smallest possible largest bin weight equals the smallest possible worst line error of an exact-frame Fano diagram on $H^3$.

The mean line error has minimum $\log_2|2H|/7$. One assignment attains the minimum mean and the minimum worst error simultaneously. In fact, every feasible arrangement can be replaced by one built from cyclic factors whose error group on **each** line embeds into the corresponding original error group.

## The model

Label the seven nonzero binary vectors by $A,B,C,D=A+B,E=A+C,F=B+C,G=A+B+C$. A line consists of two different labels and their binary sum. A frame is any triple off a line. Use the same letters for seven subgroups in an ambient finite abelian group $V$. Require the addition map for every frame to be an isomorphism onto $V$. These are exact direct sums, with no incidence requirement.

Any two points have a common complementary pair. Take two points on a line avoiding both. The two point groups in question are therefore isomorphic to the quotient by the same pair sum. Call their common isomorphism type $H$, so $V\simeq H^3$.

For a line with three subgroups $P,Q,R$, put $S=P+Q+R$. Its error group and error in bits are

$$
  B_L=S/(P+Q),\qquad e_L=\log_2|B_L|.
$$

They measure the part of $R$ missing from the span of $P,Q$. Every outside point $J$ complements each pair sum on the line, so $S=(P+Q)\oplus(S\cap J)$. All three orientations give isomorphic groups, represented inside $V$ by $S\cap J$. The projection onto $J$ along $P+Q$ gives an additive residual map on $R$.

## Seven errors recover doubling

For $g\in G$, split it in the frames $(A,F,B),(B,E,A),(C,D,A)$, obtaining

$$
 g=a+f+u=b+e+v=c+d+t.
$$

The lower-case letters lie in the corresponding point groups, apart from $u,v,t$ which are the third components of those frames. These three residuals belong to copies of the error groups of $AFG,BEG,CDG$. The maps $g\mapsto f,e,d$ are additive. Take four further residuals $i,j,k,l$ by projecting $f,e,d,d$ onto outside points along $B+C,A+C,A+B,E+F$ respectively. These account for $BCF,ACE,ABD,DEF$. Thus the seven coordinates define a homomorphism $L:G\to\bigoplus_L B_L$.

Let $x,y,z$ be the coordinate projections in $A,B,C$, and let $w$ project onto $G$ along $E+F$. Then

$$
 2g=w\big((u-xu)+(v-yv)+(t-zt)-xi-yj-zk+l\big).
$$

Indeed $x(f-i)=0$ and $a=g-f-u$ is fixed by $x$, giving $u-xu-xi=g-f-xg$. The other two equalities follow by cycling. Add the three, use $xg+yg+zg=g$, and apply $w$ with $w(d-l)=we=wf=0$. This proves that doubling factors through the whole product of line errors by additive maps. In particular $2G$ is a quotient of a subgroup of that product.

[Lean checks the decoder and factorization](lean/TetraStereo/Combinatorics/FanoDecoder.lean) from the projection equations and the subgroup membership of the residuals. The frame construction of those data and the rest of this proof are written arguments.

## Why a cyclic cost cannot be split

For a prime $p$ and integer $a\ge1$ count the cyclic $p$-primary factors of a finite abelian group $M$ of order at least $p^a$. This count is both

$$
 \dim_{\mathbf F_p} (p^{a-1}M)[p]
 \quad\text{and}\quad
 \dim_{\mathbf F_p} p^{a-1}M/p^aM.
$$

Here $N[p]$ denotes the kernel of multiplication by $p$ on $N$. The first expression is monotone under subgroups, the second under quotients. This follows directly by restriction and passage to the quotient, or by checking the two formulas on cyclic summands.

Apply the count to $2G$ and the product of errors. For each prime, sort the factors in decreasing order. The $j$th cyclic factor of $2G$ fits into the $j$th cyclic factor of the product at that prime. Assign it to the line supplying that receiving factor. On each line the assigned factors embed in the original error group. This proves the lower bound simultaneously for all seven costs.

## Realizing every allocation

Decompose $H$ into primary cyclic summands. On one summand $K$ take the three axes of $K^3$ and the four other binary columns, interpreted literally using zero and the identity on $K$. Every frame matrix has determinant $\pm1$. Indeed its determinant is odd by binary independence, and a $3\times3$ zero-one determinant has absolute value at most two. In the six-term expansion a value of magnitude three would force all nine entries to be one.

Six lines have zero error. On the seventh the columns satisfy $F=D+E-2A$ as integral vectors. Since $D,E,A$ are a frame the error group is exactly $2K$. Relabel the seven points by an invertible binary map sending this line to any desired line. Such a map is obtained by extending a pair on each line to a basis. Do this independently on each cyclic summand and take direct sums. Every nontrivial primary cyclic factor of $2H$ occurs exactly once, and order-two summands contribute no cost. The construction realizes every allocation and proves the theorem.

In particular these allocations give the entire Pareto frontier of the seven log costs. Every feasible cost vector dominates an allocation component by component, and no allocation can be improved on one line without increasing another, since all allocations have the same minimum total. See [the classification of equality](Equality.md).

## How much depth can one line hide?

For $H=(\mathbf Z/2^n\mathbf Z)^r$, with $n,r\ge1$, the exact minimum worst cost in bits and its fraction of a point are

$$
 (n-1)\left\lceil\frac r7\right\rceil,\qquad
 \frac{n-1}{n}\frac{\lceil r/7\rceil}{r}.
$$

At a single cyclic coordinate that fraction tends to one as depth grows. With many coordinates the limiting best fraction tends to $1/7$ as both parameters grow. This concerns subgroup incidence. The earlier [Gaussian score error](https://github.com/graviterra/mathematics/tree/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/optimal-gap/) is a different objective.

| Point group $H$ | Point bits | $2H$ | Least total | Least worst line |
|---|---:|---|---:|---:|
| $(\mathbf Z/4)^8$ | 16 | $(\mathbf Z/2)^8$ | 8 | 2 |
| $\mathbf Z/512\oplus(\mathbf Z/2)^7$ | 16 | $\mathbf Z/256$ | 8 | 8 |

Even the point size and the size of its doubled image together miss the factor lengths.

## Exhaustive cyclic check

In the rank-one cyclic case every subgroup is a module over the residue ring. Normalize $A,B,C$ to the axes. Reduction modulo two sends the seven generators to distinct nonzero points since every pair occurs in a frame. All 28 frames remain frames and exhaust the binary bases up to ordering. The seven other triples must therefore be the binary lines. The three coordinates of $G$ are units, so diagonal rescaling sets them all to one. Scale each remaining generator to give

$$
 D=(1,1+p,q),\quad E=(1,r,1+s),\quad F=(t,1,1+u)
$$

with all six parameters even. Every such lift works because the frame determinants are odd. Each line cost is the logarithm of the image size of its determinant acting on the cyclic group, by extending its first two columns to a frame. The [finite replay](check_depth.py) checks all 64, 4,096 and 262,144 normalized choices at depths two through four. Each depth has exactly seven total minimizers in these coordinates. See the [output](evidence/depth.log).

## Context

The dependence of Fano representability on field characteristic and its quantitative use in network coding have a substantial history, including [Blasiak, Kleinberg and Lubetzky](https://arxiv.org/abs/1108.2489). The claim studied here is a seven-line optimization with actual finite abelian error groups. Historical priority has not been established.
