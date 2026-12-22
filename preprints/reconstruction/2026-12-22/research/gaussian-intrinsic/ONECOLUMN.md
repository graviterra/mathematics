# No irrational witness using one bilinear column

**Graviterra · Gaussian flags · Written proof**

In the binary triangle one can go beyond the line classification of [the corner calculation](CORNERS.md). Allow arbitrary rational coefficient subspaces in every arity and one occurrence of an additional bilinear column, with arbitrary rational linear equations, projections and free witnesses. Every resulting binary relation $P$ satisfies
$$
                       2r(P\cap G_c)\le r(P)
                        \qquad(c\in\mathbb Q_2\setminus\mathbb Q).       \tag{1}
$$
Thus even the [strict finite witness test](GAP.md) cannot succeed in this class. The bound also holds for limits of these relations.

Write $U$ for one node of normalized rank one and identify the four nodes with $U^4$ using the two elementary axis transfers. A rational coefficient subspace is $[W]=W\otimes U$ for $W\le\mathbb Q^m$. The additional predicate is the column $E$ of $F^L U_L$, with $F$ of degree at most one in each of two variables and homogenized to bidegree $(1,1)$. A product of two binary linear forms already gives a rational coefficient line. Every remaining $F$ reduces to $x-y$ by the rational coordinate changes in [Section 6](CORNERS.md#6-exact-overlap-and-three-independent-corner-defects-for-the-triangle).

## The four coordinates of a triangle

Take the invertible rational coordinate change
$$
     q=q_{10},\quad h_0=q_{00},\quad h_\infty=q_{11},\quad
                  h_1=q_{00}-q_{10}-q_{01}+q_{11}.
$$
The first coordinate is an isomorphism $E\to U$. Indeed in the parametrization $(x-y)^L w$ the matrix $B:w\mapsto q_{10}$ reduces to the identity modulo two. Thus $E$ is the graph of
$$
                    h_i=N_i q,\qquad N_i=P_i B^{-1},
                          \qquad i=0,1,\infty .
$$
Put $H_i=\operatorname{im}N_i$. The corner calculation gives three properties.

1. The $H_i$ are in direct sum, each of rank $1/4$.
2. The joint map $q\mapsto (N_i q)_i$ is onto $\prod H_i$, with kernel of rank $1/4$.
3. For $i\ne j$, $N_i:H_j\to H_i$ is an isomorphism in the rank limit.

For the third property use the half-blocks from that calculation. The reductions of $N_i/2$ modulo two have respectively column directions $e_{11},e_{00},\mathbf1$ and row directions $e_{00}^*,e_{11}^*,\mathbf1^*$ in order $0,\infty,1$, each tensored with an invertible operation on the small block. Each row direction pairs nontrivially with both other column directions. Hence $(N_i/2)(N_j/2)$ has a unit minor of size $L^2/4$ for $i\ne j$. Restoring two digits does not change limiting rank. Apply rank-nullity.

## Eliminating the free witnesses

A term using the extra predicate once has a presentation
$$
                 P=[D]+C\big(E\cap[W]\big)
$$
for rational subspaces $D\le\mathbb Q^2$, $W\le\mathbb Q^4$ and a rational matrix $C:W\to\mathbb Q^2$. Indeed retain the vector in the extra predicate as four explicit coordinates. Eliminate all other variables in the rational coefficient system. The remaining relation between those four coordinates and the outputs has domain $W$, vertical direction $D$ and admits a rational output lifting $C$. This covers all four rational operations by keeping separate variables for their witnesses.

If $D$ is nonzero then $P+G_c$ is the whole output space, giving $r(P\cap G_c)=r(P)-1\le r(P)/2$. Suppose $D=0$. Let $Q$ be the rational coefficient axis where only $q$ varies. If $W$ does not contain $Q$, then $q$ on $W$ is a rational linear combination of the $h_i$. Thus both outputs are rational linear combinations of the three vectors $h_i$. The same holds when $Q\subset W$ and $C$ kills $Q$. In either case property 1 implies an output on an irrational graph is zero. For every nonzero rational coefficient pair, its second coefficient minus $c$ times its first is an invertible arithmetic scalar.

It remains to treat $Q\subset W$ and $C(Q)\ne0$. Change rational output coordinates so that the two readouts are
$$
                   q+\sum_i a_i h_i,\qquad \sum_i b_i h_i .
$$
An irrational line remains a finite irrational slope under an invertible rational change. Put $S=E\cap [W]$. Let $J$ be the set of the three $h$ axes individually contained in $W$, and $s=|J|$. By directness of the $H_i$, the equations of $W$ on $E$ are precisely $h_i=0$ for $i\notin J$. Thus $r(S)=(1+s)/4$ by property 2.

For the output to lie on the prescribed irrational graph one needs a single equation
$$
                               q=\sum_{j\in J} t_j h_j
$$
with fixed scalar coefficients $t_j$. If all coefficients vanish the solution is zero. If $s=1$ the solutions have rank at most $1/4=r(S)/2$ since the single $h_j$ determines the input. For $s\ge2$ take $j\in J$ with $t_j\ne0$ and a different $i\in J$. Then
$$
                      h_i=\sum_{k\in J}t_k N_i h_k .
$$
Arithmetic scalars commute with all the maps here. Property 3 shows that all the $h_k$ except $h_j$ determine $h_j$ uniquely, and hence determine $q$. The solution rank is at most $(s-1)/4\le (1+s)/8$ since $s\le3$.

In the last case the preimage of the intersection has at most half the rank of $S$. Subtracting the kernel of the output map from both ranks preserves this inequality, proving (1). Rank continuity passes the result to limits.

The single occurrence is a real restriction. Several occurrences permit equations relating the three corner maps across different free inputs, and the determination argument in the last paragraph need not then eliminate all but one of them.

## Arbitrarily many repetitions, when approximation of the whole graph is required

There is also a positive subspace on which **every** rational calculation with this same bilinear column, repeated as often as desired, is an ordinary rational coefficient calculation. In consequence this smaller diagram cannot generate a whole irrational scalar graph, even by completion. This conclusion is weaker than (1) for individual tests, since a repeated test could concentrate on the remaining summand.

Here is an explicit small-matrix certificate. Put
$$
       H=H_0+H_\infty+H_1,\qquad K=\ker N_0\cap\ker N_\infty\cap\ker N_1 .
$$
These have ranks $3/4$ and $1/4$. We claim
$$
                          r(K\cap H)\le1/8 .                         \tag{2}
$$
Equivalently the $3\times3$ block matrix $(N_iN_j)_{i,j}$ has rank at least $5/8$ in node units. Indeed it factors as the row onto $H$ followed by the stack with kernel $K$.

Use lifts of the matrices to $\mathbb Z_2$. It is enough to calculate $(N_i/2)(N_j/2)$ modulo eight at $L=8$. When a dyadic $L\ge8$ is doubled, multiplication by the $(2L)$th power of an integral polynomial agrees modulo $16$ with multiplication by its $L$th power in the squared variables. Expand the difference with $j$ factors of two, using $v_2\binom{L}{j}+j\ge4$ for $1\le j\le L$. Splitting both axes by parity then identifies the bigger system modulo $16$ with four copies of the smaller one. All the inverses in the formulas below are of matrices invertible modulo two and commute with these splittings. This also holds for restrictions to a specified half-block. After division by two the congruence is modulo eight.

For clarity the entire finite matrix check is specified here. Use $n=8$, index each node internally by $(u,v)\in[0,n)^2$ in lexicographic order, and set $c_j=(-1)^j\binom nj$, zero for $j\notin[0,n]$. Define
$$
       B_0=(c_{a-b})_{a,b<n},\qquad B_1=(c_{n+a-b})_{a,b<n},
              \qquad D=B_0 B_1^{-1}.
$$
All indices start at zero. For $e,f\in\{0,1\}$ form the matrix $R_{ef}$ by placing $c_j$ in row $(a,b)$ and column $(u,v)$ whenever
$$
                       (en+a,fn+b)=(u+j,v+n-j)
$$
for $0\le j\le n$, and zero otherwise. Put
$$
     M_{ef}=(D^e\otimes D^f)R_{ef},\qquad
     (N_0,N_\infty,N_1)=
         (M_{00},M_{11},M_{00}-M_{10}-M_{01}+M_{11})M_{10}^{-1},
$$
where the last multiplication is applied to each entry. These are precisely the node changes and the three maps above.

Use order $0,\infty,1$ on the block indices. From block $(N_i/2)(N_j/2)$ retain its half-block rows $11,00,00$ according to $i$ and half-block columns $00,11,00$ according to $j$. Here half-block $ab$ means the $4\times4$ square with coordinate offsets $(4a,4b)$. Call this $48\times48$ matrix $G$ and split after its first 32 positions into blocks $G_{11},G_{12},G_{21},G_{22}$. The first block is invertible modulo two by the distinct-corner pairings above. Direct substitution gives
$$
    G_{22}-G_{21}G_{11}^{-1}G_{12}
       \equiv4
       \begin{pmatrix}
             0&1&1&0\\
             1&0&1&1\\
             1&1&0&1\\
             0&1&1&0
       \end{pmatrix}\otimes I_4\pmod8 ,
$$
after ordering the remaining $4\times4$ positions by the two most significant bits, then the two least significant bits. For a calculation with no division of units required, $B_1^{-1}$ is the inverse of a unit upper triangular matrix by the eight-term geometric sum. For $M_{10}$ use $\sum_{j=0}^3 (I-M_{10})^j$ modulo $16$. For $G_{11}$ let $P$ interchange its two halves, and use $\sum_{j=0}^2 (I-PG_{11})^j P$ modulo eight.

The displayed $4\times4$ binary matrix has rank two. Thus we have 32 unit positions and at least eight further positions of valuation two, repeated identically at every higher dyadic degree to the stated precision. Multiplying back by four costs two more digits. Consequently the rank lower bound is $40/64=5/8$, proving (2).

Use [complements](COMPLEMENTS.md) in the full diagram to take a complement $K'$ of $K\cap H$ inside $K$, and extend $H$ to a complement of $K'$ in the node. Its rank satisfies $r(K')\ge1/8$. All $N_i$ vanish on $K'$ and take the complementary summand into itself. The coefficient predicates and $E$ therefore split along this common direct sum and on $K'$ have rational coefficient descriptions. These chosen summands need not be definable in the smaller diagram. Splitting of every test follows just from taking direct sums in each rational operation, and all ordinary arithmetic scalars preserve both summands.

For an irrational graph, its distance to every rational coefficient relation on $K'$ is at least $r(K')$. Thus the distance on the whole node is at least $1/8$ for every test and its metric limits. This argument treats a fixed bilinear column with arbitrary repetitions. It does not give a simultaneous rational summand for several different coupled columns.
