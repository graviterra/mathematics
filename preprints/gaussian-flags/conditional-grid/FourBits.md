# Four bits and the exact cost of seven containment tests

**Written theorem.** Six uniform inclusion tests on sixteen outcomes have
total normalized rank error at least one. This uses no nonuniform
partitions. In particular the [eight-point assignment](Uniform.md)
cannot be continued to four bits by assigning one subspace to each
question, taking direct sums in every product chart, and requiring each
balanced coarsening of a triple to lie in its span. The obstruction
applies to that representation strategy. It does not identify general
Gaussian flag pairings with ordinary intersection ranks.

## Hypotheses and tests

Take sixteen equally likely outcomes. A bit is a balanced Boolean function
up to complementation. A frame consists of four bits jointly taking all
sixteen values once. Use binary addition of functions, and choose actual
representatives when multiplying them.

Let $k>0$ be an integer and $V$ a $4k$-dimensional vector space over any
field. Assign a $k$-dimensional subspace $U_a$ to each bit. Assume

1. The four subspaces of every frame sum directly to $V$.
2. For independent bits $a,b$, the inclusion $U_{a+b}\subseteq U_a+U_b$
   holds.

Each independent pair or triple extends to a frame by numbering the
points in its cells. In particular all such sums are direct.

Fix frame representatives $x,y,z,w$. For each row below $p,q,r$ form a
basis of the linear bits on $x,y,z$. The test asks whether $U_{w+pq}$
lies in $U_p+U_q+U_w$. It is a uniform question since $w+pq$ is balanced
and is a function of the uniform triple $(p,q,w)$. Define its error by

$$
 e(p,q;w)=1-\frac{\dim\bigl(U_{w+pq}\cap(U_p+U_q+U_w)\bigr)}{k}.
$$

| $p$ | $q$ | $r$ | Covector in the $x,y,z$ coordinates |
|---|---|---|---|
| $x$ | $y$ | $z$ | $(0,0,1)$ |
| $x$ | $z$ | $y$ | $(0,1,0)$ |
| $y$ | $z$ | $x$ | $(1,0,0)$ |
| $x$ | $y+z$ | $y$ | $(0,1,1)$ |
| $y$ | $x+z$ | $x$ | $(1,0,1)$ |
| $z$ | $x+y$ | $x$ | $(1,1,0)$ |

Then

$$
                 \sum_{\text{six rows}} e(p,q;w)\ \ge\ 1.
$$

Consequently at least one test loses a sixth of its rank. Averaging
over all outcome permutations gives the same lower bound $1/6$ on the
mean error of the orbit of any one test, since each ordered triple
$(p,q,w)$ has the same uniform law. Both conclusions hold for averages
of normalized errors over arbitrary mixtures of these assignments.

## Proof

Project by $\pi:V\to W=V/U_w$. On the eight values of $x,y,z$ take
every balanced bit $a$ and assign it $\pi U_a$. The projection is
injective on each $U_a$. Every three-bit frame there becomes a four-bit
frame on adjoining $w$, so the projected assignment satisfies both
hypotheses of the [eight-point chart proof](Obstruction.md#the-model-and-the-tests).
We use only its first two chart arguments. They imply characteristic
two and give a $k$-space $L$ and an additive map

$$
 D:E\longrightarrow\operatorname{Hom}(L,W)
$$

on the even-weight Boolean tables of $x,y,z$ modulo constants, with
$D_a$ mapping isomorphically onto $\pi U_a$ for every balanced $a$.
The table $pq$ belongs to $E$ since it has weight two. Its map $D_{pq}$
is defined by additivity, without assigning a subspace to an unbalanced
question.

For balanced $a$ on these eight values, lift $D_a$ uniquely to
$\widehat D_a:L\to U_a$. For independent $a,b$ on those values,

$$
 \widehat D_{a+b}=\widehat D_a+\widehat D_b.
$$

Both sides land in $U_a+U_b$, have identical projections, and $\pi$
is injective on that sum since $a,b,w$ are jointly independent.

### The fourth bit measures a quadratic map

Fix one row and write $h=r+pq$. The triples $(p,r,w)$ and $(p,h,r+w)$
are each independent. Indeed $(p,q,h,r+w)$ is a frame since it recovers
$r=h+pq$ and then $w$. On any independent triple the
[frame chart](Obstruction.md#one-frame-fixes-seven-coordinates)
applies inside the direct sum of its three spaces. Its maps on the seven
nonzero linear combinations are additive and fixing its map on one
axis fixes every other map. In particular if the map on $p$ is fixed,
the map on an independent second axis $a$ is uniquely determined by
the requirement that the sum of the two maps lands in $U_{p+a}$.
This follows because $U_{p+a}$ projects isomorphically to $U_p$ along
$U_a$.

Normalize the first triple's chart at $\widehat D_p$. Its map on $r$
is $\widehat D_r$ by the lift identity. Its map $T$ on $r+w$ therefore
satisfies $\pi T=D_r$. Normalize the second triple's chart at the same
$\widehat D_p$. Its map on $h$ is $\widehat D_h$ by the lift identity,
and its map on $r+w$ must equal $T$ by uniqueness on that pair. Thus
its map on $h+(r+w)=w+pq$ is $\widehat D_h+T$. Projecting gives

$$
                  \pi U_{w+pq}=\operatorname{im}(D_h+D_r)
                               =\operatorname{im}D_{pq}.
$$

Identify $W$ with $L^3$ by $D_x,D_y,D_z$. The covector $\lambda$ in
the table kills $D_p,D_q$ and takes $D_r$ to the identity. Its kernel
is precisely $\pi(U_p+U_q)$. Hence the kernel of $\lambda\pi$ in $V$
is $U_p+U_q+U_w$, giving the exact identity

$$
                 k\, e(p,q;w)=\operatorname{rank}(\lambda D_{pq}).
$$

### Six maps add to an isomorphism

Put $B=D_{xy}$, $C=D_{xz}$ and $J=D_{yz}$. The last three rows act on
$B+C,B+J,C+J$ respectively. Summing the six maps $\lambda D_{pq}$,
each coordinate of each of $B,C,J$ occurs an odd number of times. In
characteristic two the sum is

$$
              (1,1,1)\,D_{xy+xz+yz}.
$$

The bit $xy+xz+yz$ is majority. It distinguishes the two points in
each cell of $(x+y,x+z)$ because simultaneous complementation reverses
majority. These three bits therefore form a frame on eight values.
The covector $(1,1,1)$ has kernel $\pi(U_{x+y}+U_{x+z})$, so its
composite with the majority map is invertible. The sum of the six
ranks is at least $k$, as claimed.

In particular, if a uniform triple were represented by the direct sum
of its three bit spaces, respecting every balanced coarsening would
force all six errors to vanish. The contradiction arises before any
choice of cut thresholds, replication limit or nonuniform observation.

## Exactly which seven ranks can occur?

Fix the axes $x,y,z,w$. There are seven two-dimensional planes of linear forms in the first three bits. Index them by their nonzero annihilating vectors $b$. For each plane choose a basis $p,q$ and let $d_b=k\, e(p,q;w)$. Changing basis adds to $pq$ only a linear form in that plane. The projection formula therefore makes $d_b$ independent of this choice.

**Classification.** Allow the field of representation to vary. A list of seven integers occurs if and only if

$$
 0\le d_b\le k,\qquad \sum_{c\ne b}d_c\ge k\quad\text{for every }b.
$$

For necessity, the six rows above omit $(1,1,1)$. A binary change of the first three axes takes that omitted covector to any nonzero covector. The fourth axis stays fixed. Thus every six ranks must sum to at least $k$. [Lean checks the six-rank lower bound](lean/TetraStereo/Combinatorics/FourBits.lean) from the chart and projection data.

Consequently the minimum possible **largest rank** and **total rank** for the seven tests are respectively

$$
 m=\lceil k/6\rceil,\qquad k+m.
$$

Indeed six ranks already require a maximum of at least $m$. Dropping a largest rank still leaves at least $k$. To attain both, start all seven at $m$ and reduce $6m-k$ of them by one. The total is $k+m$, and dropping any one leaves at least $k$. [Lean verifies this integer optimization](lean/TetraStereo/Combinatorics/SevenRanks.lean). For example at rank seven the list $1,1,1,1,1,2,2$ works. At rank six all seven errors can be exactly $1/6$ after normalization.

### Realizing prescribed ranks

Work over the algebraic closure $F$ of the binary field, with $L=F^k$. We will produce endomorphisms $A_b$ of ranks $d_b$ such that
$\sum_b A_b=I$ and every $B_b=I+A_b$ is invertible. Thus $\sum_b B_b=0$ in characteristic two.

Introduce generic matrices $X_b$ of size $k\times d_b$ and $Y_b$ of size $d_b\times k$. Put $Z_b=X_bY_b$ and $N=\sum_b Z_b$. The polynomial $\det(N-Z_b)$ is nonzero for each $b$. Indeed the other six blocks have at least $k$ slots, so one can specialize $k$ rank-one column-row products to the coordinate projections and all others to zero. The same argument gives a nonzero polynomial $\det N$. For each positive $d_b$ a fixed leading minor of $Z_b$ of order $d_b$ is also a nonzero polynomial, by specializing to the first $d_b$ coordinate projections. Empty blocks give zero. The product of these finitely many nonzero polynomials is nonzero, so over the infinite field there is a single choice satisfying every condition. Then

$$
 A_b=N^{-1} Z_b,\qquad B_b=N^{-1}(N-Z_b)
$$

have the claimed properties. The minus sign equals plus in this field.

A concrete alternative at $k=6$ takes $L=F^7/F\mathbf 1$ with coordinates indexed by the seven nonzero $b$. Put

$$
 A_b[v]=\left(v_b+\sum_i v_i\right)[e_b].
$$

The coefficient is unchanged by adding a constant to the seven coordinates. Each $A_b$ has rank one and squares to zero, so $I+A_b$ is invertible. The operators sum to the identity since $\sum_b[e_b]=0$.

The rest of the proof embeds these operators in an assignment meeting **every** frame and XOR requirement on sixteen outcomes. The exact optimization concerns the seven planes of the fixed three axes and the fixed fourth bit. Optimality for the mean over all relabelings remains open.

### Encoding eight outcomes

Use the [two transverse charts](Obstruction.md#two-transverse-charts-give-a-global-additive-map)
on eight outcomes, writing $x_a$ for the binary combination of $x,y,z$
and $y_b$ for the combination of $yz+x,xz+x+y,xy+x+y+z$. Recall that a
nonzero class $x_a+y_b$ is balanced precisely when $a\cdot b=0$.
Also $y_b(v+b)+y_b(v)=1$ for $b\ne0$.

Choose a three-by-three matrix $M$ of endomorphisms of $L$ with

$$
                    b^t M b=B_b\quad(b\ne0).
$$

Set the diagonal to the three coordinate values, and the sum of each
off-diagonal pair to the corresponding two-coordinate value plus
the two diagonal values. This gives six equations. The seventh follows
because every linear or quadratic binary monomial in three variables
sums to zero over the seven nonzero vectors. We may still add any
symmetric zero-diagonal matrix of scalar multiples of $I$.

Define an additive assignment into maps $L\to L^3$ by

$$
                     D_{x_a+y_b}=a I+M b.
$$

Here $a I$ is the column with entries $a_i I$. We show the free
off-diagonal scalars can be chosen so every three-bit frame gives an
invertible block matrix of three columns.

For any such frame, change its binary basis so the columns of the first
$3-t$ bits have indices $(c_j,0)$ and the rest have indices $(a_i,b_i)$
with the $b_i$ independent. This preserves invertibility. All nonzero
combinations are balanced. Thus $a_i\cdot b_i=0$ and the $c_j$ form a
basis of the common annihilator of the $b_i$. After eliminating the
first columns, invertibility is equivalent to that of the block matrix

$$
               \bigl(b_i^t M b_j+(b_i\cdot a_j)I\bigr)_{i,j\le t}.
$$

Its diagonal blocks are the invertible $B_{b_i}$. For $t=0,1$ this
suffices. For $t=2,3$ the scalar changes restrict to arbitrary alternating
forms on the span of the $b_i$, by extending their basis. Change only
the first off-diagonal pair by $s I$. The coefficient of $s^{2k}$ in
the determinant is one for $t=2$ and $\det B_{b_3}$ for $t=3$. Indeed
using all $2k$ occurrences exhausts the first two block rows and
columns. Thus each frame determinant is a nonzero polynomial, and
their finite product is nonzero. The field is infinite, so one choice
works simultaneously.

### Extending to sixteen outcomes

Let $E_4$ be the binary space of even-weight tables on $x,y,z,w$ modulo
constants. Inside it use the subspace $S=E+\langle w\rangle$ of dimension
seven, with the previous tables repeated on both values of $w$. Set

$$
             \widetilde D_{f+\alpha w}=(D_f,\alpha I)^t
             \quad(f\in E,\ \alpha\in\mathbf F_2),
$$

where the two entries denote the first three coordinates together and
the fourth. Extend additively to all of $E_4$, initially leaving the
maps on further basis vectors free.

Fix a four-bit frame and let $J$ be its binary span. Every basis of
$J$ is again a frame. A basis of $J\cap E$ therefore gives jointly
uniform bits on eight values. Complete them to three bits by splitting
their equal cells. Their existing columns are independent by the
eight-point construction. A basis of $J\cap S$ can add at most one
more column, which is independent by its fourth entry $I$. Complete
this basis to one of $J$. The new indices are independent modulo $S$,
so their maps can be assigned freely to fill out a direct sum. This
proves the frame determinant is a nonzero polynomial in the free
entries. Again one choice works simultaneously for all frames. All
coefficients used belong to one finite extension of the binary field.

Take $U_a=\operatorname{im}\widetilde D_a$ for each balanced bit. The
frame determinants give hypothesis 1 and additivity gives hypothesis 2.
Finally write $pq=x_a+y_b$ for the chosen independent linear forms.
The quadratic coefficients of $pq$ give the nonzero binary cross
product $b$ of their coefficient vectors. It annihilates both forms.
Translation by $b$ therefore preserves $pq$ and changes $y_b$ by one,
so $a\cdot b=1$. Project along $U_w$ and then apply the covector $b^t$.
Its kernel upstairs is $U_p+U_q+U_w$. On the column of $w+pq$ it gives

$$
                (b\cdot a)I+b^t M b=I+B_b=A_b .
$$

This has precisely the prescribed rank $d_b$, completing the classification.
