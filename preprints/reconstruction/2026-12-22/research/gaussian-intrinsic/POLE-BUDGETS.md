# Rank approximation of rational matrices by total graphs

**Graviterra · Gaussian flags and quantitative reconstruction · Written proofs**

Use the old coefficient field $B$ and the hidden scalar $U$ of [the degree theorem](DEGREE.md). An occurrence is one copy of the graph of $U$ in a finite term with arbitrary completed old parameters. Let $F(t)$ be an $n\times m$ rational matrix over $B$ and let $R$ be a single-valued relation on a possibly partial domain in $V^m$, taking values in $V^n$, of cost at most $h$. Write
$$
              k=r(R\cap\Gamma_F),\qquad e=m-k .
$$
Here $\Gamma_F$ is the graph of $F(U)$. For $R=\Gamma_T$ total, $e$ equals the image rank of $T-F(U)$.

At each point $a$ of the projective line over an algebraic closure of $B$, let
$$
             d_{a1}\ge\cdots\ge d_{am}\ge0
$$
be the pole orders of the matrix in local Smith form, with zeros padded to length $m$. These orders allow invertible row and column operations regular at $a$, with regular inverses. An equivalent definition using a polynomial basis of the graph is given below. Put $D_i=\sum_a d_{ai}$, with algebraically conjugate points counted separately. Then
$$
 \boxed{\qquad h\ge\Phi(e):=
        \sum_{i=1}^m D_i\,\min(1,\max(0,i-e)).\qquad}            \tag{1}
$$
Thus the required budget at integer error $j$ is at least the sum of $D_{j+1},\ldots,D_m$, with linear interpolation between those errors. At zero error this agrees with the [exact Plücker cost](OCCURRENCE-FLAGS.md). The bound holds on every positive old central event with normalized rank.

**A sharp case.** Suppose $F$ is polynomial and its columns of positive degree have independent leading coefficient vectors. Take $D_i$ to be the column degrees sorted in decreasing order, giving zero columns degree zero. Then
$$
  \min_{\operatorname{cost}(\Gamma_T)\le h}
             \ell(T-F(U))=\min\{e\in[0,m]:\Phi(e)\le h\}.      \tag{2}
$$
The minimum on the left requires a total map, and $\ell$ denotes image rank. For $F=\operatorname{diag}(t^7,t^3,t)$ and $h=2$, the optimal agreement rank is $1+1/3$, so the optimal error is $5/3$. The conclusion applies more generally to rational matrices with the aligned pole orders of Section 4. For arbitrary rational matrices (1) can be strict, as shown by the [two-block calculation](FEEDBACK.md).

## 1. Polynomial graph coordinates

Choose $b\in B$ away from all poles and change variables by $t=b+1/z$. This keeps the cost model unchanged. The equation $g=t f$ becomes $f=z(g-bf)$, with the reverse implication for the generic invertible $z$. A generic scalar in either variable has the same finite rank law by [coefficient transfer](VARIABLE.md#2-a-coefficient-calculation-without-conjugators). Pole orders are unchanged under this relabeling of points and there is now no pole at infinity. In the remainder of the proof write $F(z)$ for the transformed matrix.

Take a polynomial basis
$$
                     P(z)=\binom{Q(z)}{Y(z)}
$$
of the saturated polynomial module of its graph as in [the polynomial column argument](OCCURRENCE-FLAGS.md#1-polynomial-columns). Thus $Q$ is square of size $m$, has nonzero determinant, and $P$ has a polynomial left inverse. At a finite point $a$, take the exponents in the local Smith form of $Q$ in decreasing order. These are precisely $d_{ai}$. Indeed the domain projected from the integral graph over the local ring $\mathcal O_a$ is
$$
       Q\mathcal O_a^m=\{x\in\mathcal O_a^m:F x\in\mathcal O_a^n\}.
$$
The left inverse of $P$ gives the inclusion from right to left. Diagonalizing $F$ over the local ring after clearing denominators shows that this domain has the indicated exponents. For this elementary diagonalization, choose an entry of least valuation as pivot, clear its row and column by ratios in the local ring, and repeat on the remaining block. Valuations after removing the common denominator give the pole orders by taking the positive parts of their negatives. The same local description works at infinity using a reciprocal parameter.

In particular $\sum_i D_i=\deg\det Q$. This equals the degree of the graph since its maximal minors are $\det Q$ times the minors of $F$ up to signs, including $1$, with no common factor. The latter minors are regular at infinity, so none of the resulting polynomial coordinates has higher degree than $\det Q$. A fractional linear change preserves Plücker degree by homogenizing the reduced coordinates to their common largest degree, applying the invertible linear substitution, and dehomogenizing. They have no common projective zero throughout.

## 2. Simultaneous evaluation on truncated polynomial rings

Fix arbitrary nonnegative integers $b_a$ of finite support at the finite points and let $d=\sum_a b_a>0$. We will prove
$$
                 d e+h\ge\sum_{a,i}\min(b_a,d_{ai}).              \tag{3}
$$
Use an auxiliary scalar field containing the algebraic points in question and independent transcendental scalars, as justified in [the field construction](LIFTING.md#2-a-field-extension-at-the-level-of-ranks). Write $J$ for multiplication by $z$ in the power basis modulo
$$
                           p(z)=\prod_a (z-a)^{b_a}.
$$
For a polynomial matrix $H(z)$, let $H(J)$ act on the corresponding lists of $d$ copies. By the Chinese remainder decomposition and the local diagonalization of Section 1,
$$
                \ell(Q(J))=dm-\sum_{a,i}\min(b_a,d_{ai}).         \tag{4}
$$
Indeed a regular local unit acts invertibly modulo $(z-a)^{b_a}$ and multiplication by $(z-a)^s$ loses dimension $\min(s,b_a)$.

Write the [old relation presentation](DEGREE.md#1-converting-a-finite-construction-to-a-single-old-relation) of the approximant as
$$
                (x,y)\in R(z)\iff\exists v\quad (x,y,v,zv)\in L
$$
with $v$ in $h$ coordinates. Let $w$ be the generic rank of the witness space $\{v:(0,0,v,zv)\in L\}$. For a transcendental parameter the solution space
$$
                         (Q(z)u,Y(z)u,v,zv)\in L
$$
has rank $k+w$, since the parameter $u$ is uniquely determined by its image under $P$. We first claim that the space
$$
               \mathcal H_J=\{(u,v):
                      (Q(J)u,Y(J)u,v,Jv)\in L^d\}               \tag{5}
$$
has rank at least $d(k+w)$. Coordinates are grouped into their $d$-lists in this formula.

To verify the claim put $J$ in upper triangular form by a scalar basis change and add $c\,\operatorname{diag}(1,2,\ldots,d)$. For $c$ transcendental over the algebraic coefficients the diagonal entries are distinct and transcendental over $B$. Diagonalization gives the sum of $d$ independent **blocks** of equations, each of rank $k+w$ for its solution space. Distinct parameters here need no algebraic independence from one another. Scalar basis changes preserve $L^d$.

Specializing $c$ to zero can only increase this kernel rank. Here is a direct justification. Express membership in $L^d$ by adding a variable in $L^d$ equal to the displayed tuple, so the kernel is cut out by polynomial equations in $c$ linear in the vector variables. Linearize any powers by adding successive multiplication variables, uniquely determined at every $c$. The resulting pencil has fixed distinguished domain and is linear over the auxiliary scalar field. Its image rank at zero is at most the limit along any list of distinct scalar arguments by [the interpolation bound](SPECIALIZATION.md#2-the-interpolation-bound). Take $c,c+1,c+2,\ldots$, all of which give solution rank $d(k+w)$. Rank-nullity proves the claim.

## 3. The single-valued constraint costs only one copy of the budget

Project (5) to $x=Q(J)u$. Its image rank is bounded by (4). On the kernel of this projection, the tuple $(0,Y(J)u,v,Jv)$ determines $(u,v)$ because $P(J)$ has a left inverse. Put
$$
 N=\{(0,y,v,g)\in L\},\qquad
 A_J:N^d\longrightarrow (V^h)^d,\qquad
                       (0,y,v,g)\longmapsto g-Jv .
$$
The projection kernel therefore has rank at most $r(\ker A_J)$.

In the original power basis, replace $p$ by any monic polynomial of degree $d$ with distinct roots transcendental over $B$. The new multiplication matrix $J'$ differs from $J$ only in its last column, so $A_{J'}-A_J$ has rank at most $h$. Diagonalizing $J'$ reduces $\ker A_{J'}$ to $d$ scalar copies at generic parameters. Single-valuedness holds at each because the generic vertical rank is zero. Thus $x=0$ forces $y=0$ in each block, leaving only the witnesses of rank $w$ per block. Consequently
$$
       d(k+w)\le r(\mathcal H_J)\le\ell(Q(J))+dw+h .
$$
Combining this inequality with (4) gives (3). The key feature is one change of a single column **for all points and all multiplicities together**.

For fixed $e\in[0,m]$, maximize $\sum_i\min(b,d_{ai})-be$ over nonnegative integers $b$ separately at each $a$. Its increment at $b\ge1$ is $\#\{i:d_{ai}\ge b\}-e$. Summing the positive increments gives $\sum_i d_{ai}\min(1,\max(0,i-e))$. If all maxima occur at zero the bound is trivial. Otherwise use these choices in (3) to prove (1).

## 4. Attainment by retaining the cheapest columns

Suppose in some constant input basis over $B$ the pole orders of the individual columns are in the same decreasing order at every point. Suppose also that at each point the leading polar vectors of the columns with positive order are independent. The latter condition ensures that these column orders equal the matrix orders $d_{ai}$. Indeed locally multiply each column by the parameter to the power of its pole order. For any integral input having some coefficient below the required divisibility, choose the lowest negative order appearing in its output. Its contribution cannot cancel by independence of the participating polar vectors. Thus the integral domain of Section 1 has exactly the separate column divisibility conditions. Polynomial matrices as in the sharp case satisfy both conditions at their sole possible pole, infinity.

The graph of a single column costs $D_i$. This follows from the [one-input Plücker formula](OCCURRENCE-FLAGS.md) or by using a common denominator for its entries. At integer error $j$ retain columns $j+1,\ldots,m$ and replace the others by zero. This is total and has cost at most $\sum_{i>j}D_i$ and error at most $j$. Interpolate between two adjacent integer choices on complementary old summands of constant local ranks. As in [the packing argument](OCCURRENCE-FLAGS.md#4-packing-a-mixture), all the required occurrences fit into $h$ copies whenever their weighted average is at most $h$. This gives a total graph with error at most the right side of (2), and (1) forces equality.

Examples include every diagonal matrix of powers of a single fixed rational function with nonnegative exponents, and every polynomial matrix with independent leading columns of positive degree. For a scalar rational function formula (2) gives precisely the total-map optimum in [the scalar theorem](DEGREE.md).

These are written arguments. No assumption that the competing total maps themselves have scalar entries is needed.
