# A multivariable Wronskian obstruction and an obstruction to iterating it

**Graviterra · Gaussian flags · Written proof**

The [three-line Wronskian argument](WRONSKIAN.md) gives an exact dimension law in one variable. Here its necessity argument extends to the [whole transfer problem](TRANSFERS.md) as a finite polytope test. A second result explains why applying the one-variable dimension law recursively with the other variables as coefficients would give a wrong answer, even for a product of two three-line problems.

## 1. The transfer kernel problem

Write $t=(t_1,\ldots,t_d)$ and let $f_i\in\mathbb Z_2[t]$, $1\le i\le s$, be nonzero modulo two. Choose lifts by first factoring each binary polynomial into irreducibles, lifting each factor with exactly the same exponent support, and multiplying. At $L=2^N$ all choices of lift have the same $L$th power modulo $2^N$. Spatial translates can be included by multiplying the $f_i$ by monomials.

Use $U_L$ for the polynomials of degree less than $L$ in each individual variable. Let $V\le\mathbb Q_2^s$ be the kernel of a fixed coefficient matrix, and consider
$$
                 p=(p_i)_{i=1}^s,\qquad p_i=f_i^L u_i,
            \qquad u_i\in U_L,\qquad p\in V\otimes\mathbb Q_2[t].     \tag{1}
$$
The finite-depth version uses the reduction of the saturated lattice $V\cap\mathbb Z_2^s$ over $R_N=\mathbb Z/2^N$. One can equivalently impose fixed integral equations for $V$ modulo $2^N$ for purposes of normalized ranks. Their Smith form has bounded exponents, so the excess length is $O(L^d)$ over all coefficients in the output degree range. Multiplication by each $f_i^L$ is injective by reduction modulo two and successive division by two.

Each kernel rank measuring a finite rational transfer test is of the form (1). Every unrestricted polynomial variable in a fixed box can first be written as a sum of distinct monomial translates of $U_L$. Each further input variable lies in a single column $f_i^L U_L$. Write all desired linear relations on these variables as one constant coefficient system. The target box is large enough to contain all the columns, so these are ordinary polynomial equalities. A projected relation has rank the difference of two such kernel ranks.

For finite-depth estimates we may replace $L=2^N$ by the dyadic size $2^{\lceil\log_2 N^2\rceil}$. In fact, on doubling $L$, split the new polynomial space into its $2^d$ exponent parity classes. Under the injection $u\mapsto t^\epsilon u(t^2)$, $\epsilon\in\{0,1\}^d$, the repeated column $f_i^L U_L$ lies in
$$
                   f_i^{2L-2N} U_{2L+C N}
$$
for a fixed $C$ when $L\ge N$. Indeed expand $f_i(t^2)^L=(f_i(t)^2+2H(t))^L$, using at most $N-1$ errors. The ordinary doubled column lies in the same enlargement. Both have free rank $(2L)^d$, so their normalized distance is $O(N/L)$. The parity splitting commutes with constant equations. Intersections are nonexpanding, and summing over doublings proves the comparison.

## 2. The polytope test

For each irreducible factor $q$ of the binary products, put $P_q=\operatorname{Newt}(q)$, the convex hull of its exponent vectors. Write $e_{iq}$ for its multiplicity in $\bar f_i$ and $P_i=\sum_q e_{iq}P_q$. Sums and nonnegative multiples of polytopes are Minkowski sums and dilations. Put $C=[0,1]^d$.

For a nonzero subspace $W\le V$, let $\mathcal B(W)$ consist of the subsets $I$ of the coordinate indices whose restrictions form a basis of $W^*$. Define
$$
  B_q(W)=\max_{I\in\mathcal B(W)}\sum_{i\in I} e_{iq}.
$$

**Theorem.** If the limiting kernel rank of (1), normalized by $NL^d$, is positive, then for some nonzero $W\le V$ and $u\in\mathbb R^d$ one has
$$
       \boxed{\displaystyle
            u+\sum_q B_q(W)P_q
                 \ \subseteq\ 
             \bigcap_{I\in\mathcal B(W)}
                          \left(\sum_{i\in I}P_i + (\dim W) C\right).}    \tag{2}
$$
If no such $W$ exists, the same kernel is zero over ordinary characteristic zero for all sufficiently large $L$. One may take $u\in\mathbb R_{\ge0}^d$ in the necessary condition.

Only finitely many coordinate matroids occur in the test. For a specified matroid the translates in (2) are given by finitely many linear inequalities, using supporting half-spaces of the polytopes on the right. The necessary condition over an algebraic closure depends on the scalar parameters only through algebraic incidence conditions on the coefficient spaces. No $2$-adic closeness of nonzero minors is needed.

### Proof

By Section 1 use $L$ of order $N^2$. Positive normalized length gives primitive solutions at depths $n$ with $n/\log(L+2)\to\infty$ along a subsequence. Indeed, if every solution were divisible by $2^{N-h}$ with $h=o(N)$, its whole length would be $O(h L^d)$. Divide a solution of small enough common valuation by the corresponding power of two and take integral lifts in the saturated coefficient lattice of $V$.

The Wronskian can be chosen not to enlarge any exponent support. All degrees in the lifted polynomial vector are bounded by $D=O(L)$. Use the derivation
$$
       \mathcal D=\sum_{j=1}^d (D+1)^{j-1}t_j\partial_{t_j}.
$$
If $r$ polynomial rows have smallest maximal-minor valuation $v$ on their coefficient lists, then
$$
       v_2\!\left(\operatorname{cont}
           \det(\mathcal D^{j-1}p_i)_{1\le i,j\le r}\right)
                        \le v+ C_{r,d}\log_2(D+2).                         \tag{3}
$$
In fact substitute $t_j=x^{(D+1)^{j-1}}$. No two input monomials become equal, and $\mathcal D$ becomes $x\,d/dx$. Its successive powers give the ordinary Wronskian times $x^{r(r-1)/2}$ by triangularity. Apply the [one-variable valuation bound](WRONSKIAN.md#2-a-logarithmic-wronskian-bound) in degree at most $(D+1)^d$. Combining monomials by a substitution cannot lower content valuation, which gives (3) in the original variables.

For precision, let $0=a_1\le a_2\le\cdots$ be the Smith exponents of the lifted coefficient matrix, with infinity beyond its rank. Take the first $r$ for which
$$
                  a_{r+1}>v+C'\log_2(D+2),\qquad
                             v=\sum_{j=1}^r a_j ,
$$
with $C'$ exceeding every constant in (3) by at least two. Since $s$ is fixed, failure at earlier steps gives $v=O_s(\log(D+2))$. Retain the first $r$ Smith directions, obtaining a polynomial vector $p'$ in a primitive $r$-space $W_L\le V$ equal to the specified solution modulo $2^h$ with $h=\min(n,a_{r+1})$. Pass to a subsequence on which $r$ is fixed and its primitive basis matrices converge to a primitive basis matrix for a subspace $W\le V$. This is possible by compactness after completing the primitive bases to integral bases.

In these $r$ coordinates write $w(t)$ for the determinant in (3). Its content valuation $c$ satisfies $h-c\to\infty$. Every $I\in\mathcal B(W)$ gives a determinant on the indicated original coordinate rows equal to $w(t)$ times a scalar minor of bounded valuation because that minor converges to a nonzero number. Thus the *same* nonzero binary polynomial
$$
                                  w_0=2^{-c}w\bmod2
$$
is obtained on each such row set by dividing the determinant by its content and reducing.

On a set $I$ the determinant has support, modulo $2^h$, in $L\sum_{i\in I}P_i+r(L-1)C$, since the derivation preserves each monomial. Also its order at each lifted $q$ is at least
$$
                      L\sum_{i\in I} e_{iq}-r(r-1)/2
$$
modulo $2^h$, because each derivative loses at most one factor. A product by a primitive polynomial preserves content, so after dividing out the content these orders still hold on reduction modulo two. Taking the maximum over $I$ for each $q$ gives divisibility of $w_0$ by the product of the powers
$$
                       q^{\max(0,\,LB_q(W)-r(r-1)/2)} .
$$
Newton polytopes of a product add: for a linear functional, the product of the two highest-weight parts is nonzero over a field. Select any exponent of the remaining polynomial after dividing by the displayed product. Divide its exponent vector by $L$ and take a convergent subsequence, possible by the fixed support bounds. The limit $u$ gives (2). All exponents of the remainder are nonnegative, proving the last assertion about $u$.

In ordinary characteristic zero use the actual coefficient span of each nonzero solution and the nonzero Wronskian just constructed, without the precision argument. Pass to a subsequence with constant coordinate matroid, choose any one such span, and repeat the support argument for the chosen factor lifts. This proves the stated zero criterion. $\square$

## 3. The obstruction to applying the line theorem twice

Here is a positive-volume counterexample to the naive dimension formula obtained by using all coefficients of the second polynomial variable as the coefficient space of the first. Take $L$ divisible by ten and put $m=9L/10$. Use bidegree $(L,L)$ on $\mathbb P^1_X\times\mathbb P^1_Y$. At each of $a=0,1,\infty$ require vanishing to total order at least $m$ at $(a,a)$. These conditions are intersections of three tests using just products of the three ordinary line flags. In a local frame they say $i+j\ge m$ for the two exponents.

There are at least $(L-m+1)^2$ independent sections, integrally and in characteristic zero: multiply arbitrary bidegree $(L-m,L-m)$ forms by
$$
                        (X_1Y_0-X_0Y_1)^m .
$$
This is injective after reduction modulo two, so the same positive normalized share persists in the arithmetic rank limit.

Now use the $Y$-forms of degree $L$ as coefficient space $V$ for a one-variable problem in $X$. A coefficient component of vanishing order $j$ at $a$ in the $Y$ frame must have $X$-order at least $(m-j)_+$. At infinity this is subtracted from the degree cap $L$. Let $W\le V$ have dimension $r$ over $\mathbb Q_2$ and let $e_{a,1},\ldots,e_{a,r}$ be its echelon orders at the three points. The elementary ordinary Wronskian bound is
$$
                  \sum_{a,i} e_{a,i}\le r(L-r+1)+3r(r-1)/2
                                        =rL+r(r-1)/2 .
$$
Indeed the ordinary Wronskian is a section of degree $r(L-r+1)$, as follows either by changing affine coordinates or by computing its degree in an echelon basis at infinity. At each point it vanishes to order at least $\sum_i e_{a,i}-r(r-1)/2$.

Consequently the unscaled one-variable parabolic degree of this $W$ is bounded by
$$
    rL-\sum_{a,i}(m-e_{a,i})_+
       \ \le\ r\big(2L-3m+(r-1)/2\big)
       \ \le\ -rL/5 .
$$
Thus the maximum parabolic degree including the zero space is exactly zero, whereas the actual section space has positive relative dimension. The constants in the line theorem cannot be made uniform by simply allowing arbitrary growing coefficient rank.

**Making the first degree much larger does not fix this in the arithmetic model.** Give $X$-degree $ML$ for any dyadic $M$ and impose $i/M+j\ge m$ at the same three points. The above degree estimate is just multiplied by $M$. Work at depth $N=o(L)$ and use
$$
                       (X_1^M Y_0-X_0^M Y_1)^{m+N}.
$$
At zero and infinity its base has weighted order at least one. At $(1,1)$ write $x=1+u$, $y=1+v$ in affine coordinates. Then $x^M-y=u^M-v+2H(u)$ with $H$ integral. Fewer than $N$ errors survive, hence weighted order at least $m$ after taking the displayed power. Multiplication on the residual bidegree $(M(L-m-N),L-m-N)$ is again split injective modulo two. This gives positive relative rank even for arbitrarily large $M$. The diagonal relation can therefore persist after an arbitrarily large dyadic difference of scales.

The polytope test is a necessary condition and the last example is an obstruction to a recursive proof. Neither decides the coefficient field of the full seven-reading problem.
