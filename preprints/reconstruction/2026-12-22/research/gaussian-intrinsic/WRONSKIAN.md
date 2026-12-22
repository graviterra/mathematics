# The three-line problem has only rational scalars

**Graviterra · Gaussian flags · Written proof**

The ordinary signed three-line model on symmetric powers of a binary plane uses divisibility by powers of $X,Y,X+Y$. In the mixed-characteristic regime its ranks agree with ordinary characteristic-zero ranks for **every fixed finite rational construction**, including additional fixed $2$-adic coefficients. In particular no irrational $2$-adic scalar has a generated graph, even after rank completion. The same result holds for the one-variable subproblem of the [transfer matrices](TRANSFERS.md).

The proof is a dimension formula for filtered vector polynomials. The familiar Wronskian order bound in [osculating Schubert calculus](https://franksottile.github.io/research/pdf/Lower_Exp.pdf#page=4) controls the characteristic-zero part. Here a separate logarithmic bound controls the loss in the Wronskian at finite arithmetic depth. We prove the needed estimates directly.

## 1. A formula on the line

Let $V$ be a fixed finite-dimensional $\mathbb Q_2$-space with lattice $V_0$, and $A$ a fixed finite set in $\mathbb Z_2$ with **pairwise distinct reductions**. The main example is $A=\{0,-1\}$. At each $a\in A$ choose a basis of $V_0$ with real weights $m_{a,i}\ge0$. At infinity choose another basis with weights $m_{\infty,i}=-b_i$, where $b_i\ge0$. Only the increasing filtrations by spans of basis vectors of weights at most a given value will matter. Coordinates below use the dual of the specified basis at that place.

For a subspace $W\le V$, write $s_a(W)$ for the sum of the weights of the induced filtration on $W$, using all places including infinity. Equivalently
$$
  s_a(W)=\max\bigg\{\sum_{i\in I}m_{a,i}:
          \text{the coordinate functionals in }I
          \text{ restrict to a basis of }W^*\bigg\}.
$$
Indeed take independent restrictions greedily in decreasing order of weight, counting at each strict level the codimension of the induced lower filtration. Define
$$
                   d(W)=-\sum_{a\in A\cup\{\infty\}}s_a(W),
              \qquad d_+=\max_{W\le V}d(W).
$$
The maximum exists since the list of possible values is finite. Weight sums, hence degrees, add on subspaces and quotients with their induced filtrations. On duals use the opposite filtration with negated weights.

Let $L$ be a positive integer and $R_N=\mathbb Z/2^N$. Take the module $S_{N,L}(V)$ of vector polynomials $g(x)$ in $V_0/2^N V_0$ whose coordinates obey
$$
    \operatorname{ord}_{a} g_i\ \ge \lfloor Lm_{a,i}\rfloor
                  \quad(a\in A),\qquad
       \deg g_i\ \le\lfloor L b_i\rfloor\quad(\infty).                \tag{1}
$$
Order is divisibility by the indicated power of $x-a$. Write $S_{0,L}^{\rm rat}$ for the same problem over $\mathbb Q_2$. Any uniformly bounded changes of the integer bounds in (1) are allowed. Put $\ell(M)=\log_2|M|$ for a finite module.

**Theorem.** With constants depending on the fixed data,
$$
 \begin{aligned}
     \dim S_{0,L}^{\rm rat}(V)&=L d_+ +O(1),\\
     \ell(S_{N,L}(V))&=N L d_+ + O\big(N+L\log(L+2)\big).
 \end{aligned}                                                     \tag{2}
$$
In particular as $L\to\infty$ with $\log L=o(N)$ the leading normalized dimensions agree. The order of the points modulo two is essential in the proof. There is no assumption that the coefficient flags of $V$ stay transverse modulo two.

## 2. A logarithmic Wronskian bound

For polynomials $f_1,\ldots,f_r\in\mathbb Z_2[x]$ of degree at most $D$ with independent coefficient rows over $\mathbb Q_2$, let $u$ be the minimum valuation of a nonzero maximal minor of their coefficient matrix. Write $v(f)$ for the minimum valuation of the coefficients, extended to rational functions by subtraction. This is a valuation by reduction of primitive polynomials modulo two. Then
$$
 v\!\left(\operatorname{Wr}(f_1,\ldots,f_r)\right)
                       \le u+C_r\log_2(D+2),                      \tag{3}
$$
where $\operatorname{Wr}$ uses derivative orders $0,\ldots,r-1$.

Use integral row operations and divide out the row powers of two given by Smith form. Their exponents sum to $u$ and the Wronskian loses exactly that valuation. It suffices to start with coefficient rows independent modulo two. The assertion for one row follows immediately.

Take a formal center $z$, extending the valuation to $\mathbb Q_2(z)$ by the same coefficient rule. Translation from $x$ to $z+t$ acts on coefficient lists through degree $D$ by an integral matrix with integral inverse. In particular $f_1(z)$ is a unit. Divide all the translated polynomials by $f_1(z+t)$ as power series through degree $D$. This is another invertible integral operation on the coefficient columns. The first row becomes $1$, hence the other $r-1$ rows on columns $1,\ldots,D$ have a unit minor. Differentiating the quotients shifts those columns to $0,\ldots,D-1$ and multiplies them by the corresponding positive integers. The same minor now has valuation at most $(r-1)\log_2(D+1)$.

The polynomial rows
$$
                     h_i=f_1f_i'-f_1'f_i\qquad(2\le i\le r)
$$
thus have a maximal minor of valuation at most $(r-1)\log_2(D+1)$. Indeed multiply the derivative series by the unit $f_1(z+t)^2$ through degree $D-1$ and use invariance of the ideal of minors under invertible integral operations. Allowing higher columns cannot increase the minimum valuation. Undoing translation on all columns leaves that minimum unchanged. These are originally polynomials over $\mathbb Z_2$, so the estimate in the larger valued field gives the claimed ordinary valuation bound.

By the product rule,
$$
                 \operatorname{Wr}(f_1,\ldots,f_r)
                     = f_1^{\,2-r}\operatorname{Wr}(h_2,\ldots,h_r).
$$
One first divides every row by $f_1$, removes the first constant row and differentiates the remaining quotients. Multiplying all functions in a Wronskian by a common factor multiplies it by that factor to the number of rows, by triangularity of the product rule. Induction with degree bound $2D$ proves (3).

## 3. No large family of sections when all degrees are nonpositive

Suppose $d(W)\le0$ for every $W\le V$. Tighten each degree bound at infinity by a sufficiently large **fixed integer** $c$. This costs only $O(N)$ in length, or $O(1)$ in ordinary dimension, by the number of coefficients discarded. We claim that for the tightened problem any primitive solution modulo $2^n$ has
$$
                             n=O(\log(L+2)).                       \tag{4}
$$
Primitive means at least one coefficient is a unit. A negative upper degree bound requires the coordinate to be zero.

Suppose otherwise and take a sequence with $n/\log(L+2)\to\infty$. Lift the solution arbitrarily to an integral vector polynomial of degree at most $D=O(L+1)$, using the common upper bound. Its coefficient matrix has Smith exponents
$$
                      0=u_1\le \cdots\le u_{\dim V},
$$
using infinity for absent rows and for one further index. Fix $C$ large enough for (3) in all ranks here, with a margin of at least $2\log_2(D+2)$ in the bound. Choose the first $r$ with
$$
            u_{r+1}> q+C\log_2(D+2),\qquad q=\sum_{i=1}^r u_i .
$$
Then $q=O(\log(D+2))$ by the failure of the earlier inequalities and the fixed dimension. Discard the higher Smith rows, obtaining a vector polynomial $g_0$ in an $r$-space $W_L$ that agrees with the original modulo $2^h$, where $h=\min(n,u_{r+1})$. In a primitive integral basis of $W_L$ its minimum maximal-minor valuation is $q$.

We may take $L\to\infty$ here. Alternatively, in the bounded degree case take a converging subsequence of primitive coefficient arrays, giving a primitive exact solution over $\mathbb Z_2$. Such an exact solution is excluded by the ordinary Wronskian argument at the end of this section. After a subsequence the rank $r$ is constant and the integral ambient bases from Smith reduction converge to an invertible integral basis, by compactness of $\mathrm{GL}(V_0)$. Thus $W_L$ tends to an $r$-space $W$. For a primitive exterior generator $\omega_L$ of $W_L$ in these bases write
$$
          g_0\wedge g_0'\wedge\cdots\wedge g_0^{(r-1)}
                              =w_L(x)\omega_L .
$$
By (3), $v(w_L)\le q+C_r\log_2(D+2)$, so $h-v(w_L)\to\infty$.

At each place choose coordinate restrictions attaining $s_a(W)$. Their determinant on $\omega_L$ is nonzero with bounded valuation because it tends to a nonzero number. The corresponding coordinate Wronskian of $g_0$ equals this determinant times $w_L$. The bounds (1), still valid modulo $2^h$, imply that at a finite point its vanishing order modulo $2^h$ is at least $Ls_a(W)-r-r(r-1)/2$, allowing a further fixed loss for any initial rounding errors. This follows by losing at most the derivative order in each column of a determinant term. At infinity the same Wronskian has degree at most $-Ls_\infty(W)-cr$ up to the fixed rounding error. Therefore the nonzero polynomial
$$
                              2^{-v(w_L)} w_L\bmod 2
$$
obeys all these orders and this degree bound simultaneously. Indeed there is still at least one bit of precision after dividing by the corresponding determinant and the content. Divisibility at $a$ is read by the coefficients in $x-a$, an integral change of coordinates.

The reductions of the finite points are distinct. The sum of the vanishing orders cannot exceed the degree, giving
$$
                    Ld(W)\ge cr-O_{A,\dim V}(1)
$$
with a fixed allowance also for the initial rounding errors. Taking $c$ larger than that allowance contradicts $d(W)\le0$. Exactly the same degree count on a nonzero rational solution, with $W$ the span of its coefficient vectors and the ordinary nonzero Wronskian, proves there are no such rational solutions to the tightened problem. This completes (4).

Any nonzero solution to the tightened congruences can be divided by its common power of two to become primitive at the remaining depth. By (4) the solution was therefore contained in the last $O(\log(L+2))$ bits of each of $O(L+1)$ coefficients. Restoring the top $c$ degrees gives
$$
   \ell(S_{N,L}(V))=O(N+L\log(L+2)),\qquad
   \dim S_{0,L}^{\rm rat}(V)=O(1).                                 \tag{5}
$$

## 4. Duality and the exact leading rank

Fixed changes of rational lattice or passage to a fixed subspace incur only $O(L+1)$ bits in the estimates. Here is a useful precise comparison. At a point the restrictions test each Taylor coefficient for membership in one of finitely many fixed filtration subspaces. At infinity the same holds for the ordinary coefficients. Use the intersection lattice on a fixed subspace $W$ and the quotient lattice on $V/W$. If an element of $W_0/2^N$ lies in an ambient filtration step modulo $2^N$, multiplying it by a fixed $2^s$ puts it in the induced step on $W$ modulo $2^N$. Indeed the induced map from $W_0$ modulo the intersection step to the ambient quotient is injective between free lattices. Its Smith exponents give the bound $s$. Take a common bound over the finite list of steps. The kernel of multiplication by $2^s$ on the coefficient arrays has length $O(L+1)$. The projection to the quotient respects the induced steps directly. Changing a fixed lattice by bounded denominators has the same cost by the two inclusion maps. Bounded rounding discrepancies impose only $O(1)$ extra scalar coefficient conditions. These observations justify using the induced filtrations in all estimates below.

Counting constraints at each Taylor level gives the lower bound $NLd(W)-O(N+L)$ for each $W$ by taking vectors in $W$ alone. Indeed the allowed degrees at infinity give $-Ls_\infty(W)+O(1)$ scalar variables and the finite points require at most $\sum_a Ls_a(W)+O(1)$ scalar equations. Take $W$ maximizing $d$. Every subspace of $V/W$ has nonpositive degree, by taking its preimage and using additivity. Its section space is negligible by (5), so for the upper bound it suffices to work on $W$. Every quotient of $W$ has nonnegative degree, again by maximality.

On $W$ consider the map from polynomial components with the degree bounds at infinity to the lists of required Taylor coefficients at the finite points. We show its cokernel has length $O(N+L\log(L+2))$. The dual of the cokernel has the same length by finite-ring elementary divisors. Write $m'_{a,i}=\lfloor Lm_{a,i}\rfloor$ for the indicated induced bounds, and let $\lambda_{a,i}$ be the local coordinate rows on $W$. A dual vector is a list of coefficients $c_{a,i,k}$ represented by the principal parts
$$
         h(x)=\sum_{a,i}\sum_{0\le k<m'_{a,i}}
                       \frac{c_{a,i,k}\lambda_{a,i}}{(x-a)^{k+1}} .
$$
Pairing with $g(x)$ is reading the coefficient of $x^{-1}$ in $h(x)g(x)$ at infinity, by expanding each denominator. The components $h_i$ in the dual infinity basis must therefore have orders at infinity at least $\lfloor L b_i\rfloor+2$. At each finite point the possible pole orders in the dual local basis are at most $m'_{a,i}$.

For integers $M_a\ge\max_i m_{a,i}$, with $M=\sum_a M_a\ge\max_i b_i$, multiply by $\prod_a(x-a)^{L M_a}$. If needed add a finite point with zero conditions when $A$ is empty. The result is a polynomial vector on $W^*$ with local weights $M_a-m_{a,i}$ and infinity weights $b_i-M$, up to bounded roundings. The map from the list to this polynomial is injective, since the other denominators are units at each point and the original principal parts are recovered separately, also over the finite rings. Any dual subspace has degree the negative of the degree of the corresponding quotient of $W$. The scalar shifts of the weights sum to zero. All dual subspaces therefore have nonpositive degree. Apply (5) to bound the cokernel.

Dimension of kernel now equals dimension of domain minus dimension of target plus this negligible cokernel, giving (2). The same proof over $\mathbb Q_2$ uses ordinary linear duality with the $O(1)$ bound in (5).

## 5. Consequences for the three binary lines

Take homogeneous polynomials of degree $L$ in $X,Y$ with the flags given by divisibility by the three forms $X,Y,X+Y$ to orders proportional to $L$, up to bounded roundings. On dehomogenizing by $Y=1$, these become the orders at $0,-1$ and a degree bound at infinity. Use the normalization $N(L+1)$ at finite depth and $L+1$ over the field.

A finite term with fixed rational or $2$-adic matrix coefficients can be written as the coordinate projection of the solutions to constant matrix equations on separate variable blocks constrained by individual input flags. Its rank is the difference of two kernel ranks after adjoining the output coordinates as equations. Clear fixed denominators and let $V$ be the coefficient kernel of each such system over $\mathbb Q_2$. For the equations modulo $2^N$, multiplying by a fixed power of two carries every solution to the reduction of the coefficient kernel before imposing the flag tests, by Smith form on the fixed matrix. The additional exclusions in restricting the flag conditions to that kernel cost $O(L+1)$ bits as in Section 4. Thus each kernel is of the form (1) on its coefficient space to the required precision. This proves equality of limiting ranks with ordinary characteristic zero for all the stated terms.

For an old rational binary relation $P$ at a fixed ordinary degree, and any $c\in\mathbb Q_2\setminus\mathbb Q$, we have
$$
                   2\dim(P_{\mathbb Q_2}\cap G_c)\le \dim P .
$$
Indeed let $S$ be the parameter space of the intersection, of dimension $s$. Project onto $s$ coordinates on which $S$ maps onto $\mathbb Q_2^s$. No nonzero rational functional on the resulting $2s$ coordinates can vanish on all pairs $(x,cx)$, so the projection of $P$ has dimension $2s$. Taking limits and approximating by finite terms gives
$$
                        2r(P\cap G_c)\le r(P)
$$
for every old relation, including its rank limits. This gives the claimed exclusion at distance one. A rational scalar graph is a primitive rational matrix construction.

The same result holds for the transfer tests from (2)–(3) of [the matrix formulation](TRANSFERS.md) with one variable and factors $1,x,1+x$. Indeed the ambient node interval is the space of polynomials of degree less than $dL$ for a fixed $d$. A translated column image is exactly $x^{aL}(1+x)^{bL}$ times the polynomials of degree less than $L$, with the monomial translation absorbed in $a$. Its three defining conditions are the corresponding two finite orders and the degree ceiling $(a+b+1)L-1$. Coordinate nodes are the case $b=0$. The kernel proof therefore applies for $L\to\infty$ with $\log L=o(N)$. To use the same conclusion at $L=2^N$ one must justify the change of degree because (3) alone would be insufficient there.

For dyadic $L\ge4N$ use the two-copy substitution into the doubled ambient interval via even and odd exponents. For the finite orders at zero and the degree bound, it carries the original test to the doubled one exactly for the displayed integer grid endpoints. For the factor $1+x$, one has $1+x^2=(1+x)^2-2x$. In raising to the power $bL$, terms with $N$ errors vanish, so the finite order at $-1$ decreases relative to the doubled requirement by at most $2N$. The image of two copies of the entire column input is therefore contained in the doubled column input with that order relaxed by at most $2N$. Since the unrelaxed ranks agree and the relaxed input gains at most $2N$ free coordinates, the normalized distance is $O(N/L)$. This reasoning holds for arbitrary products from the list, and fixed scalar graphs commute with the injection. By nonexpansion and dyadic summation all test ranks at $2^N$ differ by $o(1)$ from those at $L=2^{\lceil\log_2 N^2\rceil}$. The latter satisfy (2). In particular the limiting ranks of these one-variable grid tests, **without normalization by the number of nodes**, are integers. Indeed all the weights in the formula for them are integral.

**Scope.** This is a complete calculation on the three lines. The three-variable test for the seven readings includes factors depending on multiple variables. The present duality argument uses the fact that on a line principal parts have only finitely many coefficients per pole order. It does not establish the same formula for a higher-dimensional variety.
