# Optimal finite approximations from below and from above

**Graviterra · Gaussian flags and quantitative reconstruction · Written proofs**

Use [the polynomial section theorem](POLYNOMIAL-SECTIONS.md), with the old diagram $D$, the single hidden scalar $t=U$, the finite terms $D_0$ and their rank completion $D_1$. Fix **any** $R\in(D_1)_m$. A smaller relation gives only valid tuples, and a larger one retains every valid tuple. The [inner approximation theorem](POLYNOMIAL-SECTIONS.md#5-optimal-approximation-from-inside) treats the first requirement. Here we prove the dual formula and the exact cost of bounding a relation simultaneously on both sides.

## 1. Two old sequences determine both optima

Write $H_n=H_n(R)$ for the largest old label of lists $(v_i)_{0\le i<n}$ such that $\sum_i t^i v_i\in R$. For the opposite direction put
$$
  J_n(R)=\text{least old label containing }\{(v,tv,\ldots,t^{n-1}v):v\in R\}.
$$
Take $H_0=J_0=0$. Old meets and joins give these labels since the old embedding preserves rank limits and the finite lattice operations. In formulas for profiles use
$$
       d_n=r_x(H_n),\qquad e_n=r_x(J_n),\qquad r=r_x(R),
       \qquad L_n^-=nr-d_n,\qquad L_n^+=e_n-nr .
$$
Here $r_x$ is local rank on the old central chamber with unary mass one. The dependence on $x$ is suppressed and identities of profiles hold almost everywhere.

**Theorem.** For each integer $h\ge0$, the following simultaneous pointwise optima are attained by one subrelation and one superrelation of $R$, respectively.
$$
 \begin{aligned}
  \max_{P\subseteq R,\ \operatorname{cost}(P)\le h}r_x(P)
          &=\inf_{n\ge1}\frac{d_n+h}{n},\\
  \min_{P\supseteq R,\ \operatorname{cost}(P)\le h}r_x(P)
          &=\sup_{n\ge1}\frac{e_n-h}{n}.                           \tag{1}
 \end{aligned}
$$
In particular the optimal global distances for the two constraints are
$$
                   E_h^\pm(R)=
        \int_X\sup_{n\ge1}\frac{L_n^\pm(x)-h}{n}\,d\mu(x).       \tag{2}
$$
The signs $-$ and $+$ denote approximating from below and above respectively. In (1) simultaneous pointwise optimality means that each competitor satisfies the stated bound almost everywhere and one fixed term realizes the bound almost everywhere.

Both nondecreasing sequences $L_n^-,L_n^+$ have the same supremum, possibly infinite. Their asymptotic **slopes** can differ. In fact write
$$
       R_-=\bigvee_{P\in D_0,\ P\subseteq R}P,\qquad
       R_+=\bigwedge_{P\in D_0,\ P\supseteq R}P .
$$
Then
$$
       \lim_n L_n^-/n=r-r_x(R_-),\qquad
       \lim_n L_n^+/n=r_x(R_+)-r .                               \tag{3}
$$
Thus polynomial data distinguish the losses in the two directions, including the [finite hull](HULLS.md) from above. The unconstrained two-sided rank topology has $D_0$ dense by definition.

## 2. A two-parameter rank identity

Here is a direct connection between the two sequences. Enumerate the two sets $t+2\mathbb Z$ and $t+1+2\mathbb Z$ as $(z_i)_{i\ge1}$ and $(w_j)_{j\ge1}$, respectively. Use the first $p$ and $q$ entries. For a rational translate $a=t+c$ write $R(a)=\sigma_c R$ for the isometric translate. Set
$$
    C_{ji}=\frac{1}{w_j-z_i},\quad
    X_p=\prod_{i=1}^p R(z_i),\quad Y_q=\prod_{j=1}^q R(w_j),
    \qquad L_{p,q}=r_x(C X_p+Y_q)-q r .
$$
As in [the Cauchy comparison](OCCURRENCE-FLAGS.md#2-a-comparison-at-several-parameters), $L_{p,q}$ is the rank from the source into the quotient by the receiver spaces. It is nonnegative and nondecreasing in each index. We claim
$$
                 \sup_q L_{p,q}=L_p^-,\qquad
                 \sup_p L_{p,q}=L_q^+ .                          \tag{4}
$$

For the first identity, the source tuples $(v_i)$ correspond bijectively to the coefficients of
$$
                  f(z)=\sum_i v_i\prod_{k\ne i}(z-z_k)
$$
satisfying $f(z_i)\in R(z_i)$. This is ordinary interpolation, since $R(z_i)$ is linear over $B(t)$. The additional conditions $Cv\in Y_q$ are exactly $f(w_j)\in R(w_j)$. As $q$ increases, the intersection of the latter conditions alone is old by [translation descent](STABILIZERS.md#2-infinite-subgroups-and-local-specialization), since translation by two permutes the full odd list. This old intersection is $H_p$. Indeed translate one condition back to $t$ and use old invariance. Conversely every old solution at $t$ is a solution at all translates. Thus the source conditions make no further restriction in the limit. Subtracting the limiting kernel rank from $p r$ proves the first identity.

For the second put $M_q(z)v=(v,zv,\ldots,z^{q-1}v)$. The $q$ polynomials $\prod_{k\ne j}(w_k-z)$ form a basis of polynomials of degree below $q$. Applying their coefficient rows to $M_q(z)v$ is an invertible change of coordinates on the list space. At $z=z_i$ the resulting list equals the $i$-th Cauchy column times $v$ and the common nonzero scalar $\prod_k(w_k-z_i)$. At $z=w_j$ only slot $j$ survives and has a nonzero scalar. Thus $r_x(C X_p+Y_q)$ is the rank of the sum of the spaces $M_q(a)R(a)$ for all the points used. The closed sum over the even list alone is old by translation descent, and equals $J_q$ by the same argument as for the intersection. Adding odd points does not change the limit, proving (4).

Consequently $\sup_n L_n^-=\sup_{p,q}L_{p,q}=\sup_n L_n^+$. For any term $P$ of cost at most $h$, both deficits are at most $h$ by the polynomial section theorem. As $H_n$ and $J_n$ preserve inclusions, the two bounds in (1) follow immediately.

## 3. The generator ranks and the equation ranks

For the inner direction use [the leading coefficient argument](POLYNOMIAL-SECTIONS.md#3-recovering-the-polynomial-generators). It gives old spaces $B_j$ and polynomial maps $P_j(t)$ of degree at most $j$ on $B_j$ with the following properties. Their leading maps are inclusion, their images in $R$ sum directly on every finite list, and with $b_j=r_x(B_j)$,
$$
            d_n=\sum_{j<n}(n-j)b_j,\qquad \sum_j b_j\le r.        \tag{5}
$$

Here is a direct dual construction of old **equations** with no duality assumption on the Gaussian model. Put $Z_{-1}=V^m$ and
$$
            Z_j=\{v:(0,\ldots,0,v)\in J_{j+1}\}\quad(j\ge0).
$$
Projecting $J_{j+1}$ to either its prefix or its suffix of length $j$ gives $J_j$. For example, a projection contains the required list, since $tR=R$ for the suffix. Its inverse image of $J_j$ is an old label containing all the original lists, proving the other inclusion by minimality. Thus $Z_j\subseteq Z_{j-1}$ and
$$
                        e_{j+1}-e_j=r_x(Z_j).
$$
Choose old complements $Z_{j-1}=C_j\oplus Z_j$. Write $c_j=r_x(C_j)$. Since $e_n\ge nr$ by (4), we have
$$
         e_n=nm-\sum_{j<n}(n-j)c_j,\qquad \sum_j c_j\le m-r .    \tag{6}
$$

Let $p_j:V^m\to C_j$ project onto $C_j$ along the earlier $C_i$ and $Z_j$. There is an old map $D_j:(V^m)^j\to C_j$ such that
$$
            p_j v_j=D_j(v_0,\ldots,v_{j-1})
                               \quad ((v_0,\ldots,v_j)\in J_{j+1}).
$$
Indeed the value is unique on the prefix image since $p_j$ kills $Z_j$. Project the old graph and extend by zero on an old complement. This gives polynomial equations
$$
          A_j(t)v=p_j t^j v-D_j(v,tv,\ldots,t^{j-1}v)=0
                                \qquad(v\in R).                   \tag{7}
$$
Interpret the second term as zero for $j=0$. Every finite stack of the maps $A_j(t)$ is onto the product of its $C_j$. Reverse each row polynomial separately and put the new variable equal to zero. The resulting map is the stack of the $p_j$, which is onto by the nested splittings. The generic map still has full image rank by [the polynomial rank inequality](POLYNOMIAL-SECTIONS.md#3-recovering-the-polynomial-generators), and scalar rescaling returns the stated stack.

## 4. Selecting and packing the optimal pieces

For either array $a_j=b_j$ or $a_j=c_j$, choose profiles $0\le u_j\le a_j$ in increasing order of $j$ up to total weighted budget $\sum_j j u_j\le h$. Explicitly take $u_0=a_0$ and at every positive $j$ take the lesser of $a_j$ and the remaining budget divided by $j$. These are measurable. Then
$$
      \sum_j u_j=\inf_{n\ge1}
                \frac{h+\sum_{j<n}(n-j)a_j}{n}.                  \tag{8}
$$
Indeed the right side bounds any admissible total above by separating indices below $n$ from the rest. If a first index is cut short, equality holds at that index. If none is cut short, let $n$ tend to infinity and use summability of $a_j$.

In the inner case select old subspaces of $B_j$ of profiles $u_j$ and sum their images by $P_j(t)$. Finite partial sums have rank the sum of the selected ranks, are contained in $R$, and cost at most $h$ by [packing](POLYNOMIAL-SECTIONS.md#4-a-single-finite-construction-for-countably-many-chains). Their increasing limit is itself of cost at most $h$ by closedness. This attains the first bound in (1).

In the outer case project each $C_j$ onto a selected old summand of profile $u_j$ and impose the corresponding projected equation (7). Finite stacks have exactly the sum of the selected ranks by surjectivity. A projected equation of degree $j$ is evaluated by Horner's rule, using $j$ multiplications on that summand. For any finite list the required state slots inject into $V^h$ by old comparison, since the summed local profile is at most $h$. Encode the list, apply $h$ copies of $t$ and decode, with old equations imposing the Horner recursion. The kernel of the finite stack therefore has cost at most $h$. Pass to the decreasing limit by closedness to obtain the second optimizer of (1) from (6) and (8).

Both selections use [old cutting and comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber). The global formulas follow from modular rank on nested pairs. Taking $h\to\infty$ in the two optimal ranks gives $\sum b_j$ and $m-\sum c_j$ respectively. These are precisely the ranks of $R_-$ and $R_+$, since any finite sum or intersection of finite terms has some finite cost. Equations (5) and (6) now give (3).

## 5. A common budget for a pair of nested bounds

Suppose one requests $P\subseteq R\subseteq Q$ and charges the occurrence cost of the **product** $P\times Q$. Let $h$ be the budget as before. The exact minimum of $\rho(P,Q)$ is
$$
              \int_X \sup_{n\ge1}
              \frac{L_n^-(x)+L_n^+(x)-h}{n}\,d\mu(x).            \tag{9}
$$
Indeed $H_n$ of a product is the product of the two $H_n$ after reordering, by taking old projections to both blocks. Thus $\Delta_x$ from the polynomial section theorem adds on products, and either expression in (4) computes the same supremum for a given relation. The inner and outer bounds of Section 2 together give
$$
 n(r_x(Q)-r_x(P))\ge L_n^-(R)+L_n^+(R)-\Delta_x(P)-\Delta_x(Q)
                    \ge L_n^-(R)+L_n^+(R)-h .
$$
For attainment apply (8) to the combined array $b_j+c_j$ and divide the chosen portion at each index between the two arrays, never exceeding their individual entries. Pack both families of chains together in the same $h$ slots for each finite cutoff. Closedness gives the product in the limit. Its width gives equality by (5), (6), and (8).

These are statements about ranked labels and finite term occurrence cost. Infinite joins and meets here are rank limits. No assertion about a literal union on vectors is required.

## 6. Arbitrary and independent losses on the two sides

For every two measurable profiles $a,b:X\to[0,1]$ there is a **total unary graph** $R\in D_1$ such that
$$
             1-r_x(R_-)=a(x),\qquad r_x(R_+)-1=b(x).             \tag{10}
$$
In particular the graph can have no nonzero finite subrelation and no proper finite superrelation, even though it is a rank limit of finite total graphs. In that case every finite budget has error one in each directed problem.

We give the construction explicitly, using the coding by disjoint degree ranges from [the example of a proper dense domain](QUOTIENT-MODELS.md). Work on any old summand $W=eV$, with $e$ an old idempotent of possibly varying profile $w$. Choose orthogonal old idempotents $q_j\le e$ of profiles $2^{-j}w$ for $j\ge1$, and write $e_N=\sum_{j\le N}q_j$, so $e_N\to e$ in rank. For each $j$ split $W$ anew into $2^j$ equal-profile old summands. Choose old isomorphisms $B_{ji}$ from $q_jV$ onto the respective summands, extended by zero off $q_j$. Take inverse maps $D_{ji}$ extended by zero on the other summands and off $W$. Define operators in the completed corner by
$$
           L=\sum_{j\ge1}\sum_{i=1}^{2^j} t^{ji}B_{ji},\qquad
           M=\sum_{j\ge1}\sum_{i=1}^{2^j} t^{ji}D_{ji}.
$$
For $L$ each inner sum factors through $q_j$, and for $M$ it lands in $q_jV$. The rank tails are therefore summable. We have $Le_N,e_N M\in A[t]$ where $A$ is the old graph ring. Thus $\Gamma_L$ in $W^2$ is a join from below of finite restrictions, and $\Gamma_M$ is a meet from above of the finite conditions $e_N y=e_N M x$.

No nonzero polynomial row on the corner annihilates the graph of $L$, and no nonzero polynomial column lies in the graph of $M$. More precisely, for polynomial operators with the indicated source or range restrictions,
$$
        b=be,\ bL\in A[t]\ \Longrightarrow\ b=0,\qquad
        c=ec,\ Mc\in A[t]\ \Longrightarrow\ c=0 .                \tag{11}
$$
For the first multiply by $q_j$ on the right with $j$ greater than both polynomial degrees. This isolates $\sum_i t^{ji} b B_{ji}$, whose degree ranges are disjoint from one another and from the bounded-degree polynomial $(bL)q_j$. The [faithful polynomial action](NONAMBIENT.md#5-all-finite-predicates-are-intersections-of-row-kernels) gives $bB_{ji}=0$ for each $i$. Their images span $W$, giving the claim. Multiply on the left by $q_j$ for the second and use that the $D_{ji}$ jointly separate $W$.

Here are the two finite separation principles used next. Every finite relation is the intersection of kernels of the polynomial rows killing it by the cited row theorem and clearing scalar denominators. It is also the closed sum of the images of polynomial columns it contains by [polynomial generators](POLYNOMIAL-SECTIONS.md#3-recovering-the-polynomial-generators). Indeed the generating maps on old subspaces can be composed with old projections onto those subspaces, then split into individual columns. Thus (11) gives full hull for $\Gamma_L$ and zero inner join for $\Gamma_M$ in the corner.

Both conclusions hold simultaneously for $T=L+M$.

* If $b=be\ne0$ is polynomial and $bT$ polynomial, choose $N$ with $\ell(b(e-e_N))<\ell(b)$, where $\ell$ is operator rank. Finite row separation on the image of $b(e-e_N)$ gives a polynomial $d$ with $db(e-e_N)=0$ and $db\ne0$. Then $dbL=dbT-db e_N M$ is polynomial, contradicting (11).
* If $c=ec\ne0$ is polynomial and $Tc$ polynomial, choose $N$ with $\ell((e-e_N)c)<\ell(c)$. Finite column separation in the kernel of $(e-e_N)c$ gives a polynomial $d$ with $(e-e_N)cd=0$ and $cd\ne0$. Then $Mcd=Tcd-Le_Ncd$ is polynomial, again contradicting (11).

The zero map, $L$, $M$ and $L+M$ give loss pairs $(0,0),(0,w),(w,0),(w,w)$ in that order on the corner. Split the full space into four old summands of respective profiles $(1-a)(1-b),(1-a)b,a(1-b),ab$ and use these four maps. The inner joins and outer hulls add on such products. For the first use projections of finite subrelations to each factor, and for the second take preimages of finite superrelations on each axis. The converse bounds use products. Old coordinate isomorphisms between a space and the product of its summands have zero cost. This proves (10).

For the extreme example $a=b=1$ both suprema in (4) are the full index $p$ or $q$ for each fixed index, yet $L_{n,n}/n\to0$ in integrated rank. In fact for any completed label a finite approximant $P$ of cost $h$ gives
$$
                \int_X L_{n,n}(R)\,d\mu\le h+n\rho(P,R).
$$
Replacing the source product by that of $P$ costs at most $n(r(R)-r(R\cap P))$ in image rank, and changing the receiver quotient costs at most $n(r(P)-r(R\cap P))$. Here ranks on the right are global. Use $\int L_{n,n}(P)\le h$ and then density. Thus the two separate large-list limits in (4) cannot be replaced by one diagonal limit.
