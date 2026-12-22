# The full arithmetic rank lattice has an intrinsic scalar ring

**Graviterra** · Gaussian flags and reconstruction

There are two different rank tables in the seven-reading experiment. The [generated table](README.md) uses the score cuts and all their rational constructions and rank limits. The **full table** retains the limits of *all* stage submodules in every finite arity. Here we determine the center of the ring of operators whose graphs belong to that full table.

The center is a commutative local ring with nilpotents. Its residue field is recoverable from the rank data. It has transcendence degree continuum over the embedded $\mathbb Q_2$, and each maximal subfield of the center maps isomorphically onto it. Consequently this much scalar structure is forced in **every** rational realization of the full table. The familiar tensor shear lies outside the center. Even the extra probe that detects that shear is fixed by all units of the center.

## 1. Setup and result

Take a free ultrafilter $\mathcal U$ on the positive integers, ring depths $N=N_n\to\infty$, arbitrary ranks $d=d_n\ge1$, and stages
$$
                       M_n=(\mathbb Z/2^N)^d .
$$
At each stage normalize the base-two logarithm of the size of a submodule by $Nd$. In arity $a$, identify sequences of submodules of $M_n^a$ when their symmetric rank distance tends to zero along $\mathcal U$. All arities, all rational matrix operations and normalized ranks form the full table. The [function-space realization](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md) realizes it as distinguished rational subspaces in powers of $W$. The seven-reading construction uses $d=168\cdot8^{2N^4}$, but the answer here does not depend on $d$.

Let $E$ denote the ring of rational operators on $W$ whose graphs are distinguished. This ring is **intrinsic to the table**. A binary relation is the graph of a total map exactly when its first projection is full and its intersection with the vertical axis is zero. Addition and composition of maps are rational matrix operations, intersections and projections on graphs. The image rank $\operatorname{rk}(A)$ is the rank of the second projection. Isomorphic full tables therefore have isomorphic ranked rings $E$ and centers $Z(E)$.

Write $\,{}^*\mathbb Q_2$ for the field of sequences of $2$-adic numbers modulo equality on a $\mathcal U$-large set. For $a=(a_n)$ put
$$
 \nu(a)=\lim_{\mathcal U}\frac{v_2(a_n)}{N_n},\qquad v_2(0)=+\infty,
$$
using the extended real line for the limit. Put
$$
 \mathcal O=\{a:\nu(a)\ge0\},\qquad
 \mathfrak m=\{a:\nu(a)>0\},\qquad
 \mathfrak j=\{a:\nu(a)\ge1\}.
$$
The first is a subring, the latter two are ideals in it, and $\mathfrak m$ is its unique maximal ideal. Indeed the valuation inequality gives closure under addition, and the elements of valuation zero have reciprocals of valuation zero.

**Center theorem.**
$$
 \boxed{
             Z(E)\cong\mathcal O/\mathfrak j,
 \qquad \operatorname{rk}([a])=\max(0,1-\nu(a)).
 }
 \tag{1}
$$
Its elements are exactly the graph-defined operators $A$ with
$$
                     A^{\oplus b}L\subseteq L
$$
for every distinguished subspace $L$ of every arity $b$. Its units are exactly the graph-defined operators fixing all these spaces setwise.

The distinction between graph-defined and arbitrary linear maps matters here. We are classifying a ring reconstructed from subspace data. We do not claim that every abstract rational automorphism fixing the table has a distinguished graph.

## 2. Scalar sequences and arbitrary graphs

An integral scalar sequence $a_n\in\mathbb Z_2$ acts on function values by reduction modulo $2^N$. Its graph is distinguished and it sends every stage submodule into itself. Its image rank in the limit is $1-\min(1,\nu(a))$, by counting the image on each of the $d$ coordinates. When $\nu(a)=0$, this map is invertible. Both kernel and cokernel have normalized length tending to zero. Equivalently its graph has zero vertical kernel after swapping the two coordinates, and full second projection before swapping. In finite arity its restriction to any distinguished subspace has the same rank as that subspace, since the kernel length is bounded by the arity times the ambient loss. The inclusion is then equality by rank strictness.

For general $a\in\mathcal O$, clear coordinatewise denominators by $s_n=2^{\max(0,-v_2(a_n))}$, using exponent zero at $a_n=0$. Then $\nu(s)=0$. Interpret $a$ by the product of the integral action of $sa$ and the inverse of the integral action of $s$. Different choices yield the same result by cross multiplication. This defines a ring map with the rank formula of (1) and kernel exactly $\mathfrak j$. Every resulting operator preserves every distinguished subspace by inclusion. Applying this to the graph of any operator in $E$ shows it commutes with that operator.

To prove that these exhaust the center, first consider **any** graph-defined operator $T$. Represent its graph by $G_n\subset M_n\oplus M_n$. The first projection $D_n$ has normalized length tending to one. In a basis of $M_n$ the module $D_n$ is generated by $2^{a_i}e_i$, $0\le a_i\le N$, with
$$
                   \delta_n=\frac1{Nd}\sum_i a_i\longrightarrow_{\mathcal U}0 .
$$
Take $h_n=\lceil N\sqrt{\delta_n}\rceil$. Then $h_n/N\to_{\mathcal U}0$ and the fraction of indices with $a_i>h_n$ tends to zero. On each remaining index choose $y_i$ with $(2^{h_n}e_i,y_i)\in G_n$. Take the matrix $B_n$ sending $e_i$ to $y_i$ on these indices and to zero elsewhere. On the free submodule spanned by the good coordinates,
$$
                         (2^{h_n}x,B_nx)\in G_n .
$$
This submodule represents the whole space in the limit. Thus the induced matrix map $B$ satisfies $B=T\,2^{h_n}$, where the right factor denotes the scalar sequence. That factor is a central unit. Consequently every element of $E$ is a stage-matrix map divided by a central scalar unit of this kind.

## 3. A finite quantitative test for a scalar

For $R_j=\mathbb Z/2^j$ and a matrix $X$ over $R_j$ write $\lambda_j(X)=\log_2|\operatorname{im} X|$. Let $B$ be a square $d$ by $d$ matrix over $R_N$ and $C$ a uniformly random matrix of the same size. Denote reductions to $R_j$ by subscripts and write $[B,C]=BC-CB$. Put $\mu=\min_b\lambda_N(B-bI)$. Then
$$
 \boxed{\mu\le \mathbb E_C\lambda_N([B,C])+\log_2(N+1).}
 \tag{2}
$$
Fix $x\in R_N^d$ of additive order $2^j$, $1\le j\le N$, and write $x=2^{N-j}u$ with $u$ primitive over $R_j$. Complete $u$ to a basis. In that basis write
$$
                       B_j u=a u+w
$$
with $w$ in the span of the remaining basis vectors. For a uniform matrix $C$ the vectors $C_j u$ and $C_j w$ are independent, since they use separate columns in this basis. The first is uniform. If $w=0$ the second is constant and still independent. The equation $[B,C]x=0$ becomes
$$
                      (B_j-aI)C_j u=C_j w .
$$
Conditioning on the right side, its probability is at most $2^{-\lambda_j(B_j-aI)}$. Any lift of $a$ to $R_N$ gives a matrix whose image length increases by at most $(N-j)d$ upon lifting, by reduction of its image modulo $2^j$. Hence the probability is at most $2^{(N-j)d-\mu}$.

There are at most $2^{jd}$ vectors of order $2^j$. Summing over $j$ and including zero gives
$$
       \mathbb E_C|\ker[B,C]|\le (N+1) 2^{Nd-\mu}.
$$
Jensen's inequality applied to the logarithm proves (2). This yields a normalized error of at most $\log_2(N+1)/(Nd)$, vanishing even for fixed $d$.

## 4. Completing the center theorem

Suppose $T$ is central, and use Section 2 to write $T=B s^{-1}$ with $s$ a central scalar unit and $B$ induced by matrices $B_n$. Then $B$ commutes with every stage-matrix sequence. In particular choose at each stage a matrix $C_n$ maximizing the length of $[B_n,C_n]$. The induced commutator has rank zero, so
$$
             \lim_{\mathcal U}\frac{\max_C\lambda_N([B_n,C])}{Nd}=0.
$$
By (2), whose additive term is negligible after division by $Nd$, there are stage scalars $b_n$ such that $B_n-b_n I$ has vanishing normalized image length. Thus $B$ equals the action of $(b_n)$ and $T$ is in the image of $\mathcal O$. Together with Section 2 this gives (1). A graph-defined operator preserving every distinguished subspace by inclusion commutes with each distinguished graph map, so the characterization by preservation follows in both directions. The corresponding equality statement follows by applying it to the operator and its inverse, whose graph is obtained by swapping coordinates. ∎

In particular for a graph-defined operator $T$ the rank distance to the center satisfies
$$
 \frac12\sup_{C\in E}\operatorname{rk}(TC-CT)
 \ \le\ \inf_{z\in Z(E)}\operatorname{rk}(T-z)
 \ \le\ \sup_{C\in E}\operatorname{rk}(TC-CT).
$$
For the upper bound use (2) with $T=B s^{-1}$ and a stagewise maximizer for $B$. Multiplication by the central unit $s$ does not alter ranks. For the lower bound expand with $T-z$. The image rank of a product is bounded by either factor's rank, by the stage-matrix description and invariance under central units.

Both constants are sharp for even $d$. The projection onto the first half has distance at most $1/2$ by comparison to zero, and its commutator with the block interchange is invertible. For the upper constant repeat the block $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$. It has no eigenvalue modulo two, so subtracting any integral scalar leaves it invertible. Central denominators $2^{o(N)}$ leave this distance one by the same two valuation cases as in Section 7.

## 5. The intrinsic field and its coefficient fields

The center has unique maximal ideal $\mathfrak m/\mathfrak j$, exactly the set of elements of rank below one. Its nonzero elements are nilpotent since a sufficiently large multiple of any strictly positive valuation exceeds one. The ideal as a whole is not nilpotent. For example $2^{\lfloor cN\rfloor}$ has rank $1-c$ for every fixed $0<c<1$ and its $k$th power survives for $kc<1$.

The quotient
$$
                        k=\mathcal O/\mathfrak m
$$
is therefore an intrinsic field. Both the center and $k$ contain the constant sequences $\mathbb Q_2$. Indeed every fixed nonzero constant has valuation zero in the normalized scale.

**Independent elements by scalars alone.** For $0<\alpha<1$ put $t_{\alpha,n}=2^{\lfloor N_n^\alpha\rfloor}$. Every nonzero polynomial in finitely many such variables with coefficients in $\mathbb Q_2$ has valuation zero in the normalized scale. To see this, combine equal monomials and examine their ordinary valuations
$$
             v_2(c)+\sum_i a_i\lfloor N^{\alpha_i}\rfloor .
$$
For two different exponent vectors the largest $\alpha_i$ at which they differ decides the order eventually. Hence one term has strictly lowest valuation for all sufficiently large $N$ and determines the valuation of the sum. This valuation is $o(N)$. Each nonzero polynomial thus acts by a central unit. In particular the center contains a subfield
$$
                  \mathbb Q_2(t_\alpha:0<\alpha<1)
$$
which embeds into $k$ upon reduction. The transcendence degree of $k$ over the displayed $\mathbb Q_2$ is exactly continuum, since the cardinality of all sequences of $2$-adic numbers is continuum. No exterior algebra or Gaussian law enters this argument.

**Maximal subfields.** Every unital subfield of the center embeds into $k$ since nonzero field elements are units. By Zorn's lemma it lies in a maximal subfield $F$. We show $F\to k$ is onto. If an element of $k$ is transcendental over the image, lift it arbitrarily to the center. Every nonzero polynomial over $F$ in the lift has nonzero residue, hence is a unit. This enlarges $F$, a contradiction. Otherwise an element outside the image has an irreducible polynomial $p$ over $F$ with nonvanishing derivative at that residue, since the characteristic is zero. For any lift $x$, $p'(x)$ is a unit and $p(x)$ is nilpotent. Replacing
$$
                        x\longmapsto x-p(x)/p'(x)
$$
preserves the residue and makes the new error divisible by the square of the old error by polynomial expansion. After finitely many steps the error is zero. This gives an embedding of the field $F[X]/(p)$ extending $F$, again impossible. Thus every maximal subfield maps isomorphically to $k$.

The intrinsic quotient field and a chosen lift of it are distinct notions. This proof identifies the isomorphism type of every maximal subfield without selecting one canonically.

## 6. Recovering the ordinary $2$-adic field without naming a lift

Even the ordinary $2$-adic field can be recovered as a quotient followed by a fraction field. Work inside $k$ and form the intrinsically specified set
$$
        R_0=\{x\in k:\exists y\in k,\ y^2=1+8x^2\}.
$$
Then
$$
 R_0\text{ is a ring},\qquad
                 R_0/\bigcap_{m\ge1}2^m R_0\ \cong\ \mathbb Z_2.
 \tag{3}
$$
The fraction field of this last ring is $\mathbb Q_2$.

For a representative $(x_n)$ of a nonzero class in $k$, the ordinary valuations are $o(N)$ along the ultrafilter. Changing the representative changes it by a sequence of strictly positive normalized valuation, so the ordinary valuations agree on a large set. We claim $R_0$ consists precisely of classes represented by $2$-adic integers on a large set.

For integral $x_n$, $1+8x_n^2$ is a square in $\mathbb Z_2$. An odd root modulo $2^m$ for $m\ge3$ can be corrected by either zero or $2^{m-1}$ to give a root modulo $2^{m+1}$. The resulting roots form a Cauchy sequence. Thus one can choose unit roots coordinatewise. Conversely, if $v_2(x_n)=-1$, then $1+8x_n^2$ is $3$ modulo eight, precluding a square even up to an error divisible by eight. If $v_2(x_n)\le-2$, the valuation of $1+8x_n^2$ is the negative odd integer $3+2v_2(x_n)$, again precluding a square up to that precision. An equation in $k$ requires a difference of strictly positive normalized valuation, in particular divisible by eight on a large set. This proves the claim, including zero.

For integral representatives take the unique ultrafilter-selected residue modulo $2^m$ for each standard $m$. These residues are compatible and define a homomorphism $R_0\to\mathbb Z_2$. It is onto by constant sequences. Its kernel is precisely $\bigcap_m 2^m R_0$ by the integral description, proving (3). Although the final intersection uses countably many standard integers, its definition is invariant under every isomorphism of the original full table.

## 7. Where the tensor shear sits

Let $U$ be the original seven-reading shear. The [finite scalar-distance theorem](../gaussian-shear-rank/README.md#2-exact-finite-distance) gives a minimum $d_{N,m}\to1$ over all stage ring scalars for $m=2N^4$. The larger center in (1) permits denominators. Nevertheless
$$
              \boxed{\operatorname{rk}(U-z)=1\quad(z\in Z(E)).}
$$
Write $z=b/s$ with integral $b_n$ and $s_n=2^{h_n}$, $h_n/N\to_{\mathcal U}0$. Multiplying by $s$ preserves rank. At a stage with $v_2(b_n)\ge h_n$, factor out $s_n$ to see that the rank of $s_nU_n-b_nI$ is at least $d_{N,m}-h_n/N$. If $v_2(b_n)<h_n$, factoring out $2^{v_2(b_n)}$ leaves a matrix invertible modulo two, hence invertible over the stage ring. Its product with that scalar has rank $1-v_2(b_n)/N$. Stages with $h_n\ge N$ can be ignored. Both bounds give the asserted limit.

Thus two copies of a rational function field over $\mathbb Q_2$ can have very different meanings. The sequence scalars in Section 5 fix **every** distinguished subspace, including the [additional graph probe](../gaussian-shear-rank/ONE-PROBE.md). The tensor shear moves this probe to a complement and has maximal operator distance from **every** central scalar. They cannot be identified by a symmetry of the full rank table, which preserves its center.

## 8. The center among all invisible endomorphisms in the original model

Now consider all rational endomorphisms of the specific function realization preserving each full-table predicate by inclusion. Denote this second ring by $E_{\mathcal H}(W)$. Its elements are not initially required to have graphs in the table. Its center is nevertheless exactly $Z(E)$ from (1). One inclusion holds since the scalar graphs of Section 2 are distinguished, so every endomorphism in $E_{\mathcal H}(W)$ commutes with them. Here is the reverse inclusion.

Use $E_n=M_n$, the sets $\Omega_n=E_n^n$, the normalization $L_n=N_nd_n$, and the quotient by functions with negligible log image size from the [function construction](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md).

Take $T\in Z(E_{\mathcal H}(W))$. Every stagewise precomposition by arbitrary functions $\Omega_n\to\Omega_n$ acts linearly on $W$ and preserves all distinguished predicates, so commutes with $T$. Let $e_n:\Omega_n\to E_n$ be the first projection, choose a section $j_n$, and choose representatives $g_n$ of $T[e]$. Define $\psi_n=g_n\circ j_n:E_n\to E_n$. Applying commutation to the precomposition $j_n\circ f_n$ gives, simultaneously for every sequence $f$,
$$
                       T[f]=[\psi_n\circ f_n].
$$

Suppress $n$ temporarily. Define the two finite quantities
$$
 \begin{aligned}
  \Delta &=\{\psi(u+v)-\psi(u)-\psi(v):u,v\in E\},\qquad C=|\Delta|,\\
  D_A(x)&=\psi(Ax)-A\psi(x),\qquad
          B=\max_{A\in\operatorname{End}_R E}|\operatorname{im}D_A|.
 \end{aligned}
$$
Then $\log_2 C=o(L)$ by additivity of $T$ on the first two coordinate projections, which enumerate all pairs. Also $\log_2 B=o(L)$. Every sequence of matrices $A$ has a distinguished graph, so $T$ preserves it and commutes with the corresponding maps. Apply this to the first projection and choose maximizing matrices at each stage.

### A finite collision estimate for arbitrary functions

Give $E=R^d$ an auxiliary commutative bilinear multiplication lifting multiplication in $\mathbb F_{2^d}$. Choose a basis of that finite field and lift each symmetric structure constant to zero or one. No associativity of the lift is needed. Write $L_u$ for multiplication by $u$. If $u$ is primitive, meaning that some coordinate is odd, then $L_u$ is invertible by reduction modulo two.

Set $r=\lceil\log_2 B\rceil$. We can assume $r<Nd$ on an ultrafilter-large set of stages. For independent uniform $x,z,y\in E$, the collision
$$
                       D_{L_y}(x)=D_{L_y}(z)
$$
has probability at least $1/B$ by Cauchy–Schwarz conditional on $y$. The event $x-z\in2^{\lfloor r/d\rfloor+1}E$ has probability at most $1/(2B)$. Hence we can fix $x,z$ with $x-z=2^\ell u$, $u$ primitive, $\ell d\le r$, for which the collision holds on a set $S_0$ of $y$ of density at least $1/(2B)$.

Let $w=\psi(x)-\psi(z)$. On this set
$$
                    F(y)=\psi((x-z)y)-wy\in-\Delta,
$$
since the collision gives $\psi(xy)-\psi(zy)=wy$. The additive defect of $F$ lies in $\Delta$ everywhere. For each value $b$ of $F$ choose $t_b$ with $F(t_b)=b$. Count pairs $(b,y)$ with $y\in S_0$ by their sums $t=t_b+y$. Each fixed $t$ satisfies $F(t)\in b-\Delta+\Delta$, allowing at most $C^2$ choices of $b$ and one $y$ per $b$. Hence $|\operatorname{im}F|\le 2BC^2$.

Substitute $y=L_u^{-1}t$. The conclusion is
$$
  |\operatorname{im}(\psi(2^\ell\,\cdot)-M)|\le G:=2BC^2,
  \qquad M=L_wL_u^{-1}.
$$
In particular $|\operatorname{im}[M,A]|\le G^2 B$ for any matrix $A$. Expand the difference using $D_A(2^\ell t)$ and the two errors of image size at most $G$.

For this special $M$ one can read off a nearby scalar by a single commutator. Choose $a$ maximizing $k\le N$ with $w-au\in2^k E$. If $k=N$, then $M=aI$. Otherwise write $w=au+2^k v$. The reductions of $u,v$ are independent by maximality. Then $M=aI+2^k M'$ with $M'=L_vL_u^{-1}$ reducing modulo two to multiplication by some $\theta\notin\mathbb F_2$. Take a matrix $A$ lifting the linear map $t\mapsto t^2$ of $\mathbb F_{2^d}$. The reduction of $[M',A]$ is $t\mapsto(\theta-\theta^2)t^2$, an invertible map. Both $M'$ and this commutator are invertible over $R$. Hence
$$
           |\operatorname{im}(M-aI)|=|\operatorname{im}[M,A]|\le G^2B.
$$
In either case $|\operatorname{im}(\psi(2^\ell\,\cdot)-aI)|\le G^3B$. Its log is $o(L)$ and $\ell/N\le r/L\to0$. In the function construction this means exactly $T M_{2^\ell}=M_a$. The right factor on the left is an invertible scalar, proving the ring identification.

## 9. Setwise invariance of a field in the concrete model

Here centrality is equivalent even to invariance of a scalar field **as a set** under all invertible rational changes of coordinates fixing each distinguished subspace. Partition every $\Omega_n$ into two equal halves. Restriction to the two halves and extension by zero split the function quotient as $W=X\oplus X$, after identifying halves by any bijections. Each distinguished predicate splits into two copies of its own restriction, by the characterization using representatives with values in stage submodules. A function on the union has negligible image exactly when its two restrictions do. Thus the invisible endomorphism ring is $M_2(B)$, with $B$ the invisible endomorphism ring on one half. The same decomposition works for any reduct of the ambient diagram.

For any invariant field and any element $a$ of it, conjugating by $1\pm e$ for a single off-diagonal block $e$ shows $eae$ belongs to the field. Its square is zero, so $eae=0$. The two off-diagonal matrix units first show $a$ is diagonal. Then $ea-ae$ is itself a square-zero member of the field and vanishes. Commutation with every such block forces $a$ to be central. Conversely all central fields are fixed pointwise. Thus for the full diagram the invariant fields in this concrete model are **exactly** the unital subfields of $\mathcal O/\mathfrak j$. This last step does not require the arbitrary changes of coordinates to have distinguished graphs.

These are written proofs, without a separate Lean replay or external peer review.
