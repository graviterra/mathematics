# One additional subspace distinguishes the hidden transformations

**Graviterra** · Gaussian flags and quantitative reconstruction

The [rank calculation](README.md) shows that a whole field of operators acts as invisible scalars on the designated Gaussian cuts. Here is a converse with an explicit additional measurement. We keep exactly the same ambient space $W$ of the seven-reading construction.

For the original shear $U$, let the unknown operator be $F(U)$ for a nonzero $F\in\mathbb Q(t)$. We are allowed to specify **one** distinguished subspace $S$ and observe its image as a subspace. This is more information than its numerical rank alone.

**Reconstruction theorem.** There is a fixed $S$ of normalized rank $1/2$ such that for every pair of nonzero rational functions $F,G$,
$$
 \boxed{\quad
 \rho\big(F(U)S,G(U)S\big)=
 \begin{cases}
 0 & F/G\in\mathbb Q^\times,\\
 1 & \text{otherwise}.
 \end{cases}\quad}                                                 \tag{1}
$$
In the second case the two images are complementary. Thus the separation is maximal. Every prescribed limiting score cut, and every subspace generated from those cuts by the permitted operations and rank limits, has the **same** image under all these transformations. One additional subspace is both necessary and sufficient for this identification problem.

The same $S$ works simultaneously over the [larger field](README.md#6-simultaneous-extension-to-many-independent-scalars) with continuum many variables, with the constant field $\mathbb Q_2$ in place of $\mathbb Q$. This is an identification theorem for that family of operators. No claim about arbitrary linear transformations follows.

## 1. Why cubing works

Split the 168 identical module summands into two groups of 84. Call their limits $W_0,W_1$. Each has rank $1/2$. Every block shear used to define the field acts in the same way on the two groups. Pair their summands in any fixed order.

Use the integral basis $v,f,r$ of the [original construction](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/MOTION.md). Define $D(v)=v$, $D(f)=3f$, $D(r)=r$. Since three is odd, $D$ is invertible at every finite stage. The shear $h(v)=v+2f$ obeys
$$
                         D h D^{-1}=h^3 .
$$
On paired summands apply $(\bigwedge^*D)^{\otimes m}$ to get an isomorphism $T:W_0\to W_1$. Write $U_i$ for the restriction to $W_i$. Then $T U_0=U_1^3 T$. Take as probe the graph inside the original space,
$$
           S=\{(w,Tw):w\in W_0\}\ \subseteq\ W_0\oplus W_1=W .
$$
It is distinguished because it is the limit of the stage graphs. The pointwise graph condition survives the function quotient, and the first projection is an isomorphism to $W_0$.

The [polynomial invertibility proof](README.md#4-why-the-limit-has-a-larger-field-of-scalars) works on either half, so all nonzero rational functions of $U_i$ are bijective. Let $\sigma F(t)=F(t^3)$. Intertwining extends to rational functions and gives
$$
 \begin{aligned}
 F(U)S
   &=\operatorname{graph}\big(F(U_1) T F(U_0)^{-1}\big)\\
   &=\operatorname{graph}\big((F/\sigma F)(U_1)T\big).
 \end{aligned}                                                     \tag{2}
$$
Two such graph maps have an invertible difference unless $F/\sigma F=G/\sigma G$. Equality means that $H=F/G$ satisfies $H(t)=H(t^3)$. A nonconstant rational function has positive degree, which triples under this substitution. Thus the fixed functions are precisely the constants.

An invertible difference makes the graphs complementary. Their intersection is zero by injectivity of the difference. To decompose a general pair into a sum of two graph vectors, prescribe the sum of the first coordinates and solve the resulting equation for the first of them using surjectivity of the difference. This proves (1).

For the larger field $T$ intertwines each variable with its cube, because the same $D$ is used in every slot. The substitution cubes all variables and fixes the coefficient field. Each expression uses only finitely many variables. If it depends on one, regard it as a rational function in that variable over the field of the rest. Substitution in the other variables is injective and preserves coprimality of the reduced numerator and denominator by Bézout's identity. Cubing the chosen variable preserves coprimality for the same reason and triples degree. This proves the extension.

## 2. What the extra observation buys

* Every nonzero field element acts trivially on the prescribed subspaces. For $S$, even the two possibilities $I$ and $U$ give complementary images. It follows by the triangle inequality that $S$ has distance at least $1/2$ from every generated subspace. Zero attains equality, which proves that the additional observation lies strictly outside the rank closure of the original tests.
* If an observed subspace has distance less than $1/2$ from the true image, there is at most one consistent projective class within this error radius. The strict threshold is sharp for arbitrary corruptions since zero is at distance $1/2$ from all images. Even if the corrupted subspace must have rank $1/2$, take rank-$1/4$ pieces of two complementary images and add them. Such pieces exist by restricting their graph domains to 42 summands.
* A numerical comparison to a proposed answer $G$ can test the rank of the intersection with $G(U)S$. This rank is $1/2$ for the correct class and zero for any other class. The rank of the image alone is always $1/2$. Formula (1) is an injectivity and stability result, without an efficiency claim for decoding unrestricted rational functions.

## 3. A finite rate for distinguishing repeated shears

At finite depth $N$, write $U_N=U_{N,m}$ and let $S_N$ be the graph already specified, with the same 84 pairs. Use the symmetric subspace distance normalized by the full ambient length. For integers $a\ne b$ define
$$
 v=v_2(a-b),\qquad c=\min(N,2+v).
$$
With $F_m(j)$ as in [the finite distance formula](README.md#2-exact-finite-distance), we have
$$
 \boxed{\quad
 \rho_N(U_N^a S_N,U_N^b S_N)
  =1-\frac cN-\frac1N\sum_{j=1}^{N-c}F_m(j).\quad}                 \tag{3}
$$
In particular the answer is uniform in the exponents, even if they depend on the depth.

**Proof.** At finite depth the graph corresponding to power $a$ is the graph of $U_{1,N}^{-2a}T_N$. For two equal-domain graphs, the intersection is a copy of the kernel of the difference of their maps. The factor two in the symmetric distance cancels the normalization by both halves. The resulting rank is the image length of $U_N^{2(a-b)}-I$ divided by the ambient length. In one shear plane the off-diagonal entry of this power is $4(a-b)$. The same triangular change of variables as in Section 2 of the rank calculation, using this entry in place of two, gives the homogeneous operator $4(a-b)L$. The diagonal entry indexed by an integer $i$ loses $\min(N,c+v_2(i))$ bits, with loss $N$ at zero. Averaging gives (3). ∎

There is a matching bound for **every** single probe, including one chosen separately at each depth. For any stage submodule $A$ of the ambient module $M'$ put $k=\min(N,1+v)$. Then
$$
 \rho_N(U_N^a A,U_N^b A)\ \le\ 1-\frac{k}{N}.                      \tag{4}
$$
Indeed $U_N^{a-b}-I=2^k C$ for a stage endomorphism $C$. The part of $U_N^{a-b}A$ outside $A$ is measured by the image of $2^k C:A\to M'/A$. Its log cardinality is at most each of $\ell(2^k A)$ and $\ell(2^k(M'/A))$, where $\ell$ is the base-two log cardinality. Every finite module $B$ over the stage ring satisfies
$$
                 \ell(2^k B)\le(1-k/N)\ell(B)
$$
since the successive layer sizes in bits $\ell(2^jB/2^{j+1}B)$ are nonincreasing under the surjections induced by multiplication by two. The two lengths $\ell(A)$ and $\ell(M'/A)$ sum to $\ell(M')$. Doubling the smaller bound and normalizing proves (4).

Since $\sum_{j=1}^{N-c}F_m(j)\le1+N w_m(0)$ by the bound in Section 3 of the rank calculation, the graph is within $2/N+w_m(0)$ of the best possible separation for every pair simultaneously. For $m=2N^4$ and $a-b$ fixed and nonzero, (3) becomes
$$
 \rho_N(U_N^a S_N,U_N^b S_N)
       =1-\frac{3+v_2(a-b)}{N}+O_{a-b}(N^{-2}).
$$

### How many powers can one observation distinguish?

Fix $0<\delta<1$ and $m=2N^4$. Let $C_N(\delta)$ be the largest number of integer exponents for which a single submodule can have images at pairwise symmetric distance at least $\delta$. Then
$$
             \boxed{\log_2 C_N(\delta)=N(1-\delta)+O(1).}            \tag{5}
$$
More precisely, for all sufficiently large $N$, with $u=\lfloor N(1-\delta)\rfloor$,
$$
                2^{\max(0,u-3)}\le C_N(\delta)\le2^u .
$$
For the upper bound, (4) requires any two exponents to differ modulo $2^u$. For the lower bound take the first $2^{u-3}$ nonnegative exponents when $u\ge4$ and use the same graph $S_N$. Every difference has valuation at most $u-4$. Equation (3) gives distance at least $1-(u-1)/N-w_m(0)\ge\delta$ once $w_m(0)\le1/N$. For smaller $u$ one exponent suffices.

Thus at fixed positive resolution the observable number of powers grows exponentially with the ring depth using one extra subspace. In contrast the designated weighted cuts have vanishing displacement uniformly over the powers, by the strip bound for arbitrary lifts of the same binary transformation.

## 4. Finite check and scope

I checked (3) directly in 972 finite cases. For $N=1,\ldots,9$, $m=1,\ldots,6$, $v=0,\ldots,N$, $a\in\{-5,0,7\}$ and $b=a+3\cdot2^v$, I formed the two graph maps **before** using the cubing relation. On a component with $s$ active planes the map for exponent $a$ was
$$
     H_a^{\otimes s}\begin{pmatrix}1&0\\0&3\end{pmatrix}^{\otimes s}
                  H_{-a}^{\otimes s},\qquad
     H_a=\begin{pmatrix}1&0\\2a&1\end{pmatrix}.
$$
Inactive lines contribute the same invertible factor to both graph maps, which leaves the difference rank unchanged. I computed the image length of the difference by [odd-pivot elimination](README.md#7-evidence-and-scope), with multiplicities $\binom ms2^s4^{m-s}$. Every result agreed exactly with (3) and satisfied (4). This is a finite check of the graph examples. The universal bound in (4) relies on its proof.

This is a written mathematical proof in the specific seven-reading construction, with the large ambient family of stagewise subspaces. It does not add an observable to the original rules automatically. The observation is explicitly enlarged to include the graph. There is no kernel replay or external expert review of these deductions.
