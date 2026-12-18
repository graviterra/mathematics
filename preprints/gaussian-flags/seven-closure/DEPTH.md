# Choosing one depth for exact independence in every finite binary dimension

**Written extension.** The construction with exterior powers over $\mathbb Z/2^N\mathbb Z$ admits a single choice of depths $N=N(m)$ for every fixed finite number $d$ of binary coordinates. In the limiting rational linear structure every pair of rational matrix constructions on complementary binary blocks has product dimension. The same holds for smaller disjoint blocks. Both blocks may contain many independent coordinates.

A new issue arises once both blocks have dimension at least two. Finite-stage submodules on the two blocks need not be free summands. Treating their intersection in the tensor space as though they were free can give a wrong answer. We choose the depths so every fixed construction differs by negligible length from a direct summand in its own block.

This is a statement about binary linear partitions and their signed weighted chains, with linear changes of reading coordinates. It supplies no finite rational vector-space approximations, nonlinear partitions, unrestricted replication axiom or arithmetic comparison.

## 1. The finite modules and the rank scale

Write $R_N=\mathbb Z/2^N\mathbb Z$. Use
$$
 E_{d,m,N}=(\Lambda R_N^d)^{\otimes m},\qquad D_{d,m}=2^{dm},
 \qquad \ell(U)=\log_2|U|.
$$
Thus $E_{d,m,N}$ is free of rank $D_{d,m}$ and normalized dimension in any fixed arity is $\ell(U)/(ND_{d,m})$. For submodules use directed distance $\ell(U/(U\cap V))/(ND_{d,m})$ and its symmetrization. All lengths below are unnormalized unless stated. Sums, intersections, images and preimages under fixed linear maps contract directed distance in a varying input. For sums and intersections this follows by the isomorphism theorem, and for linear maps by passing to the corresponding quotient.

Use bit units. A path on the space of readings $\mathbb F_2^d$ is a signed weighted chain of subspaces. In an adapted ordered basis, the surviving readings at time $s$ are spanned by the basis vectors with loss times $t_i\ge s$. A path supported on a direct summand uses such a basis in that summand with zero times on the chosen complement. Choose integer lifts of the basis columns, forming a matrix of odd determinant. In the corresponding tensor exterior basis the score of the monomial indexed by subsets $I_1,\dots,I_m$ is
$$
 \frac{1}{\sqrt m}\sum_{j=1}^m\sum_{i=1}^d
            t_i(2\mathbf 1_{i\in I_j}-1).
$$
The upper cut is the span of monomials passing the threshold. These are free coordinate summands in that basis. In a fixed ambient basis they are column images of integer matrices selected independently of $N$ for fixed $m$. Restoring natural entropy units amounts to multiplying scores by $\sqrt{\log 2}$.

We will have $N\to\infty$ and $N/\sqrt m\to0$. Recall why the cuts are then independent of the adapted lift in the limit. Order the times decreasingly, including ties. The transition matrix between two adapted bases is block upper triangular modulo two. Keeping its upper blocks gives an invertible filtration-preserving substitution over $R_N$. Factor it out. The remaining matrix is the identity modulo two, as is its exterior action. In the $m$-fold tensor action every nonzero expansion term changes fewer than $N$ slots, since changing $N$ slots contributes a factor of $2^N$. The score changes by at most $2N\sum_i|t_i|/\sqrt m$. Both forward and reverse substitutions therefore preserve a cut up to the rank mass of a shrinking interval around its boundary. This mass tends to zero by the ordinary central limit theorem for independent uniform exterior bits, unless all times vanish, in which case the cut is scalar and invariant exactly.

Any two chains of binary subspaces admit a common adapted basis, obtained by splitting their intersections. Using a lift of this basis gives their limiting pair law by the multivariate central limit theorem. For paths on a common chain the covariance is the required dot product of the ordered loss times. Opposites and sums on compatible blocks are read in the same splitting. None of this reasoning depends on the later choice among the permitted depths.

## 2. A countable family of tests independent of the depth

First work in each block on its own. Take rational loss times and rational thresholds in bit units. Allow every integer lift of each binary basis, and all finite expressions using sums, intersections, rational matrix images and preimages. Over $R_N$ interpret a rational matrix $T=A/b$, with $A$ integral and $b$ a nonzero integer, by the relation $by=Ax$. We use this relation solely as a system of integer equations at the finite stages. It becomes the graph of the rational map in the limiting space.

For each fixed expression and $m$, the resulting submodule is described by a positive primitive formula, that is, a projection of the solutions to a finite homogeneous linear system
$$
 U_N=\{x:\ \exists y,\ M_m x+P_m y=0\pmod {2^N}\}.
$$
The integer matrices do not depend on $N$. Indeed membership in a cut is a column-image equation. Intersections concatenate equations, sums introduce variables for the summands, and images and preimages introduce the graph equations above. Each formula uses at most $rD_{d,m}$ scalar variables for a constant $r$ depending on the expression. The varying cut sizes cause no problem because each individual cut uses at most $D_{d,m}$ columns.

Set
$$
 K_N=\ker[M_m\ \ P_m]\pmod{2^N},\qquad
 J_N=\ker P_m\pmod{2^N}.
$$
The projection onto $x$ has image $U_N$ and kernel identified with $J_N$, hence $\ell(U_N)=\ell(K_N)-\ell(J_N)$. List both kernel tests for every expression in every finite binary dimension. This is a countable list of sequences of integer matrices indexed by $m$. Include the dimension of the block in each test. No bound uniform over the whole list is needed.

## 3. One dyadic depth works for the list

Fix $m$ and a matrix in dimension $d$, and let $K_N$ denote its kernel at depth $N$. Put $D=D_{d,m}$. For $N=2h$ define
$$
 \Delta_N(K)=2\ell(K_h)-\ell(K_N).
$$
By integer Smith normal form a single diagonal entry of 2-adic valuation $v$ contributes $\min(v,N)$ to the kernel length. Use $v=\infty$ for a free column. Thus $\ell(K_N)/(ND)$ is nonincreasing in $N$ and is bounded above by $r$, the variable bound for this test. Moreover
$$
 \frac{\Delta_N(K)}{ND}
       =\frac{\ell(K_h)}{hD}-\frac{\ell(K_N)}{ND}\ge0.
$$

For large $m$ consider consecutive powers of two from exponent $\lceil(\log_2m)/8\rceil$ through $\lfloor(\log_2m)/3\rfloor$. Write $L_m$ for their number, which tends to infinity. Sum the last display over these depths. The telescoping sum for any test is at most its $r$. At each candidate depth sum the normalized defects for the first $L_m$ tests, weighting test $j$ by $2^{-j}/(1+r_j)$. Choose a minimizing depth, breaking ties by the smaller depth. The sum of these weighted scores over the ladder is at most one. At the selected depth the score is at most $1/L_m$. Every fixed test therefore satisfies
$$
       \frac{\Delta_{N(m)}(K)}{N(m)D_{d,m}}\longrightarrow0.
$$
This finite choice works simultaneously for all tests. Any positive depths may be used for the finitely many initial $m$ with an empty or unsuitable ladder.

## 4. Kernel lifting controls torsion in a projected solution

Let $\operatorname{red}$ denote reduction from depth $N=2h$ to $h$. For a kernel test there is an exact identity
$$
 \ell(K_h)-\ell(\operatorname{red}K_N)=\Delta_N(K).
$$
In fact the kernel of reduction on $K_N$ consists precisely of $2^h$ times the lifts of elements of $K_h$, a copy of $K_h$. Projection commutes with reduction, so
$$
 0\le\ell(U_h)-\ell(\operatorname{red}U_N)\le\Delta_N(K).
$$
Using the projected length formula twice gives
$$
 \ell(U_N)-2\ell(\operatorname{red}U_N)
 \le -\Delta_N(K)+\Delta_N(J)+2\Delta_N(K)
 =\Delta_N(K)+\Delta_N(J). \tag{1}
$$

In suitable free ambient coordinates the Smith summands of $U_N$ are $2^{N-\lambda_i}R_N$, $0\le\lambda_i\le N$. In the reduced ambient module their lengths are $(\lambda_i-h)_+$. Thus the left side of (1) equals
$$
                \sum_i\min(\lambda_i,N-\lambda_i).
$$
Round each summand to zero or to the whole coordinate, whichever is closer in length. The result is a free direct summand $U_N'$ whose unnormalized symmetric rank distance from $U_N$ is exactly this sum. By Section 3 the normalized distance tends to zero for every fixed formula. It is important here to reduce *inside the ambient module*. The abstract quotient $U_N/2^h U_N$ need not have the same length as the image of reduction.

## 5. Complementary blocks

Fix a binary direct sum decomposition $A\oplus B\oplus C$ in dimension $d$. The two tested supports are $A,B$, each using the complementary coordinates in the other two blocks. The unused block $C$ may be zero. Choose a concatenated lift of a binary basis aligned with the decomposition. The exterior basis and permutation of tensor factors give
$$
 E_{d,m,N}\ \simeq\ E_{a,m,N}\otimes E_{b,m,N}\otimes E_{c,m,N},
 \qquad (a,b,c)=(\dim A,\dim B,\dim C).
$$
Use compatible lifts for every path in the two fixed expressions. Inside each active block any adapted basis lift can be used, while the other factors remain fixed. The lift estimate from Section 1 permits these replacements simultaneously for the finitely many inputs. Only agreement in limiting rank is needed. Paths in one block now act on its own factor tensored with all unused factors. This form persists through the whole construction, since tensoring with a finite free module amounts to taking copies of each equation and its witnesses. This includes the denominator graph relations.

Let the resulting submodules in the active factors be $U_N\subseteq E_{a,m,N}^I$ and $V_N\subseteq E_{b,m,N}^J$. The box product is the intersection of the two lifted column and row constraints in arity $I\times J$. Replace $U_N,V_N$ by their direct summands from Section 4. The normalized symmetric rank cost is at most $|J|$ times the first normalized error plus $|I|$ times the second, because all other factors are free and intersection contracts distance in each input. For direct summands, distribute the tensor product of their two direct sum decompositions. The intersection is exactly
$$
                U_N'\otimes V_N'\otimes E_{c,m,N}.
$$
Its normalized length is the product of the two individual normalized lengths. Passing to the limit gives (A2) for the chosen rational expressions. The same proof handles any finite family of pairwise disjoint blocks by using all their coordinate summands together.

For arbitrary real times and thresholds, approximate each cut by rational data in its own fixed adapted basis. If the score vector is nonzero, the limiting symmetric rank discrepancy tends to zero by Gaussian continuity, using the shared basis to compute the two cuts. For the zero score vector the cut is scalar. The finite operations and the box product are continuous, so the exact identity extends to all real inputs. This step needs no uncountable selection of depths.

## 6. Genuine rational subspaces and a genuine relabelling action

Here are details specifying the realization used above. Fix $d$ and abbreviate the chosen finite modules by $E_m$, their free ranks by $D_m$, and their lengths by $s_m=N(m)D_m$. One can also take a fixed finite direct sum of these modules, using its full length for normalization. Fix a free ultrafilter on the positive integers. Let $\Omega_m=E_m^{N(m)}$ and take the additive group of sequences of **arbitrary functions** $\Omega_m\to E_m$ modulo sequences with $\log_2|\operatorname{im} f_m|/s_m$ tending to zero along the ultrafilter. The latter form a subgroup by the image-count bound for sums. Denote the quotient by $W$. In every fixed arity the same description holds for tuples of functions, since the image size of a tuple lies between the largest individual image size and the product of the individual sizes.

For an integer $k\ne0$, multiplication by $k$ on $E_m^I$ has kernel and cokernel of log size at most $|I|D_m v_2(k)$. This is negligible. Multiplication by $k$ on $W$ is injective by bounding the image size of $f_m$ by the image size of $kf_m$ times the kernel size. It is surjective by correcting values by one representative per cokernel class, then lifting pointwise. Consequently $W$ is a rational vector space.

For a sequence of submodules $U_m\subseteq E_m^I$, distinguish the classes with a representative landing in $U_m$ at every stage. Equivalently the image modulo $U_m$ has negligible normalized log size. Indeed select one representative for each attained coset and subtract it pointwise. Each such distinguished group is a rational subspace since $|U_m/kU_m|=|U_m[k]|$ is bounded by the same ambient kernel size. It is essential that the representative functions can be corrected pointwise without any linearity restriction.

Inclusion of distinguished subspaces is equivalent to vanishing directed rank distance. Sufficiency follows by counting the image modulo the larger submodule. For necessity, $\Omega_m$ has at least $|E_m^I|$ elements eventually in each fixed arity. Functions onto $U_m$ therefore witness its entire quotient size modulo the other submodule. Sums and images commute with this realization by pointwise lifts. Intersections do so by counting the image modulo an intersection inside the product of the two quotient images. Preimages follow by the same quotient criterion. The graph of $by=Ax$ gives the actual rational map, so the integer formulas used in Section 2 compute the desired limiting constructions. In particular no assertion that $b$ is a unit in $R_N$ is needed.

Relative dimension is the ultralimit of the normalized directed lengths. The length identities imply the finite dimension axioms by the isomorphism theorem, and the inclusion test gives strictness. The metric quotient is complete. Indeed from a Cauchy sequence choose a subsequence with consecutive distances below $2^{-j}$ at step $j$. At stage $m$ use the last representative in its longest initial segment of length at most $m$ for which the corresponding consecutive finite distances are below $2^{-j}$. Each fixed segment passes on an ultrafilter-large set. The triangle inequality then bounds the distance to the $j$th subsequence member in the limit by the tail of the geometric series. Monotone sequences are Cauchy by the length formula and inclusion is closed. This yields the monotone rank limits required in [the finite linear structure definition, §2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4). Infinite lattice operations here are internal to the distinguished subspaces. Restriction to the rank closure of the generated constructions preserves these properties.

For an actual group action on the ambient space, use one regular direct sum indexed by $G=\mathrm{GL}_d(\mathbb F_2)$, with the cuts of $g^{-1}x$ in summand $g$ for a path $x$. Permuting summands by left multiplication implements the exact group law. The normalized rank of each fixed expression has the same limit in every summand. Indeed one integral lift of $g^{-1}$ of odd determinant acts by a single invertible exterior tensor map on the whole expression, and its images of all input cuts agree with the desired relabelled cuts up to vanishing rank by Section 1. Fixed matrix equations commute with this change of basis. Thus averaging the componentwise box identities gives the product of the averaged ranks. An arbitrary direct mixture without this rank agreement would need a separate argument. Affine translations act trivially on these linear partitions.

The limiting algebra is a rational vector-space model with a specified dimension function. Its finite approximants are modules over rings of growing depth. The construction does not identify normalized module length with rank over a finite-dimensional rational vector space.
