# Exterior powers with two growing scales

**Written construction.** Seven binary readings can satisfy the signed Gaussian frame laws and exact independence in a rational rank geometry. The finite inputs here are modules over the rings $\mathbb Z/2^N\mathbb Z$, measured by composition length. The companion realization argument converts the limiting ranks into a family of actual rational subspaces. No approximation by finite rational vector spaces is asserted.

The crucial choice is
$$
                     N\longrightarrow\infty,\qquad N/\sqrt m\longrightarrow 0.
$$
For example use $N=n$, $m=2n^4$. The first limit makes multiplication by any fixed nonzero integer lose zero limiting rank. The second allows one to change a lift of a binary direction without changing any limiting cut. The reason is that a term in a tensor expansion that changes $N$ slots has coefficient divisible by $2^N$. Meanwhile the score is resolved on the scale $\sqrt m$.

## 1. Fourteen flags and two totals

Use $R=\mathbb Z/2^N\mathbb Z$, $V=R^3$, $E=\bigwedge_R V$, $M=E^{\otimes_R m}$, $d=8^m$. For $U\le M^a$ write
$$
 \ell(U)=\log_2 |U|,\qquad
 r(U)=\frac{\ell(U)}{Nd},\qquad
 e(U,U')=r(U)-r(U\cap U'),\qquad
 \rho(U,U')=e(U,U')+e(U',U).
$$
Length is additive on short exact sequences because each fibre of a surjection is a coset of its kernel. In particular $r(M^a)=a$. The same identities apply to submodules that need not be free.

Choose one vector lift $v_p\in V$ for each nonzero $p\in\mathbb F_2^3$ and one covector lift $w_u\in V^*$ for each nonzero $u\in(\mathbb F_2^3)^*$. The zero-one entries suffice. Define the following one-slot submodules of $E$,
$$
      L_p^+=v_p\wedge E,\qquad
      L_u^-=\bigwedge_R(\ker w_u).
$$
They are free direct summands of rank four. For a vector lift use any basis containing it, and for a covector lift use a basis dual to one containing the covector. Such bases exist by lifting binary bases, whose determinants remain units. In the first basis the summand is spanned by monomials containing the selected vector. In the second it is spanned by monomials omitting the dual direction.

For such a summand $L$ define $C_k(L)$ as the sum over subsets $J\subseteq\{1,\ldots,m\}$ of size $k$ of the tensor products with $L$ in positions $J$ and $E$ elsewhere. Use $M$ for $k\le 0$ and zero for $k>m$. In any basis adapted to $L$ this submodule is spanned by tensor monomials with at least $k$ selected positions. Hence $r(C_k(L))=\Pr(B_m\ge k)$ for $B_m\sim\mathrm{Bin}(m,1/2)$. Put
$$
       k_m(t)=\left\lceil\frac{m+t\sqrt m}{2}\right\rceil,\qquad
       P_p^t=C_{k_m(t)}(L_p^+),\qquad
       N_u^t=C_{k_m(t)}(L_u^-).
$$
Use $H_+^t,H_-^t$ for the upper cuts at $t$ of the intrinsic scores
$$
                     \pm(2j-3m)/\sqrt m
$$
on the summands of total exterior degree $j$. Each law is the sum of $3m$ independent fair signs divided by $\sqrt m$, with variance three. All singleton laws have variance one.

## 2. Exact finite statements

For any binary basis $p_1,p_2,p_3$ the three chosen vector lifts are already an $R$-basis. In the exterior monomial basis, uniform counting gives three independent fair inclusion bits in each slot, independently across slots. Thus the positive triple splits with independent scores $A_i=(2B_i-m)/\sqrt m$ and the two totals with scores $\pm\sum_i A_i$. In particular
$$
            \bigcap_i P_{p_i}^{t_i}\ \subseteq\ H_+^{\sum_i t_i}.
$$
Any three independent covectors give the same conclusion for the negative triple using the dual basis, with $H_-$ for the sum of the three omission scores. These statements hold without changing the chosen lifts.

If $u(p)=1$ then $w_u(v_p)$ is a unit. Consequently $V=Rv_p\oplus\ker w_u$ and $E=L_p^+\oplus L_u^-$. The corresponding two flags have opposite scores exactly. With inclusive thresholds a finite level at equality may be counted twice. Its mass is at most $\max_j\Pr(B_m=j)$ and tends to zero. Complementary upper and lower tests can instead be made half-open already at finite size.

To obtain a simultaneous splitting for both signs of one frame, keep the chosen vector lifts and temporarily use their actual dual basis for the negative flags. It reduces to the correct binary dual basis. In this adapted model all six scores are $A_i,-A_i$ and the total scores are $\pm\sum_i A_i$ on one and the same basis. The following estimate removes this temporary choice.

## 3. Why a lift is invisible in the limit

Two vector lifts of the same nonzero vector differ by an automorphism $g$ of $V$ congruent to the identity modulo two. Complete the two lifts with the same two remaining basis vectors. The analogous assertion for covectors uses the contragredient action $w\mapsto wg^{-1}$. Thus any two lifts of the same signed label are related on $E$ by $T=\bigwedge g=I+2D$ with $D$ an $R$-matrix. The inverse also has this form.

Write $C_k=C_k(L)$, $C'_k=C_k(TL)$. In the expansion of $T^{\otimes m}$ the term indexed by $j$ changed positions has coefficient $2^j$ and can reduce the number of selected positions by at most $j$. All terms with $j\ge N$ vanish. It follows that
$$
          C'_k\ \subseteq\ C_k+\sum_{j=1}^{N-1}2^j C_{k-j}
                 \ \subseteq\ C_{k-N+1}.
$$
In the summand having exactly $k-j$ selected positions, the first bound on the right allows only multiples of $2^j$ for $1\le j<N$. Thus for $b_m(s)=\Pr(B_m=s)$, using zero outside the support,
$$
   e(C'_k,C_k)\le\sum_{j=1}^{N-1}(1-j/N)b_m(k-j),\qquad
   \rho(C'_k,C_k)\le(N-1)\max_s b_m(s).
$$
The second inequality uses equal ranks. For $m=2n^4$ and $N=n$, put $h=n^4$. The bound $(2h+1)\binom{2h}h^2\le16^h$ follows by induction from $(h+1)\binom{2h+2}{h+1}=2(2h+1)\binom{2h}h$ and $(2h+3)(2h+1)\le4(h+1)^2$. Thus $n(n-1)\binom{2h}k\le2^{2h}$ for all $k$, as [checked in Lean](lean/TetraStereo/Combinatorics/SevenClosure.lean). For other scales the same $O(m^{-1/2})$ maximum mass estimate follows for odd $m$ by one more Bernoulli convolution. The bound tends to zero uniformly in the threshold, the label and the choice of lifts. Sums, intersections, images and inverse images under fixed matrices contract the rank distance in each input by the length identities. Therefore changing the lifts in any fixed finite expression also costs vanishing rank.

In particular the adapted six signed cuts in §2 give the original limiting classes. Their joint rectangular ranks and both total scores are exactly those of three independent standard Gaussians and their opposites by the multivariate central limit theorem. For cuts of linear combinations, approximate first by finite grids in a bounded box. The Gaussian tails outside the box vanish as the box grows, and the mass of a shrinking strip about any nonconstant linear level tends to zero. A constant score uses its literal constant cut. This argument applies after taking limits for each fixed grid, with no estimate required for an unbounded number of simultaneous replacements.

## 4. Labels and arbitrary weights

For $g_0\in\mathrm{GL}_3(\mathbb F_2)$ take any lift $g\in\mathrm{GL}_3(R)$. The change $(\bigwedge g)^{\otimes m}$ preserves length and both totals. It transports $P_p$ to a lift of $P_{g_0p}$ and $N_u$ to a lift of $N_{u g_0^{-1}}$. For example let $S,T$ exchange the first two and last two coordinate directions respectively. Let $X$ send $p$ to $p+q$ and fix $q,r$ for the coordinate basis $p,q,r$. The label of $XTXP_p$ is $p+q+r$, fixed by $T$. At each finite threshold the two transported steps $XTXP_p$ and $TXTXP_p$ are lifts of that same label and §3 applies directly.

Here is also a direct estimate for arbitrary fixed real weights $a_1,a_2,a_3$. In a lifted basis use the upper cuts of
$$
       \frac1{\sqrt m}\sum_{j=1}^m\sum_{i=1}^3
                  a_i(2\mathbf 1_{\{i\text{ present in slot }j\}}-1).
$$
Changing one slot changes the score by at most $2\sum_i |a_i|/\sqrt m$. The expansion in §3 compares two lifts of the same ordered binary basis. It maps the cut at $t$ into the original cut at $t-2(N-1)\sum_i |a_i|/\sqrt m$. The rank of the strip between them tends to zero uniformly in $t$ for a nonzero weight vector. Indeed the limiting normal distribution has positive variance and a continuous distribution function, so the distribution functions converge uniformly. For zero weights the cuts coincide exactly.

There is no dependence on which binary basis adapts a given nested chain, either. Order the weights nonincreasingly. A change between two ordered bases having identical spans of their prefixes at every strict weight drop is block upper triangular, with blocks indexed by the equal weights. Lift that change with the same zero pattern. It and its inverse replace each basis vector by a combination of vectors of at least its weight. Every surviving exterior monomial in a substituted monomial has at least the original weight, so the weighted cuts agree exactly for these compatible lifts. Changing the lifts to any other ones then costs vanishing rank by the strip estimate. Reordering axes and their weights together leaves the scores unchanged. This applies also to negative weights.

In a common adapted basis the weighted scores are linear combinations of the same three independent standardized inclusion counts. Their limiting covariance is the dot product of the coefficient lists in that basis. In particular the lists ordered on a common chain give the nested covariance in bit units. For two different chains of subspaces of the binary reading space, a common basis adapting both exists if the orders may differ. Choose successive complements on the grid of intersections of their two flags. Each chain then assigns its own coefficients to that basis, giving a joint Gaussian law with the corresponding dot product.
