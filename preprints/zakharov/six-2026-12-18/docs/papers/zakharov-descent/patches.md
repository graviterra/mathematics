# Gluing rational heights on arbitrary comparison supports

[Descent](README.md) · [Shared readings on simplices](frames.md) · [Changing prescribed witnesses](quotient.md)

This result uses two free coordinates. **There are no marked centers.** The means can be unoccupied, a support can have many different means and the number of directions can be arbitrary. It gives a sufficient condition on the overlaps of an admissible algebraic array. The relations to check arise only on supports where the first extra rational row still permits a comparison.

## Data for the test

Write $P$ for the rational projection including the constant row, $Y$ for the two height rows over $K=\overline{\mathbb Q}$. Use the inclusion-maximal label sets $J$ admitting a projected comparison on two or more sites. Each contains every label of each of its sites, by splitting positive weights. Call a site shared if it occurs in at least two such sets. Initially assume the shared sites in each $J$ are affinely independent in projection.

On each $J$ subtract an affine function of the projection from the heights so a reference label at each shared site has height zero. Use the same reference label at a given site. Thus the normalized heights $Y^J$ agree on overlaps, with values $D_a$ at shared labels $a$.

Each $J$ is active, so at least one extra rational row is required and the deficiency is at most one. Make these choices.

* In deficiency zero, choose a basis $u_1,u_2$ of the dual height plane giving rational rows after affine corrections in $P$. This is possible even if the height contribution has rank one, by taking the second covector to give zero modulo $P$.
* In deficiency one, choose a nonzero covector $\ell_J$ giving the extra rational row $r_J=\ell_J Y^J+f_J P$. Here $f_J$ may have algebraic entries. The height contribution has rank two.

In either case the affine corrections can be taken zero on the shared sites. Indeed they already take rational values there by evaluation at the zero reference labels. Subtract their rational affine interpolants.

For each shared site $v$ with at least two labels, require a two-dimensional **rational vector space** $W_v$ of covectors with a $K$-independent basis, containing every chosen covector on its incident $J$ and taking rational values on each $D_a$ at $v$. At a site with at least three labels this space, if it exists, is unique since the differences span the height plane. At a pair one may choose any such space. Shared singletons have zero height and need no space.

## Only the remaining comparisons impose equations

For a deficiency-one $J$ let $R_J$ be its shared labels. For each $I\subseteq J$ of at least two labels still admitting a positive and signed comparison on $(P,r_J)$, form
$$
D_I^*=\ker_{\mathbb Q}((P,r_J)|_I),\qquad
Z_I=\{d\in D_I^*:Y^Jd=0\}.
$$
Extend vectors by zero. Use **all** such subsets, including those at just one site. Put
$$
N_J=\left(\sum_I Z_I\right)\cap\mathbb Q^{R_J}.
$$
Taking the intersection after summing accounts for cancellations through private labels.

**Theorem.** With the choices above, assume that for every deficiency-one $J$, every $d\in N_J$, and each distinct space $W$ at its shared sites,
$$
\sum_{a\in R_J:\ W_{v(a)}=W}d_aD_a=0. \tag{1}
$$
Then there is a rational hollow lift with the same projection and populations.

For each such $d$ the sum over *all* sites already vanishes. Thus (1) is automatic if only one space occurs on $J$, or if $N_J=0$. The spaces can vary from support to support. More generally one need only check a basis of $N_J$.

### Proof

Take the finite rational span $E$ of all the chosen spaces and covectors. Use a variable rational linear map
$$
\Phi:E\longrightarrow(\mathbb Q^2)^*
$$
keeping all indicated bases independent and all chosen single covectors nonzero. These are open conditions witnessed over $K$ by inclusion. At every shared site with a chosen basis $u_1,u_2$ of $W_v$ prescribe heights by
$$
\Phi(u_i)Y'_a=u_iD_a,\qquad i=1,2 .
$$
The solutions are rational functions of the parameters with rational coefficients. The identity holds for every $u\in W_v$. Shared singletons still receive zero. For fixed $W$ this prescription is one common invertible linear transformation of all its heights over $K$. In particular (1) implies $Y'd=0$ for every $d\in N_J$.

On a deficiency-zero set $J$ use its two rational rows as readings in the transformed basis. This agrees at every shared label, since the corrections vanish there. It preserves the row space over $K$ on every subset, being an invertible change of heights and an affine correction.

On a deficiency-one set $J$ prescribe the first reading $\Phi(\ell_J)Y'=r_J$. Choose a fixed rational complementary covector $c_J$ independent of $\ell_J$ over $K$, requiring it to stay independent of $\Phi(\ell_J)$. It remains to assign the scalar row $t=c_JY'$. Its shared entries are prescribed. Require
$$
t\left(\sum_I Z_I\right)=0 .
$$
These are constant rational linear equations for the private entries, with rational functions as right hand sides. They are consistent because the prescribed functional on the shared labels kills $N_J$. Indeed it extends first to the sum of the shared coordinate space and $\sum_I Z_I$ by setting it zero on the latter, then to the whole label space. Gaussian elimination gives a parametrization over the rational function field, with free parameters.

For every tested $I$, $Z_I$ has rational codimension one in $D_I^*$. To see this, admissibility forces a rational row $b$ in the original evaluation space on $I$ outside the rational span of $(P,r_J)|_I$. Only one further row dimension is available, so $(P,r_J,b)|_I$ spans that evaluation space over $K$. Hence $Z_I$ is exactly the kernel of $b$ on $D_I^*$. Choose one $d_I\in D_I^*\setminus Z_I$ and impose $t d_I\ne0$. These inequalities hold simultaneously at the original inclusion $\Phi$ and the original complementary readings $c_J Y^J$, since $\ell_J$ kills the nonzero vector $Y^Jd_I$. The choice of primary correction does not affect this assertion.

All denominators and required nonvanishings can therefore be kept nonzero at one rational specialization, by clearing denominators and using infinitude of $\mathbb Q$. Now $t$ on each $D_I^*$ is a nonzero multiple of $b$, so the new rows recover $b$ modulo $(P,r_J)$ and exclude every comparison on $I$. Comparisons already excluded by $(P,r_J)$ stay excluded. Invert the two new readings on $J$ to get the stipulated common heights.

Every mixed test belongs to a maximal $J$. A single-site test either lies in one of them or is handled independently by a subset of a square. This proves the theorem. $\square$

### Dependent shared sites

The same proof works if, after possibly different affine corrections to $Y$ on each $J$, the resulting shared values $D_a$ agree, all chosen rational readings agree there with their covectors applied to $D_a$, and every shared site with some nonzero $D_a$ has a space $W_v$ as specified above. Include such singletons in (1) as well. These are the precise uses of affine independence. For instance if the original reference heights are affine on the shared sites of each $J$, subtract that affine function. At the zero references each reading correction is again rational. A rational affine interpolant exists in this dependent case because rational linear equations consistent over $K$ are consistent over $\mathbb Q$.

### Scope

One could require the analogue of (1) on the entire kernel of $(P,Y^J)$ on shared labels. The smaller test can discard relations between different levels of a primary reading. It still includes every relation obtained by canceling private entries between surviving supports.

The hypotheses are sufficient. A general algebraic array can have shared pairs carrying incompatible prescribed covectors. For example a gap $(1,0)$ permits arbitrarily many rationally independent covectors $(1,c)$ evaluating to one. Also a nonzero term in (1) could cancel only against a different space. The theorem gives no contradiction in those cases.

## When extra equations are unavoidable in this construction

Condition (1) is **equivalent** to the compatibility equations holding identically for unrestricted generic $\Phi$ in this construction. Its failure gives explicit equations for more special choices of $\Phi$. This equivalence refers to the fixed spaces and the chosen surviving kernels, not to the existence of rational lifts in general.

Indeed fix $J,d$ and write $\ell=\ell_J$. Every relevant $W$ contains $\ell$. Take a basis $\ell,u_W$ at each, and let $V_W$ be the vector on the left of (1). Write
$$
L_W=\ell V_W,\qquad B_W=u_W V_W .
$$
These numbers are rational. The primary sum $\sum_W L_W$ is zero. In a basis with $\Phi(\ell)=(1,0)$ write $\Phi(u_W)=(s_W,t_W)$. The entire remaining compatibility equation is
$$
\sum_W\frac{B_W-s_W L_W}{t_W}=0. \tag{2}
$$
In fact these are the second coordinates of the reconstructed partial sums. A change of basis in the target does not affect vanishing of the total vector.

To test an identity, extend $\ell$ to a rational basis of $E$ and vary both entries of the images of the other basis elements freely. Each $t_W$ is a nonzero linear form in the second entries. No two are proportional, because the lines generated by $u_W$ modulo $\mathbb Q\ell$ are distinct. Multiply (2) by all denominators and set one $t_W=0$ in the resulting polynomial identity. All other denominators remain nonzero polynomials on that hyperplane. Thus $B_W-s_W L_W$ vanishes identically there. It uses only first entries, and $s_W$ is nonconstant. Hence $L_W=B_W=0$, giving $V_W=0$. This proves necessity. Sufficiency was proved above.

In particular, if just two spaces contribute nonzero vectors for this $d$, their original partial sums are opposite. When $L_W=0$ for both, the only required constraint in (2) is the proportionality of the two denominators with a prescribed rational ratio. Concretely, with the two spaces indexed by $1,2$, this amounts to
$$
\det\big(\Phi(\ell),\Phi(B_1u_2+B_2u_1)\big)=0 .
$$
The [equal-gap constraints](frames.md#the-only-directions-that-need-constraints) have precisely this form. When $L_W\ne0$, the numerators record an additional dependence on the first entries. A rational choice satisfying the remaining equations still has to pass the nonvanishing tests. The proof by free specialization alone no longer suffices.

### A further sufficient condition

Suppose every nonzero obstruction on a chosen basis of the $N_J$ has exactly two nonzero partial sums and both have zero primary reading. If at most three distinct directions $K\ell_J$ occur among these obstructions, **rational descent still follows**. The total number of directions in the array is unrestricted.

For each offending pair form $h=B_1u_2+B_2u_1$ as above. In the original dual height plane $h\in K\ell_J$, by (2) at inclusion. Choose a common invertible change of coordinates making the at most three offending directions rational. Require both $\Phi(h)$ and $\Phi(\ell_J)$ to lie in that same specified rational line for each pair. These are rational linear constraints, satisfied over $K$ by the transformed inclusion. They imply (2) wherever the chosen bases stay independent. On this linear space run the specialization proof above. The transformed inclusion is a witness for the nonvanishings, using the inverse change on the original heights and choosing complementary covectors transverse at this witness. Thus the private extensions and the required rational specialization exist. With more directions the same argument works if they can all be made rational by a common change of coordinates.
