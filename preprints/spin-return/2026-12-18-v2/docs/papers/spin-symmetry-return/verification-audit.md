# Verification supplement · When the spin returns

The [second edition](README.md) includes six Python replays with recorded outputs. The checks below target alternative explanations for the eight-site results. The finite calculations are separate from the general Lean proofs.

To reproduce the Pauli reconstruction, transverse sweeps and opening-rate checks with SymPy, run the following command from the repository or package root.

```sh
python3 -B validation/check_spin_crosscuts.py
```

## Could a spin sector be missing?

We reconstructed the exchange matrices on all 256 tensor-product states using Pauli matrices. Put $D_{ij}=\boldsymbol\sigma_i\cdot\boldsymbol\sigma_j$, $X=8E$, $A=2t$, $B=2k$. Then

$$
8H=2\sum_{i\bmod 8}D_{i,i+1}+4(D_{02}+D_{06})+A D_{35}+B D_{26}.
$$

The $y$ term can be formed over the integers by subtracting the product of the two real matrices $i\sigma_y$. For the reflection $R$ and total spin square $C=(\sum_i\boldsymbol\sigma_i)^2/4$, restrict to the 70 states with zero magnetization. Every integer-spin multiplet contributes one such state. Use the rational projectors

$$
P_{s,p}=\frac{I+pR}{2}
\prod_{0\le r\le4,\ r\ne s}
\frac{C-r(r+1)I}{s(s+1)-r(r+1)}.
$$

The projectors satisfy $P^2=P$, $CP=s(s+1)P$, $RP=pP$ and sum to the identity. For independent columns $L$ spanning each nonempty image, the characteristic polynomial of $(L^\mathsf{T}L)^{-1}L^\mathsf{T}(8H)L$ agreed coefficient by coefficient with the highest-weight calculation. This route avoids both raising-operator kernels and division of adjacent magnetization polynomials.

| Sector | $0^-$ | $0^+$ | $1^-$ | $1^+$ | $2^-$ | $2^+$ | $3^-$ | $3^+$ | $4^+$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Multiplets | 7 | 7 | 13 | 15 | 9 | 11 | 3 | 4 | 1 |
| Degree in either coupling after shift | 3 | 2 | 5 | 4 | 3 | 2 | 1 | 0 | 0 |

Weighting the first row by $2s+1$ recovers 256. Before shifting, each coupling degree equals the first row and can reach 15. Six samples per axis would be insufficient. Substituting $X+A+B$ for $X$ in the determinant replaces each coupling matrix by $I-D_{ij}=2(I-\mathrm{Swap}_{ij})$. Their restricted ranks equal the second row. Choosing more columns from either matrix than its rank annihilates a determinant term. This proves the separate degree bounds needed for the cycle reconstruction on $\{1,\ldots,6\}^2$. The 324 comparisons are polynomial equalities in $X$.

## Could isolated contacts evade a sweep?

On each reported cut the within-sector discriminants have no zero, and every intersector resultant zero is simple, interior and isolated from the others. Near a collision the monic sector polynomials factor into simple real branches. The resultant is a signed product of cross-sector root differences. A simple zero forces exactly one difference to change sign transversely. A tangency or simultaneous second collision would invalidate this sampling argument.

At $k=1$ the first three sector minima, rounded after rational root isolation, resolve the hidden exchange directly.

| $t$ | $1^+$ | $0^-$ | $0^+$ |
|---:|---:|---:|---:|
| 1.30 | −3.62308001 | −3.59475846 | −3.59383837 |
| 1.31 | −3.62647545 | −3.59426465 | −3.59880520 |

For an additional test, reverse the roles of the couplings. In each polynomial from `highest_weight_polynomials()` substitute $A=2t$ and then rename $B$ to $A$. Repeat discriminant and pairwise resultant isolation over $1\le A\le2$, now with $A=2k$, and compare all sector minima on every intervening cell. The same simplicity and separation checks pass.

| Fixed $t$ | All intersector collisions | Ground sector as $k$ increases | Lowest singlet | Isolating interval for $2k$ at the singlet switch |
|---:|---:|---|---|---|
| 1 | 38 | $0^-$ | $0^-$ | None |
| 3/2 | 25 | $1^+$ | $0^-\to0^+$ | $[554487/476449,721285/619772]$ |
| 2 | 33 | $0^-\to0^+$ | $0^-\to0^+$ | $[1201332/1010209,177469/149235]$ |

Thus the switch at $k\approx0.58189544$ lies above the ground level on the middle cut. At $k\approx0.59459577$ on the last cut it changes the ground symmetry itself. These cuts alone do not establish how the crossing curves connect.

To reuse the original sweep routines unchanged, set $Q(X,A)=P(X,2t,A/2)$ for each sector. The routine `events` now uses $A=4k\in[2,4]$. For consecutive isolators $(l_i,h_i)$, evaluate `minima` at `sample`$(h_i,l_{i+1})$, including boundary values $h_0=2$ and $l_{\mathrm{last}}=4$. Divide the event endpoints by two to compare with the intervals for $2k$ above. This second calculation gave identical event counts and label changes.

## Which side of each five-state point contains the middle branch?

The two integer centers in `check_spin_symmetry_triple.py` define unit cubes in $u=10^{10}(X,A,B)-\mathrm{center}$. For the three translated sector equations $F$, let $J=DF(0)$. The replay verifies that the map $u\mapsto u-J^{-1}F(u)$ moves the origin by at most $1/2$ in sup norm and has Lipschitz constant at most $1/4$. A separate evaluation of the same bounds gave origin displacements below 0.455 and 0.364 respectively and Lipschitz bounds below $2.1\times10^{-8}$ in both cubes. Each cube therefore contains one common zero. Positivity of every positive-degree coefficient in $v$ of $(-1)^{\deg_X P}P(X-v,A,B)$ excludes lower roots at this zero. Occupied constants vanish and the linear coefficients establish simplicity. All unoccupied constants are strictly positive.

Order the three branches $L,M,R$ by decreasing $t$-slope $a_i=\partial_t E_i$ and set $b_i=\partial_k E_i$. The Jacobian at the zero, divided by its positive first entry in each row, has rows $(1,-4a_i,-4b_i)$. Write $\Delta$ for its determinant. Along the outer equality $E_L=E_R$, differentiation gives

$$
\frac{d}{dk}(E_M-E_L)=\frac{\Delta}{16(a_L-a_R)}.
$$

The determinant sign is stable throughout each cube by the contraction bound. The slope order follows from bounded two-row minors. Approximate values below provide a sign and normalization check.

| Center | $L,M,R$ | $a_L,a_M,a_R$ | $\Delta$ | Middle gap derivative |
|---|---|---|---:|---:|
| First | $1^+,0^+,0^-$ | −0.51141, −0.58911, −0.65230 | −0.36292 | −0.16099 |
| Second | $0^-,1^+,0^+$ | 0.11577, −0.51334, −0.54391 | 0.28687 | 0.02718 |

The middle level wins locally when that gap is negative, above the first critical $k$ and below the second. One can also test the opening rate of this interval. Let $t_{ij}(k)$ be the local equality of branches $i,j$. Subtracting the two derivatives $t'_{ij}=-(b_i-b_j)/(a_i-a_j)$ gives

$$
\left.\frac{d}{dk}(t_{MR}-t_{LM})\right|_{k_*}
=-\frac{\Delta}{16(a_L-a_M)(a_M-a_R)}.
$$

The signed rates are approximately $+4.620$ and $-0.932$. The physical width is the positive part of the signed difference locally. For a separate test, set $k=k_{\mathrm{center}}\pm10^{-6}$ and isolate the roots of each adjacent pair's resultant in $|2t-2t_{\mathrm{center}}|\le10^{-4}$. Each of the eight isolations yielded one simple root. Central differences for the signed width gave $+4.619664$ and $-0.932221$. These finite differences check the sign and scale independently of the slope formulas.

A separate numerical diagonalization of all 256 states near the centers gave gaps to the sixth state of about 0.01119 and 0.24616. The multiplicity claim comes from the exact polynomial tests. Neither box certifies a global count of such points.

## Controls on the universal statement

* **Dimension matters.** At either five-state point the reflection trace is $-1+1+3=3$, identical to an isolated even triplet. Identity traces of 5 and 3 distinguish them. Even for equal dimensions, traces on generators can fail. On $C_2\times C_2$ the two sums of sign characters $(++)\oplus(--)$ and $(+-)\oplus(-+)$ have trace zero on both generators and opposite traces on their product.
* **The intertwiner test needs both dimensions.** A one-dimensional trivial representation embeds in a two-dimensional trivial representation with zero kernel. Thus a minimum nullity of zero alone cannot certify equivalence.
* **A moment filter must detect mass.** For $H=0_{2\times2}$, candidate energy 1 and $q(x)=x$, the recurrence residuals vanish and $q(1)=1$, yet the candidate is absent. Requiring a nonzero trace of $q(H)$ rejects it. For $H=\operatorname{diag}(0,0,1)$, dividing the characteristic polynomial by $x$ only once leaves a filter vanishing at the target zero.
* **Representation change and forced crossings differ.** Multiplicities can change with a common winning label. The disjoint-support criterion concerns unrestricted continuous sector energies. The location of a tie below or above the global minimum of competing sectors requires separate energy comparisons, as the transverse cuts demonstrate.

## Second-edition adversarial review

Three automated reviewers separately checked the integer construction, the operator theorem and the phase calculations. These were internal checks. The archive contains the six named scripts and the formal sources. The extra spot checks below describe the review and do not add hypotheses to the proof.

- Direct Smith forms agreed with the binary code for 327 covered labelled bipartite graphs with one to three vertices per part. The reviewer checked all 40,320 eight-site permutations against the concrete decoder. In Figure 4 the only nonzero selection consists of the four highlighted vertices. The [row calculation](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18-v2/validation/check_spin_row_convention.py) finds 10 pinned rows in the specified family and 14 solutions of the equations alone. The real span has rank ten in both cases. The last Smith factor falls from two to one.
- Independent Pauli matrices on 256 states gave ground dimensions $(1,3,1)$ and singlet dimensions $(1,0,1)$ at $t=1,3/2,2$ for each run. The reflection traces were $(-1,3,-1)$ and $(-1,3,+1)$. As a degeneracy control, zero exchange on three sites leaves all eight states at ground energy. Only four carry spin $1/2$. The return test rejects this as either a pure endpoint or an absent middle.
- A separate numerical calculation restricted exchange matrices at zero magnetization by spin and reflection, then used generalized eigenvalues of Kronecker differences. It recovered the five event counts 69, 86, 38, 25 and 33. Direct Sturm counts gave one root in each of the three stated rational singlet intervals. Checks at fixed $B=1,2$ compared the nine sector polynomials symbolically in both $X$ and $A$. Some archived scripts share routines for projection and ordering. The independent constructions are the cycle counts and the Pauli matrices.

The [formal proof](lattice-reconstruction.md) concerns the equivalence at any parameters. The particular winners, crossings and local boxes have separate computational evidence.
