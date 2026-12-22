# Finite exclusions in four probes

**Graviterra** · Independent composition

The exact integer search in [four_spectrum.py](checks/four_spectrum.py) extends the exclusions for dimensions of the contact set at fixed budget. In particular $N=8$ admits no 13 contacts. The two-layer lower bound at $8$ gives 12 and the 13-contact construction at $7$ and $9$ gives a second strict dip.

## Reproduction

Run from the checks directory. The script requires NumPy for batched integer products and bit packing. Its default is $N=8$. Supply a budget from $4$ through $11$ or use the full replay option.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B four_spectrum.py
OPENBLAS_NUM_THREADS=1 python3 -B four_spectrum.py --all
~~~

A positive terminal search branch raises an error and lists the surviving vectors. The pruning criteria only need to be necessary. A survivor would require further checking.

## Grid, pairs and triples

Enumerate all primitive $p\in\mathbb Z_{\ge0}^4$ with $1\le\sum p_i\le N$. A contact family has at most one point of each nonzero parity. Two prospective contacts $p,q$ fail if their sum costs at most $N$, or if their two-row minors have common divisor greater than one. In the latter case their half-open fundamental parallelogram contains a nonzero lattice point. Both coefficients are nonzero by primitivity. Reflecting it about $(p+q)/2$ if needed produces an integral point between the rays of cost at most $N$.

For a surviving pair choose two coordinate positions $a,b$ with $D=p_aq_b-p_bq_a>0$. Write $c,d$ for the other positions. For any grid vector $r$ calculate
$$
 Dr=X_rp+Y_rq+U_re_c+V_re_d,\qquad
 X_r=r_aq_b-r_bq_a,\quad Y_r=p_ar_b-p_br_a.
$$
When $g_r=\gcd(U_r,V_r)>0$, group $r$ by the **signed** primitive direction $(U_r,V_r)/g_r$. For a different vector $z$ in that group, the coefficient of $r$ in the expansion of $z$ over $p,q,r$ is $g_z/g_r>0$. The other two coefficients are nonnegative precisely when
$$
 X_r g_z\le X_z g_r,\qquad Y_r g_z\le Y_z g_r .
$$
If both comparisons hold, exclude the triple. The ray $z$ lies in its cone, contradicting either emptiness or extremality. This rule is evaluated once per orbit of unordered allowed pairs under permutations of the four coordinates.

## Four-point tests

Let $i,j,k,l$ denote prospective contact vectors, and let $y$ be a grid vector with all coordinates positive. Write $D_{ij}(y,l)=\det(i,j,y,l)$, with rows in the indicated order. The exact identity
$$
 \det(i,j,k,l)y=D_{jk}(y,l)i-D_{ik}(y,l)j+D_{ij}(y,l)k-D_{ij}(y,k)l
$$
shows that the quadruple fails whenever the four signs of
$$
 D_{ij}(y,k),\quad D_{ij}(y,l),\quad D_{ik}(y,l),\quad D_{jk}(y,l)
$$
alternate strictly. Indeed all coefficients on the right then have the same strict sign, so the determinant is nonzero and $y$ is a strictly positive combination of the four candidates. Any strictly positive combination of four independent nonnegative vectors has full support.

For each pair $i,j$ two bit matrices store the positive and negative determinant tests, indexed by $y$ and $l$. Each row is padded to a multiple of eight bits, and the rows are packed into an integer. For a fixed $k$ select its column and replicate it horizontally. If $u$ has each selected flag in the least significant position of a row of width $w$, then $(u\ll w)-u$ fills that row with the selected flag. Bitwise operations test both alternating sign patterns. A final OR over rows gives every forbidden fourth index for that triple.

The determinant arithmetic is exact. The sum of absolute permutation terms of any minor of order $r$ is bounded by the product of its nonnegative row sums, hence by $N^r$. Each intermediate expression in the six-term expansion of the four-row determinant uses disjoint subsets of these terms. Thus signed 16-bit arithmetic suffices throughout, since $11^4=14641<32767$. All subsequent bit masks use unrestricted Python integers.

## Search and symmetry

To exclude $m$ contacts it suffices to exclude every choice of $m$ occupied classes among the fifteen nonzero parity classes. At the root, enumerate one representative of each orbit of the $15-m$ omitted classes under coordinate permutations. In a branch, the active symmetry group preserves that omitted set and fixes every previously chosen vector.

Select the remaining parity class with the fewest available values. In any completion, permute the completion by its active group to make the index in that class as small as possible. Then no value from the orbit of any earlier option in that class can occur anywhere in the completion. Otherwise applying a suitable group element would put an earlier option into the selected class. This proves the branch restriction used by the script, even when a group element interchanges the remaining classes. The new active group is the stabilizer of the chosen vector. The union of earlier orbits is group-invariant, so the availability invariant persists.

As each vector enters a branch, intersect the remaining options with its allowed pairs. Remove all newly forbidden triples and quadruples. If any required class becomes empty, close the branch. This checks every possible completion up to the stated symmetry.
