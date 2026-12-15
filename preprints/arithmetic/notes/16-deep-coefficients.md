# Reading deep coefficients by pairing solutions

Research derivation • 14 December 2026

**Result.** Divide the odd residues modulo $M=2^k$ into eight consecutive intervals of equal width $L=M/8$, with $k\ge6$. Choose **any** interval for each operand. For every odd target $n$, the parity of the pairs with $xy\equiv n\bmod M$ is the XOR of two counts of roots of quadratic congruences. The algorithm uses polynomial time in $k$ even though the [series method](14-short-series.md) would require $M/8+2$ terms. This gives a direct way to bypass the intervening coefficients for this family.

The interval on each side contains $M/16$ odd numbers. The method keeps the other modular products. It does not force $xy=n$ in the integers. This distinction matters for the [reduction from factorization](12-parity-reduction.md).

## 1. Statement and algorithm

More generally, write $M=HL$ with $H,L$ powers of two and $4\le H\le L$. Put

$$
 X_i=\{iL+u:0<u<L,\ u\text{ odd}\},\qquad 0\le i<H.
$$

Let $W_{ij}$ denote the parity of solutions with $x\in X_i$, $y\in X_j$. Write

$$
          c=(j-i)L/2,\qquad d=(i+j+1)L/2 .
$$

Form a bit $B_{ij}$ by counting, modulo two, the following roots among $x\in X_i$.

$$
       (x+c)^2\equiv n+c^2\pmod M,\qquad
       (x-d)^2\equiv d^2-n\pmod M.
$$

**Eighths theorem.** For $H=8$, $W_{ij}=B_{ij}$ for all $i,j,n$. The same holds for $H=4$.

To compute each count, find square roots modulo $2^k$ of the odd right side. Start modulo 2 and test the two lifts of each surviving root at each step. There are at most four roots at every precision. For an odd square modulo $2^k$, $k\ge3$, the four roots are $z,-z,z+2^{k-1},-z+2^{k-1}$ from any one root $z$. To see completeness, if $v^2=z^2$ then $2^k\mid(v-z)(v+z)$ and one of the factors has valuation exactly one, unless the other already vanishes as an integer. Thus $v$ equals $z$ or $-z$ modulo $2^{k-1}$. Translate the roots back to $x$ and test interval membership. There are two congruences, hence at most eight candidates before filtering.

The first congruence counts $y=x+2c$ and the second counts $y=2d-x$. Both maps take $X_i$ to $X_j$ without wraparound. The two sets are disjoint because a common solution would have $u=L/2$, an even integer.

## 2. The three involutions

Write $x=iL+u$ and $y=jL+v$. Consider three operations on the **low parts**.

| Operation | Image of $(u,v)$ | Fixed points |
|---|---|---|
| $S$ | $(v,u)$ | $u=v$ |
| $T$ | $(L-v,L-u)$ | $u+v=L$ |
| $ST$ | $(L-u,L-v)$ | None |

They commute, and each squares to the identity. A map that preserves the solutions pairs off every nonfixed point. In characteristic two only the fixed points contribute. For $S,T$ those are exactly the two quadratic counts above.

For a given solution let $R=vu^{-1}\bmod H$, using the inverse of the odd number $u$. Since $H\mid L$ and $xy\equiv n$, this equals $nu^{-2}\bmod H$. Expanding the changed products and dividing their differences by $L$ gives the three preservation tests

$$
 \begin{aligned}
 S &: (i-j)(1-R)\equiv0\bmod H,\\
 T &: (i+j+1)(1+R)\equiv0\bmod H,\\
 ST&: (2j+1)+(2i+1)R\equiv0\bmod H .
 \end{aligned}
$$

For $H=8$, every odd square is 1 modulo 8, so $R=n\bmod8$ is the same for every solution.

* If $n\equiv1\bmod8$, $S$ works. If $n\equiv7\bmod8$, $T$ works.
* If $n\equiv3\bmod8$, $T$ works when $i+j$ is odd. Otherwise $i-j$ is even. For $i-j\equiv0\bmod4$ use $S$. For $i-j\equiv2\bmod4$ use $ST$.
* If $n\equiv5\bmod8$, $S$ works when $i-j$ is even. Otherwise $i+j+1$ is even. Use $T$ if this integer is divisible by 4 and $ST$ if it is 2 modulo 4.

If one of the operations does not preserve the target anywhere, it cannot have a fixed solution. If two work, the third works too, so the parity is zero by $ST$. Each of the two quadratic sets also has even size in this case. This proves the formula. For $H=4$ the cases $R=\pm1$ already suffice.

## 3. Why this reaches the deep part of the series

For $H=8$, both free masks are $L-2$ and the fixed high bits can be arbitrary interval indices. The table of [note 13](13-cancellation.md) gives $a=b=L/4-1$, both sign bits free, both first missing weights equal to $L/4$, and hence $w=L-2$. The remaining length from note 14 is

$$
                  D=M/4-w=L+2=2^{k-3}+2.
$$

The new calculation takes polynomial time in $k$ regardless of this exponential length. The [precision bound](15-precision-bound.md) remains valid. These intervals can contain many solutions with products $n+tM$, and the new method cancels their contributions **together** with the integer products. It cannot in general separate the $t=0$ contribution.

For instance take $M=256$, $L=32$, $n=133$, $i=j=0$. Both $(7,19)$ and $(19,7)$ are exact factorizations and cancel. The two masks are identical and 133 is not a square modulo 8. The smaller interval split needed to distinguish those factors is one of the examples below.

## 4. General decomposition at every scale with $H\mid L$

The three tests also locate what remains when $H>8$. Given an odd $u$ from 1 through $L-1$, let $v$ be the least positive residue of $n/u$ modulo $L$. This is the only possible partner low part. Put

$$
     R=vu^{-1}\pmod H,\qquad
     t=\frac{n-uv}{L}\,u^{-1}\pmod H .
$$

The high indices satisfying the product equation obey precisely
$$
                         j+Ri\equiv t\pmod H .
$$
This follows by discarding the term $ijL^2$ modulo $HL$. Thus each low pair contributes the indicator of a line on the grid of high indices. Let $A(R,t)$ denote the parity of the number of low pairs giving that line. Every possible slope $R$ lies in $n$ times the odd squares modulo $H$.

The line labels transform under the three commuting operations as the following four labels, including the identity.

$$
    (R,t),\quad
    (R^{-1},tR^{-1}),\quad
    (R,-1-R-t),\quad
    (R^{-1},(-1-R-t)R^{-1}).
$$

The four $A$ values agree, by explicit bijections of the low pairs. If some nonidentity operation fixes a label, that fibre contributes only its fixed points. A fibre fixed by $ST$ has even cardinality. Fixed points of $S$ have $R=1$ and fixed points of $T$ have $R=-1$, which are distinct for $H\ge4$. More generally the contributions of all fixed points are exactly $B$.

Let $\mathcal O$ run over the orbits with four **distinct** labels. Define

$$
  E_{\mathcal O}(i,j)=
    \bigoplus_{(R,t)\in\mathcal O}[j+Ri=t\bmod H].
$$

Then there is the exact decomposition
$$
       \boxed{W=B+\sum_{\mathcal O} A_{\mathcal O} E_{\mathcal O}}
                     \quad\text{over }\mathbb F_2 .
$$

The common parity $A_{\mathcal O}$ is the unknown. The matrices $E_{\mathcal O}$ require no search for low pairs. The formula allows a finite calculation of the number of independent corrections at a given $H$. Listing all labels would cost exponential time if $\log_2 H$ were a linear fraction of $k$.

## 5. What changes at sixteenths

The ranks below concern the span of the correction matrices. The two target classes in each row give the same counts. They are upper bounds on how much additional binary information describes the whole grid once the root contribution is removed.

| $H$ | $n\bmod8$ | Four-label orbits | Rank | Cells touched by at least one correction |
|---:|:---:|---:|---:|---:|
| 8 | all | 0 | 0 | 0 of 64 |
| 16 | 1, 7 | 1 | 1 | 64 of 256 |
| 16 | 3, 5 | 7 | 4 | 160 of 256 |
| 32 | 1, 7 | 18 | 9 | 704 of 1,024 |
| 32 | 3, 5 | 30 | 12 | 832 of 1,024 |

To obtain each row, enumerate the possible slopes $n u^{-2}\bmod H$ over odd $u$ modulo $H$, then $0\le t<H$. Keep only distinct four-label orbits from section 4. Build the indicator vectors by toggling the $H$ positions on each line, and use binary row reduction. The [data table](deep-cells.csv) includes empirical ranks of actual residuals, which reached these upper bounds in the stated tests.

At $H=L=16$, $n=133$, $i=0$, $j=1$, the only pair is $(7,19)$, with actual integer product 133. Neither $u=v$ nor $u+v=L$ holds, so both quadratic counts are zero. Here $R=5$ and $t=1$. The four-label correction is essential even for an actual factor pair. The difficulty is therefore present before considering large inputs.

### One correction bit in explicit form

For $H=16$ and $n\equiv1\bmod8$ there is just one free orbit with $R=9$ and $t\equiv1\bmod4$. For $n\equiv7\bmod8$ use $R=7$ and $t\equiv2\bmod4$. Write $t_0$ for this common residue modulo 4. Pick **any** odd $a\bmod16$ with $Ra^2\equiv n\bmod16$. Then the correction bit is
$$
 \#\{0<u<L:u\equiv a\bmod16,\quad
          \lfloor (n u^{-1}\bmod 4L)/L\rfloor=t_0\}\bmod2 .
$$

Indeed the four residues of $u$ in a low-pair orbit are $u,Ru,-u,-Ru$ modulo 16, all distinct. They exhaust the four possible choices of $a$. Each four-label orbit of low pairs therefore gives exactly one representative to this sum. This expression isolates a two-bit test of a modular inverse restricted to one residue class. Its fast evaluation for unrestricted $L$ has not been established here.

## 6. Evidence

For $H=8$ the root formula alone matched all **260,096** cells tested, across all odd targets and $L=8,16,32,64,128,256,512$. For $H=16$ and $H=32$ the root formula plus the independently tallied four-label corrections matched all 491,520 and 3,670,016 cells, respectively. The root formula alone disagreed on 99,328 and 1,234,432 of those cells. The direct verification enumerated odd $x$ and computed $y=n/x\bmod M$. The experimental tallies of $A$ used all odd $u<L$ and carry no polynomial-time claim.

The one-bit expression was checked on 1,984 targets for $L=16,32,64,128,256$ in the two indicated residue classes. All four choices of $a$ agreed with the matrix correction. See [the replay guide](REPLAY.md).
