# A scale-by-scale rank obstruction for finite signed readings

This argument uses the signed frame law, independence of singleton scores in every frame, and control of **both** signs of elementary comparisons. It does not need a support representation or independence of all matrix constructions. Let $D$ bound the mean squared error of each elementary signed comparison and let $v$ be the variance of the common positive singleton law $\mu$. Logs and Shannon entropies below use base two.

* For any finite alphabet, with $L=\lceil 2^{44}(1+H(\mu))\rceil$, one has $D\ge 2^{-75-92L}v$. In particular this is an inverse polynomial bound in the number of levels, with very large absolute exponents.
* In a sequence with $D\to0$ and weak marginal limit $\nu$, let $p$ be its largest atom (zero for an atomless law). For every integer $m\ge 2$ its lower information dimension is at least
  $$
    \frac{(1-p^2)/64-4/m}{\log_2 m}.
  $$
  For example, an atomless limit has lower information dimension at least $5/4096$, by $m=4096$.
* With $v=1$, a sequence with $D\to0$ cannot have a point mass as its weak limit, even without assuming convergence of second moments.

These are written bounds. They allow diffuse laws, including the standard normal. No vanishing-defect example or uniform positive lower bound follows from them.

## 1. Rank separation on any common partition

Use an ordered binary basis $p,q,r$. Let $X$ add $q$ to $p$, and $Y$ add $r$ to $q$. Their involutive commutator $Z=XYXY$ adds $r$ to $p$. It commutes with $X,Y$. Realize their action by permutation of the relabelled copies (we may use all 168 changes of basis, including the eight in this subgroup) as in the [separation argument](../seven-closure/previous/SEPARATION.md). Indeed each positive singleton has the same law, since any two have a common opposite. Taking this direct sum preserves each frame's product law. Comparisons in the sum average elementary comparisons on the original space. No assertion about general matrix independence on a direct sum is needed.

Choose a reading basis of this signed frame, with scores $a,b,c$ and $-a,-b,-c$ on opposite labels. A common translation of the positives and inverse translation of the negatives is harmless. In this basis $Z$ decreases $a$, preserves $b$ exactly, and increases $c$, in the weak sense that every nonzero matrix entry from a source to a target satisfies
$$
 a'\le a,\qquad b'=b,\qquad c'\ge c.
$$
This follows from the fixed flags $p^*,q,q^*,r$. Each single-coordinate interval space is an intersection of one upper and one lower cut. The lower cut comes from the opposite singleton, so the decomposition and projections are canonical. All relevant projections commute in this frame.

Use the same ordered interval partition $\mathcal P$ of the real line on $a,c$, with arbitrary endpoint conventions. We only need its finitely many occupied cells. Let $A,B,C$ be the block diagonals of $Z$ on the $a$ cells, the $c$ cells, and both at once, respectively. Normalize all ranks by the dimension $N$ and write $d(A,B)=\mathrm{rank}(A-B)/N$.

For every boundary with upper mass $u$,
$$
 d(A,B)\ge u(1-u)/4. \tag{1}
$$
Indeed both $A,B$ are involutions by triangularity. Write $U=ZA$, $V=ZB$. Then $U$ is unitriangular, $Y$ commutes with $U$, and $X$ commutes with $V$. Conjugation by $Z$ inverts $U$. Consequently $d(U,XYU(XY)^{-1})\le 2d(U,V)$, whence $d(U,U^{-1})\le4d(U,V)=4d(A,B)$. Since $U+I$ is invertible in characteristic zero, $d(U,U^{-1})=d(U,I)$. The upper cut of $p$ moves under $U$ to the same cut of $p+r$, with intersection mass $u^2$ by independence. This proves (1).

If the largest cell has mass at most $q$, a boundary nearest cumulative mass $1/2$ gives
$$
 d(A,B)\ge (1-q^2)/16. \tag{2}
$$

## 2. A rank estimate using the two signs

Put $F=a+b+c$. For any invertible map $M$ let $D_M^+$ be the squared mismatch of the upper flags of $F$ and its image under $M$, and $D_M^-$ the corresponding mismatch for $-F$. Thus $D_Z^\pm\le D$. In a common splitting of the two **negative** flags, let $s,t$ be the source and target $F$ scores, respectively. This means the image of the source lower flag and the original target lower flag have scores $-s,-t$. For any source coordinate subspace with $F\le\alpha$ and any target coordinate subspace with $F\ge\beta$, the normalized rank of the corresponding matrix rectangle is at most
$$
 \Pr(s\le\alpha,\ t\ge\beta). \tag{3}
$$
Indeed projection to the indicated rows factors through the quotient by the target $F<\beta$ subspace. The image of the full source $F\le\alpha$ subspace in this quotient has precisely the displayed normalized dimension. The positive flags give the reverse estimate for $F\ge\beta$ going to $F\le\alpha$.

The same bounds hold inside a block of an invertible block diagonal map, with probabilities weighted by that block's dimension divided by $N$. In particular the costs on these blocks add. Moreover
$$
 D_A^-\le D_Z^-,\qquad D_B^+\le D_Z^+. \tag{4}
$$
For the first inequality pass to the associated grading of the increasing filtration by unions of initial $a$ cells. The original negative total cuts are split on these cells and $Z$ preserves the filtration. Their images under $Z$ therefore grade to the images under $A$. For any pair of cuts the grading of their intersection injects into the intersection of their gradings, preserving dimension. Joint upper-tail probabilities can only increase while the marginals stay fixed. This increases the expected product by expressing each score as its minimum plus a nonnegative linear combination of upper-cut indicators. The squared mismatch thus decreases. For $B$ use the filtration by terminal $c$ cells and the positive total.

## 3. A three-cell estimate keeps variance from escaping

Translate a median to zero. Set
$$
 M=\mathbb E a^2\ge v,\quad \tau(t)=\Pr(|a|\ge t),\quad
 T=\mathbb E\min(a^2,c^2).
$$
Fix $0<\kappa\le 1/12$. For $t>0$ use the three cells $(-\infty,-t],(-t,t),[t,\infty)$. Each tail has mass at most $1/2$. Taking the larger tail in (1) gives $d(A,B)\ge\tau(t)/16$. Define
$$
 B_t=\Pr((1-3\kappa)t\le |a|<t),\qquad
 Q_t^\pm=\Pr_{Z,\pm}(|s-t'|\ge\kappa t),
$$
where $s,t'$ are the source and target total scores in the respective two-flag coupling for $Z$.

We claim
$$
 \tau(t)/16\le d(A,B)\le
 8\tau(\kappa t)^2+8B_t+2Q_t^-+2Q_t^+. \tag{5}
$$
Here are the matrix rectangles, with all restrictions understood in the original frame. In $A-C$, the $a$ cell stays fixed and the $c$ cell strictly increases. Split into two disjoint portions.

1. **Target $c'\ge t$, source $c<t$.** Delete all target rows with $|a'|\ge\kappa t$. Within the indicated rows this costs at most $\tau(\kappa t)^2$ by independence. All remaining rows and columns have the middle $a$ cell. The entries are therefore a rectangle of $Z$, with source $a,c<t$. Delete columns with $a+c\ge(1-2\kappa)t$. Either one coordinate lies in $[(1-3\kappa)t,t)$ or both are at least $\kappa t$, costing at most $2B_t+\tau(\kappa t)^2$. The remaining target satisfies $a'+c'\ge(1-\kappa)t$. For each exact $b$ value, (3) bounds the remaining rank by negative-flag mismatch mass at separation $\kappa t$. Summing over $b$ costs at most $Q_t^-$ since $Z$ is block diagonal in $b$.
2. **Source $c\le-t$, target $-t<c'<t$.** Delete source columns with $|a|\ge\kappa t$ at cost at most $\tau(\kappa t)^2$. Both $a$ cells are again middle. Delete target rows with $a'+c'\le-(1-2\kappa)t$. The same two alternatives, with signs reversed, cost at most $2B_t+\tau(\kappa t)^2$. Remaining sources satisfy $a+c\le-(1-\kappa)t$ and targets $a'+c'>-(1-2\kappa)t$. Equation (3) again costs at most $Q_t^-$.

For $B-C$ interchange the coordinates by $(a,b,c)\mapsto(-c,-b,-a)$. This preserves the triangular directions, interchanges the two diagonal extractions, and reverses the sign of the total. The absolute-value tails and boundary masses are unchanged. The same two rectangles cost $4\tau(\kappa t)^2+4B_t+2Q_t^+$. Adding proves (5).

Integrate (5) against $2t\,dt$ on the positive half-line. Independence gives $\int 2t\tau(\kappa t)^2\,dt=T/\kappa^2$. The boundary term integrates to $((1-3\kappa)^{-2}-1)M$ and each mismatch tail to $D_Z^\pm/\kappa^2$. Hence
$$
 M/16\le (8T+4D)/\kappa^2+8((1-3\kappa)^{-2}-1)M.
$$
For $\kappa=2^{-12}$ the final coefficient is at most $64\kappa=1/64$. In particular $T+D\ge 2^{-32}M$. If $D<2^{-33}M$, then $T>2^{-33}M$. With $s_0=2^{-17}\sqrt M$, the inequality $T\le s_0^2+M\tau(s_0)$ implies
$$
 \tau(s_0)>2^{-34}. \tag{6}
$$
The last inequality for $T$ follows by splitting according to $|c|<s_0$ and using independence on the other part. If $v=1$ and the laws converge weakly to a point mass, all medians approach that point and $s_0\ge 2^{-17}$. This contradicts (6).

## 4. Separated intervals force a discrepancy

In every cell choose a good subset contained in an interval of width at most $r>0$, with the intervals for distinct occupied good subsets separated by gaps of at least $4r$. Let $\rho$ be the total mass outside the good subsets. Then
$$
 d(A,B)\le 4\rho+\frac{2D}{9r^2}. \tag{7}
$$

Delete rows and columns of $A-B$ whenever either $a$ or $c$ is bad, at rank cost at most $4\rho$. For the remaining entries of $A-C$, work at fixed $a$ cell and fixed $b$ value. This is an invertible block of $A$ **before** restricting to good positions. For each good $c$ cell $j$, the good positions have total scores in an interval $[l_j,h_j]$, obtained by adding the good $a$ interval, $b$, and the good $c$ interval. In increasing order these intervals have gaps of length at least $3r$. Empty cells may be omitted.

On the good positions $A-C$ consists of the strict increases in $c$ cell. For source cell $j$ and all later target cells together, (3) in the full block of $A$ bounds the rank by the weight of pairs with $s\le h_j$ and $t\ge l_{j+1}$. There is nothing to count after the last cell. A pair counted $n$ times crosses $n$ disjoint gaps, so $(s-t)^2\ge 9r^2 n$. Summing these rectangle bounds over cells and blocks costs at most $D_A^-/(9r^2)$. For $B-C$ the reverse estimate costs at most $D_B^+/(9r^2)$. Use (4) to get (7). The good positions need not be invariant under any operator.

## 5. A bound at every scale

For mesh $w>0$ take a grid with cells $[z+kw,z+(k+1)w)$ for integers $k$, and refine each cell into $m$ equal children. Keep a child of greatest mass in each cell and discard points within $2w/m$ of the parent boundaries. The remaining sets meet section 4 with $r=w/m$. If $H_{w,z}$ is the entropy of the parent cell index, the discarded mass from choosing one child per parent is at most $H_{w/m,z}-H_{w,z}$. In fact every unchosen child has conditional probability at most $1/2$, so it contributes at least its mass in bits. For uniform $z$ modulo $w$, the boundary deletions have expected mass at most $4/m$. Write $\bar H_w$ for the shift-averaged grid entropy.

Put $q_\mu(w)=\sup_x\mu([x,x+w])$. Equations (2) and (7) imply
$$
 \bar H_{w/m}-\bar H_w
 \ \ge\ \frac{1-q_\mu(w)^2}{64}-\frac4m-\frac{Dm^2}{18w^2}. \tag{8}
$$
The finer offset is uniform modulo $w/m$ as required. One may replace $(1-q_\mu(w)^2)/16$ in the rank estimate (2) by any uniform lower bound on $d(A,B)$ valid for all these offsets.

For the finite-law bound suppose $v>0$ and $D<2^{-33}M$. By (6), in a grid with $w\le s_0$ the cell containing zero leaves at least $2^{-34}$ mass outside. One of its two sides therefore has mass at least $2^{-35}$ and at most $1/2$. Equation (1) gives $d(A,B)\ge 2^{-38}$. Take $m=2^{46}$ and $L=\lceil 2^{44}(1+H(\mu))\rceil$. Over meshes $w=s_0 m^{-j}$ for $0\le j<L$, some mean entropy increment is at most $H(\mu)/L\le 2^{-44}$ by telescoping. At that mesh (7) implies
$$
 2^{-38}\le 4(2^{-44}+2^{-44})+2D/(9r^2),\qquad
 r=w/m\ge s_0m^{-L}.
$$
Hence $D\ge 2^{-41}r^2\ge2^{-75-92L}M$. This also proves the claimed bound when $D\ge 2^{-33}M$ or $v=0$.

## 6. Weak limits

For fixed $w,m$, the entropy increment in (8) is a conditional entropy bounded by $\log_2 m$. Under weak convergence it passes to the limit after shift averaging. Indeed, almost every shift avoids boundary atoms at both scales, so all cell probabilities converge. Restrict first to finitely many parents and then use tightness, since the omitted contributions are bounded by their total mass times $\log_2 m$. Also $\limsup q_{\mu_n}(w)\le q_\nu(w)$ by tightness, subsequential convergence of near-maximizing interval locations with positive limiting mass, and the closed-set bound for weak limits. Thus (8) holds for the limiting conditional entropy with the error term removed when $D_n\to0$.

As $w\downarrow0$, $q_\nu(w)$ tends to the greatest atom mass $p$ by the same compactness argument. Sum the limiting increment estimate along $w=m^{-j}$. Grid entropies at a given mesh differ by at most one bit between offsets, since each cell meets at most two cells of any shifted grid of the same mesh. For meshes between $m^{-j}$ and $m^{-j-1}$, the finer grid index determines the coarser $m^{-j}$ index up to at most two choices. Consequently
$$
 \liminf_{w\downarrow0}\frac{H_{w,0}(\nu)}{\log_2(1/w)}
 \ge \frac{(1-p^2)/64-4/m}{\log_2 m}.
$$
If a coarse entropy is infinite, all sufficiently fine entropies are infinite and the lower bound holds directly. This is a bound on information dimension. No claim about Hausdorff dimension follows here.
