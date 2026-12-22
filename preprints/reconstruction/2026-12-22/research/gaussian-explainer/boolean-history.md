# What a Boolean identity can remember

**Graviterra · Working note · Gaussian geometry of seven linear readings**

This is a written argument based on [the seven-reading model](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md), [the lift estimate](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/DIGITS.md), [the rational realization](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md) and [the single-shear example](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/MOTION.md). The deductions below have not been checked in Lean. No priority claim is made.

## 1. Three questions with different answers

* Can a sequence of gates do nothing to the bits and still change the underlying geometry? Yes. In the larger space used to construct the seven readings, it can even record the order of an arbitrary finite sequence of two such operations.
* Is a discrepancy unavoidable? Yes for one natural implementation, lifting all binary linear transformations to ordinary matrices on the same three rational coordinates with reduction modulo two. An order-seven transformation alone forces this.
* Do the prescribed Gaussian readings need access to that record? The seven-reading construction actually hides it from every generated test. The change in the larger space can be measured with extra probes. Necessity for a general construction has not been established.

Here "same Boolean action" means equality on all eight inputs. An operation on vectors can preserve a subspace as a set while moving every nonzero vector in that subspace. That distinction matters throughout.

## 2. A loop forced by dimension three

On a basis $p,q,r$ over the two-element field, send $p\mapsto q$, $q\mapsto r$, $r\mapsto p+q$. The orbit of $p$ runs through

$$
p,\quad q,\quad r,\quad p+q,\quad q+r,\quad p+q+r,\quad p+r,\quad p.
$$

This transformation $B$ has order seven. Use the same update rule over the integers, obtaining $A$. Then $A^7p=p+2q+2r$. Its Boolean projection is exactly $p$.

**No choice of lift in dimension three over the rationals can fix the problem, even up to scalar.** Let $A$ be invertible with rational entries having odd denominators and with reduction $B$. If $A^7=\lambda I$, put $d=\det A$ and $\mu=\lambda/d^2$. Then $d^7=\lambda^3$, so $\mu^7=\lambda$ and $(A/\mu)^7=I$. Over the rationals the factors of $t^7-1$ are $t-1$ and the irreducible degree-six polynomial $1+t+\cdots+t^6$ (substitute $t+1$ and apply Eisenstein at 7). The minimal polynomial of a three-by-three matrix has degree at most three. Therefore $A/\mu=I$. That would make $B$ scalar, a contradiction.

In particular there is no multiplicative choice of such lifts of the full binary group, even projectively. The result concerns a single three-dimensional rational realization. Enlarging the space changes the answer. The existing construction uses the group's permutation of 168 summands to give a literal action.

## 3. Two four-gate loops record order

Compose maps from right to left in formulas. Let $X_q$ send $p$ to $-p-q$ and $X_r$ send $p$ to $-p-r$, fixing the two other basis vectors. Each is an involution. Their Boolean reductions commute. Set

$$
H=(X_r X_q)^2,\qquad K=P H P^{-1}
$$

where $P$ exchanges $p,r$ and fixes $q$. Equivalently $K$ uses the same four gates with $p,r$ interchanged. Thus both words reduce to the identity. The first is exactly the shear used in [MOTION](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/MOTION.md), since $H(p)=p+2(r-q)$.

Use the integral basis $a=p-q,\ b=r-q,\ c=q$. The maps fix $c$ and on $xa+yb$ act as

$$
H(x,y)=(x,y+2x),\qquad K(x,y)=(x+2y,y).
$$

Starting from $(1,1)$, doing $H$ then $K$ gives $(7,3)$, while doing $K$ then $H$ gives $(3,7)$. They used the same two loops the same number of times. Even their order survives.

**Decoding.** An ending $H$ gives $y>2x$ and an ending $K$ gives $x>2y$. Subtract twice the smaller coordinate from the larger and repeat until $(1,1)$. This works even if only the line through the vector is given, since the test is invariant under positive rescaling. All coordinates are positive odd integers and the pair stays primitive.

**Allow inverses.** Any nonempty reduced word can be written as alternating nonzero powers. If the first applied power is $H^n$, start with $(1,0)$. If it is $K^n$, start with $(0,1)$. At each block the previously smaller absolute coordinate becomes strictly larger than the previous maximum, by $|v+2nu|\ge 2|u|-|v|>|u|$ when $|u|>|v|$. Thus no nonempty reduced word is the identity. This is the familiar free-group argument for these two shears. The issue here is what their action does inside this particular rank geometry.

## 4. What survives the limiting construction

Use the full family of subspaces obtained from sequences of finite-stage submodules, as in [REALIZATION](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md). At depth $N$ let $R=\mathbb Z/2^N\mathbb Z$, $E=\bigwedge^*R^3$, $m=2N^4$, and $M=E^{\otimes m}$. On each of the 168 summands apply

$$
U_{g,N}=(\bigwedge^*g)^{\otimes m}.
$$

Here $g$ is the integral matrix of a word in $H,K$ and their inverses. This is an additional internal action. It does not replace the exact permutation of summands defining the binary linear group action.

As $g\equiv I\bmod 2$, each exterior matrix is $I+2D$. In its tensor expansion, terms changing at least $N$ slots vanish. A fixed weighted cutoff can therefore move only across a strip of width at most $2(N-1)\sum |a_i|/\sqrt m$, where $a_i$ are the score weights. The strip has limiting mass zero by [DIGITS §§3–4](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/DIGITS.md). Constant scores are fixed directly. This is uniform in the lift for each fixed score.

Consequently $U_g$ fixes each designated limiting cut setwise. It fixes every finite expression obtained by sums, intersections and rational matrix images and preimages because its diagonal action commutes with these operations. By isometry it fixes their rank closure. This includes comparisons in which one such cut is transported and another left untouched.

### A probe outside that closure

For a positive word $w$ let $u_w=w(a+b)$. In the first exterior slot use the span of $u_w$ and $u_w\wedge c$, with all remaining slots unrestricted. Use the same definition in every summand and call the limiting subspace $J_w$. Its rank is $2/8=1/4$. It is the image of $J_\varnothing$ under the lifted word.

For two distinct words let $\Delta$ be the determinant of their two coefficient columns in $a,b$. Decoding gives $\Delta\ne0$. In the plane generated by $a,b$, the two first coordinates are odd units. Solving for the common first coordinate identifies the intersection of the two lines with the kernel of multiplication by $\Delta$. Its cardinality is $2^{\min(N,v_2(\Delta))}$, with $v_2$ counting factors of two. The same calculation applies to the separate plane generated by $a\wedge c,b\wedge c$. Tensoring with the unrestricted remaining slots and normalizing gives

$$
r_N(J_w\cap J_z)=\frac{\min(N,v_2(\Delta))}{4N}.
$$

This tends to zero. Consequently the limiting intersection is zero and

$$
\rho(J_w,J_z)=r(J_w)+r(J_z)-2r(J_w\cap J_z)=\tfrac12.
$$

Every generated subspace $S$ is fixed by both words. Their quotient carries $J_z$ to $J_w$ and fixes $S$. The triangle inequality gives $\rho(J_w,S)\ge1/4$, attained at the zero space. Thus the extra probe lies at distance exactly $1/4$ from the allowed subspaces. It cannot be approximated by refining those tests.

### Infinite records at growing depth

For each infinite binary sequence use its first $L(N)$ choices at stage $N$, with $L(N)\to\infty$ and $L(N)/N\to0$. Distinct sequences eventually have different prefixes. Each coordinate is at most $3^{L(N)}$, so $0<|\Delta|\le2\cdot 3^{2L(N)}$ eventually. Therefore $v_2(\Delta)/N\to0$. The same proof produces a continuum of images of the probe, pairwise at distance $1/2$, with all designated cuts still fixed. These are sequences of stage operators. This does not claim that longer prefixes converge as operators in the already completed model.

## 5. Stronger separation on vectors

**Claim.** On the full rational function quotient $W$ of the seven-reading construction, for any two distinct reduced words $w,z$ and any rational $\lambda$, the map $U_w-\lambda U_z$ is bijective. In particular a nonzero vector distinguishes all reduced words even up to rational rescaling, although every designated cut is invariant.

Here are the details since a calculation on the first slot alone would give only a partial rank bound. Factor out $U_z$ and set $g=z^{-1}w$. Clear denominators, writing $\lambda=e/b$ with $b\ne0$. We bound the normalized size of the kernel of $bU_{g,N}-eI$.

### Fix a prefix before passing to the limit

Fix $k$ tensor slots. Write the stage action in one summand as $A\otimes B$ with $A=(\bigwedge^*g)^{\otimes k}$ of size $D=8^k$ and the rest $B$ of size $s=8^{m-k}$. Here $A$ is a fixed integer matrix and $B$ is invertible over $R$.

Let $d_k$ vectors generate the rational head dual under iteration of $A^{\mathsf T}$. After clearing denominators take integral generators. Their iterates of orders $0,\ldots,D-1$ span a full-rank integer lattice by Cayley–Hamilton. It contains $C\mathbb Z^D$ for some positive $C$ depending on $g,k$ only.

A kernel element is a linear map $Z$ from the head dual to the tail satisfying

$$
 b Z A^{\mathsf T}= e B^{-1} Z.
$$

There are at most $2^{Nsd_k}$ choices of its values on the generators. If two solutions agree there, their difference, multiplied by $b^j$, vanishes on each order-$j$ iterate. Hence $Cb^D$ kills every entry of their difference. The base-two logarithm of each fiber size is at most $Ds\,v_2(Cb^D)$. This proves

$$
\frac{\log_2|\ker(bU_{g,N}-eI)|}{NDs}
\le\frac{d_k}{D}+\frac{v_2(Cb^D)}{N}
$$

on one summand, and the identical bound after normalizing all summands. First send $N$ to infinity with $k$ fixed. It remains to make $d_k/D$ small.

### Why few generators suffice

For a rational matrix the minimum number of generators under iteration is the largest geometric multiplicity of an eigenvalue over the complex numbers. To see the upper bound, take the starting vectors of the Jordan chains for each eigenvalue. Index them from one within each eigenvalue and sum the vectors of the same index across eigenvalues. Polynomial projections onto generalized eigenspaces recover each component. A spanning minor of the iterates is a nonzero polynomial in the generator entries with rational coefficients, so some rational choice also works. The reverse bound follows by taking the quotient by the image of the matrix minus each eigenvalue.

On $a,b$ the matrix $g$ has determinant one, odd diagonal entries equal to $1$ modulo four, and even off-diagonal entries. Thus its trace is $2\bmod 4$. Freeness excludes $I$ and the diagonals exclude $-I$. The exterior representation for the three coordinates is four trivial directions and two copies of the two-dimensional action. The indexed weight counts of the head have generating polynomial

$$
(4+2t+2t^{-1})^k=2^k t^{-k}(1+t)^{2k}.
$$

* If the absolute trace exceeds two, the two eigenvalues on $a,b$ are $\alpha,\alpha^{-1}$ with $|\alpha|>1$ after choosing the order. Different exponents give distinct eigenvalues. The maximum multiplicity is $2^k\binom{2k}{k}$.
* For trace $2$ or $-2$, $g^2$ on the plane is nonidentity unipotent. Every eigenspace of $A$ is contained in the fixed space of $A^2$ because the eigenvalues of $A$ are then $\pm1$. In each two-dimensional block choose a basis in which $g^2$ is identity plus the elementary raising matrix taking the vector of weight $-1$ to weight $+1$. Give the trivial vectors weight zero. On the tensor head $A^2=\exp(E)$ with $E$ the sum of the slot raising operators. The fixed space is $\ker E$ by nilpotence. Use the inner product making this chosen tensor basis orthonormal. With $F=E^\mathsf T$, the commutator $EF-FE$ acts by $j$ on weight space $V_j$. Thus $\|Fx\|^2-\|Ex\|^2=j\|x\|^2$. The map $E$ is injective on negative weights and maps $V_j$ onto $V_{j+2}$ for $j\ge0$, since its adjoint there is injective. Summing the kernel dimensions telescopes to $\dim V_0+\dim V_1$.

Transposition preserves geometric multiplicities. In both cases

$$
\frac{d_k}{8^k}\le\frac{\binom{2k+1}{k}}{4^k}\longrightarrow 0.
$$

The normalized stage kernel length therefore tends to zero.

### Why full rank gives an actual inverse here

This step uses the particular function quotient, rather than an inference about arbitrary infinite vector spaces. For a stage map $L$, the image of a function $f$ has size at most $|\ker L|$ times the size of the image of $Lf$. Thus if $Lf$ represents zero, so does $f$. For surjectivity, the stage cokernel and kernel have the same cardinality. Given a target function, subtract one chosen representative of each attained coset of the stage image, then lift pointwise. The subtracted function has negligible image cost. This proves bijectivity on $W$, where multiplication by $b$ is itself invertible.

### What a graph would expose

The graph of each $U_g$ is a distinguished subspace in the larger space of pairs, by the same stagewise construction. Its rank is one. For distinct words their graphs are complementary by the claim at $\lambda=1$, so their symmetric rank distance is two.

For any nonidentity word $g$, at least one of $H,K$ fails to commute with it. A two-by-two matrix commuting with both shears is scalar, and $\pm I$ have already been excluded. Choose this noncommuting loop $c'$. Its diagonal action sends the graph of $U_g$ to that of $U_{c'gc'^{-1}}$, at distance two, while fixing every generated subspace of pairs. The graph is therefore at distance at least one from the generated family. Zero attains distance one.

## 6. Consequence for the proposed construction

Distinguish three layers.

1. The integer implementation can carry a record of the chosen word.
2. The rational ambient realization can preserve even the order of this record with maximal separation of operator graphs.
3. The subspaces generated by the intended readings forget it. A fixed rational matrix on the list of readings is an allowed operation. A graph of an arbitrary internal operator is extra information.

A practical criterion for a proposed construction with invertible lifts is to transport a fixed labelled cut by two words and compare them in the same geometry. If the words arrive at the same label, their outputs must be equal. Equivalently, every lifted word whose Boolean projection stabilizes the starting label must fix the cut. Indeed the relative word carries one representative back to the other. For exact equality in the metric quotient one can test zero symmetric rank distance. Check the positive and negative labels separately. This addresses descent of the cuts only. The independence, signed-total and other laws require their own proofs.

The proposed role of history is therefore as auxiliary information used during construction. The action of the full binary linear group $\mathrm{GL}_3(\mathbb F_2)$ by permutation of summands already shows that the seven-reading result can be stated with exact composition on representatives. These findings do not establish the necessity of any specific auxiliary record for the broader model.

## 7. Reproducible elementary check

The JavaScript below enumerates every reduced word of length at most ten, including the empty word, and checks a decoder on every positive word. It checks finite arithmetic only. It does not test the limit proof. Lowercase letters denote inverses. Words list gates in execution order.


```js
console.log((()=>{
let matrices=new Set(), slopes=new Set(), counts=[0,0,0];
function walk(a,b,c,d,s="",pos=true){
 if(a*d-b*c!==1||(a-1)%4||(d-1)%4||b%2||c%2||!Number.isSafeInteger(a*d))throw Error('arithmetic');
 const id=[a,b,c,d].join();if(matrices.has(id))throw Error('collision');matrices.add(id);
 if(s)counts[a+d===2?0:a+d===-2?1:2]++;
 if(pos){let x=a+b,y=c+d,t="";if(slopes.has(x+","+y))throw Error('repetition');slopes.add(x+","+y);
 while(x!==1||y!==1){if(x>2*y){x-=2*y;t="K"+t}else if(y>2*x){y-=2*x;t="H"+t}else throw Error("decoder")}
 if(t!==s)throw Error('mismatch')}
 if(s.length===10)return;
 if(!s.endsWith('h'))walk(a,b,c+2*a,d+2*b,s+"H",pos)
 if(!s.endsWith('H'))walk(a,b,c-2*a,d-2*b,s+"h",false)
 if(!s.endsWith('k'))walk(a+2*c,b+2*d,c,d,s+"K",pos)
 if(!s.endsWith('K'))walk(a-2*c,b-2*d,c,d,s+"k",false)
}
walk(1,0,0,1);return {distinct:matrices.size,decoded:slopes.size,counts}})())
```

The check produced 118,097 distinct matrices and decoded 2,047 positive words, counting the empty word in both totals.

