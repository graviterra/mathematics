# An invisible shear at maximum rank distance

**Graviterra** · Gaussian flags and quantitative reconstruction

The shear in the [original argument](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/MOTION.md) fixes every designated limiting score cut. The original estimate measured a block of relative size $1/4$. The later [history argument, Section 5](../gaussian-explainer/boolean-history.md) showed that differences of the operators of distinct reduced words, even after rational rescaling, are invertible. Its first shear is the same map as the one here. In the original coordinate basis $p,q,r$ we have $v=-p-q+r$ and $f=q-r$, so $h(p)=p+2(r-q)$ while $q,r$ are fixed.

This note computes the best scalar approximation **at each finite depth**. It also proves a stronger structural fact in the limit. For this particular shear $U$,
$$
 \boxed{\quad P(U)\text{ is bijective on }W
             \quad\text{for every }0\ne P\in\mathbb Q[t].\quad}       \tag{1}
$$
Every designated cut and every subspace generated from them in the allowed operations is a vector subspace over $\mathbb Q(t)$ when $t$ acts by $U$. Thus $U$ acts as a scalar over a larger field even though
$$
       \operatorname{rk}(U-\lambda I)=1 \quad(\lambda\in\mathbb Q).
$$
**One extra observation reverses this loss.** In [the reconstruction theorem](ONE-PROBE.md), a single fixed half-rank subspace has complementary images under every pair of rational functions of $U$ whose ratio is nonconstant. The observation consists of the image subspace. Its numerical rank alone stays constant.

These statements concern a specific realization. They give an obstruction to recovering an ambient rational operator, even up to a rational scalar, from its action on all of the prescribed cuts.

## 1. The two scales

At depth $N$ put $R=\mathbb Z/2^N\mathbb Z$, $E=\bigwedge^* R^3$, $M=E^{\otimes m}$, $D=8^m$. In the [seven-reading model](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/SEVEN.md) $m=2N^4$, and there are 168 copies of the module. All calculations apply separately and identically on each copy. Use the normalized rank
$$
              r_{N,m}(L)=\frac{\log_2|\operatorname{im} L|}{ND}
$$
on one copy, so the identity has rank one. The limit space $W$ is the [rational space of functions modulo negligible image](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/REALIZATION.md).

In the integral basis $v=(-1,-1,1), f=(0,1,-1), r=(0,0,1)$ take
$$
 h(v)=v+2f,\qquad h(f)=f,\qquad h(r)=r,\qquad
 U_{N,m}=(\bigwedge^*h)^{\otimes m}.
$$
The induced operator $U$ fixes each limiting weighted cut **as a subspace**. In any adapted basis the one-slot map is the identity modulo two. Every term changing at least $N$ tensor slots is zero, so for fixed weights $a$ the score can cross a threshold only in a strip of width at most $2(N-1)\|a\|_1/\sqrt m$. The [strip estimate](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/DIGITS.md#4-labels-and-arbitrary-weights) makes the mass of this strip tend to zero. The zero score is fixed exactly. The inverse obeys the same argument.

The diagonal action on tuples commutes with sums, intersections and images and preimages by rational matrices on the tuple indices. Isometry gives invariance of the rank closure of the generated family in every arity. None of this requires $U$ to fix individual vectors.

## 2. Exact finite distance

For every $N,m\ge1$, define
$$
 w_m(a)=\frac{\binom{2m+2}{m+1+2a}}{2\,4^m}
 \quad(a\in\mathbb Z),\qquad
 F_m(j)=\sum_{a\in 2^j\mathbb Z} w_m(a),
$$
with out-of-range binomial coefficients zero. The $w_m(a)$ form a symmetric probability distribution.

**Theorem.** Among all finite ring scalars, the identity attains the minimum. Its exact value is
$$
 \boxed{\quad d_{N,m}:=\min_{\lambda\in R} r_{N,m}(U_{N,m}-\lambda I)
  =r_{N,m}(U_{N,m}-I)
  =1-\frac1N\sum_{j=0}^{N-1} F_m(j).\quad}                         \tag{2}
$$
In particular
$$
 0\le 1-d_{N,m}-\frac{2-2^{1-N}}{N}
 \le w_m(0)=\frac{\binom{2m+1}{m}}{4^m}.
 \tag{3}
$$
The scalar in the minimum can depend on the stage. For $m=2N^4$ the distance is $1-2/N+O(N^{-2})$.

| Depth $N$ | Slots $m=2N^4$ | Minimum normalized rank |
|---:|---:|---:|
| 1 | 2 | 0 |
| 2 | 32 | 0.2499999999 |
| 4 | 512 | 0.5312499999 |
| 8 | 8,192 | 0.7503657675 |
| 12 | 41,472 | 0.8321332633 |
| 16 | 131,072 | 0.8738769328 |

These are evaluations of (2), rounded to ten decimal places. Section 7 describes a separate finite check.

### Reducing the tensor map to a homogeneous operator

A slot has four fixed one-dimensional summands and two shear planes, spanned by $v,f$ and $v\wedge r,f\wedge r$. After choosing the summand in each slot, a component with $s$ shear planes is the free module on square-free monomials in the **commutative** algebra
$$
        A_s=R[x_1,\ldots,x_s]/(x_1^2,\ldots,x_s^2).
$$
In the two planes the vectors $v,v\wedge r$ respectively correspond to $1$ and $f,f\wedge r$ to $x_i$. The action is multiplication by $\prod_i(1+2x_i)$.

Set
$$
             y_i=x_i\prod_{j<i}(1+2x_j).
$$
These elements square to zero. The substitution is invertible over the integers and over $R$ because its matrix on square-free monomials is triangular with diagonal one. Telescoping gives
$$
                 \prod_i(1+2x_i)=1+2\sum_i y_i.
$$
Thus $U_{N,m}$ in this basis is $I+2L$, where $L$ on each component multiplies by $\sum_i y_i$. It raises degree by exactly one.

For any constant $c$ the map $2L+cI$ has image length at least that of $2L$. To see this, filter the image by highest degree. Inputs of degree $t$ produce outputs of degree at most $t+1$, whose projection in degree $t+1$ contains the whole image of $2L$ from degree $t$. Add the log cardinalities of these successive quotients. Taking $c=1-\lambda$ proves the minimizing assertion of (2). It also proves the more general comparison
$$
      r_{N,m}(P(U_{N,m}))\ \ge\ r_{N,m}(a_d(2L)^d)                 \tag{4}
$$
for any integral polynomial of degree $d$ with leading coefficient $a_d$. Use the highest-degree outputs in degree $t+d$.

## 3. Counting the diagonal entries

The degree-$t$ part of $L$ in $s$ variables is the inclusion map from $t$-subsets to $(t+1)$-subsets. For $2t+1\le s$, the integral diagonal form has entries $t+1-i$ of multiplicity
$$
             \binom si-\binom s{i-1}\qquad (0\le i\le t).
$$
This is the adjacent-level case of Wilson's diagonal form. See [Ghorbani, Khosrovshahi, Maysoori and Mohammad-Noori, Corollary 3](https://arxiv.org/pdf/0709.3144#page=10). Higher levels follow by taking complements and transposing. The changes of basis are unimodular, so these diagonal forms work modulo every $2^N$.

**An elementary verification.** Call $A=\{a_1<\cdots<a_i\}\subseteq\{1,\ldots,s\}$ admissible when $a_j\ge 2j$ for each $j$. Let $[A]_t$ denote the sum of the basis vectors of all $t$-sets containing $A$. Those vectors for admissible $|A|\le\min(t,s-t)$ are an integral basis.

Indeed, induct on $s$, starting at zero. For $2t\le s$ and $t>0$ split the rows and columns according to whether they contain $s$. In the block on sets omitting $s$ the indexing bound is $\min(t,s-1-t)$, since when $2t=s$ no admissible set of size $t$ omits $s$. For admissible sets containing $s$ delete $s$ to obtain the basis at level $t-1$ on $s-1$ elements. The off-diagonal block going from such columns to rows omitting $s$ vanishes. The two diagonal blocks therefore give a unimodular matrix. Level zero is immediate. For $2t>s$ the complement map sends $[A]_t$ to $\sum_{B\subseteq A}(-1)^{|B|}[B]_{s-t}$. All subsets are admissible, so this is an invertible triangular change of the lower-level basis.

The number of admissible sets of size $i\le s/2$ follows by subtracting consecutive basis sizes. On these bases $L[A]_t=(t+1-|A|)[A]_{t+1}$, which proves the displayed diagonal form.

### Adding all components

Give an active component of degree $t$ in $s$ variables weight $u=2t-s$. The map $L$ sends weight $u$ to $u+2$. Across the whole tensor space the weight dimensions are
$$
 d_u=[z^u](4+2z+2z^{-1})^m
     =2^m\binom{2m}{m+u}.
$$
For $u\le-1$ the multiplicity of the positive integer $a$ as a diagonal entry on that grade is
$$
                d_{u-2(a-1)}-d_{u-2a}.
$$
Indeed the relevant subset size in a component is $i=t+1-a$, and summing the two binomial counts gives this difference. The grades $u\ge0$ contribute the same list as $-u-2$ by transpose and complement. Summing over $u\le-1$ and then $u\le-2$ telescopes. For $a\ge1$ the total multiplicity is
$$
 d_{2a-1}+2d_{2a}+d_{2a+1}
       =2^m\binom{2m+2}{m+1+2a}.
$$
Dividing by $8^m$ gives $2w_m(a)$. The remaining proportion $w_m(0)$ consists of zeros, since the sum of the binomial coefficients in either parity is $2^{2m+1}$.

One diagonal entry $2a$ loses $\min(N,1+v_2(a))$ bits of image length, with the loss $N$ at zero. This equals $\sum_{j=0}^{N-1}\mathbf1_{\{2^j\mid a\}}$. Averaging proves (2).

### The error estimate

The mass $F_m(j)$ is twice the probability that a binomial random variable with parameters $2m+2,1/2$ is congruent to $m+1$ modulo $2^{j+1}$. Expanding the congruence by roots of unity gives
$$
 F_m(j)=2^{-j}\sum_{b=0}^{2^{j+1}-1}
             \cos^{2m+2}\left(\frac{\pi b}{2^{j+1}}\right)
       \ \ge\ 2^{-j}.
$$
For the upper bound use symmetry and monotonicity of $w_m$ away from zero. With $l=2^j$, $l\,w_m(il)\le\sum_{a=(i-1)l+1}^{il} w_m(a)$ for every $i\ge1$. Therefore $F_m(j)\le w_m(0)+(1-w_m(0))/l$. Sum the geometric series to obtain (3). The central binomial estimate gives $w_m(0)\sim 2/\sqrt{\pi m}$.

## 4. Why the limit has a larger field of scalars

Let $P$ be a nonzero rational polynomial. Clear a fixed denominator, and let $a_d\ne0$ be the resulting integer leading coefficient. On finite modules the normalized kernel length of a product is bounded by the sum of the two normalized kernel lengths. This follows by mapping the product kernel through the right factor into the left kernel. Since $2L$ is conjugate to $U_{N,m}-I$, (4) implies
$$
  1-r_{N,m}(P(U_{N,m}))
      \le d(1-d_{N,m})+\frac{v_2(a_d)}{N},                       \tag{5}
$$
where the finite-stage polynomial denotes the cleared polynomial. This tends to zero whenever $N,m\to\infty$.

Here full rank proves actual invertibility because of the specific quotient used in the construction. A vector is represented by a sequence of functions. Functions whose image has normalized logarithmic cardinality tending to zero along the chosen ultrafilter represent zero. Write $A_N$ for the cleared polynomial operator at the stage, including all summands.

* **Injectivity.** The image size of a function $f_N$ is at most $|\ker A_N|$ times the image size of $A_N f_N$. Equation (5) makes the extra cost negligible.
* **Surjectivity.** An endomorphism of a finite module has equally large kernel and cokernel. From the output function subtract a chosen representative of each attained cokernel class. The correction is negligible by (5). The remaining function lifts pointwise.

Thus every nonzero polynomial gives a bijection after passing to the rational quotient. This proves (1) and defines an injective scalar action of $\mathbb Q(t)$ by $t\mapsto U$.

Let $S$ be any distinguished subspace in a fixed arity that is invariant under the diagonal action of $U$. Then $P(U)S\subseteq S$. After clearing denominators the image is again distinguished, represented by the stage images of the submodules representing $S$, since functions with those values lift pointwise. Its rank equals that of $S$ by (5), with the kernel estimate multiplied by the arity. In the distinguished lattice proper inclusion strictly increases rank. Hence $P(U)S=S$. The same holds for inverses and therefore for every nonzero rational function of $U$.

This step is essential. Invariance under an invertible map on an arbitrary infinite-dimensional vector space need not imply invariance under all polynomial inverses. Here it follows from the image and rank properties of this model.

## 5. A subspace the original shear moves as far as possible

For each fixed $l\ge2$, use the basis of Section 2 and take $S_l$ to be the distinguished limit of the span of all monomials of total degree divisible by $l$ in all components and summands. The degree counts one of the two upper positions of the shear planes, out of eight possible positions per slot. It therefore has distribution $\operatorname{Bin}(m,1/4)$ under uniform counting. Each residue class has limiting mass $1/l$, by the roots-of-unity filter since $|3/4+\zeta/4|<1$ for any root of unity $\zeta\ne1$.

The operator $U-I$ carries each residue subspace into the next and is invertible by (1). All have the same rank, so these inclusions are equalities. Consequently
$$
 W=\bigoplus_{j=0}^{l-1}(U-I)^j S_l
  =\bigoplus_{j=0}^{l-1}U^j S_l .
$$
The second decomposition follows by the invertible triangular binomial change on the list of $l$ inputs.

In particular $S_2$ and $US_2$ are complementary half-rank subspaces. For the symmetric subspace metric $\rho(A,B)=r(A)+r(B)-2r(A\cap B)$ this gives
$$
                  \rho(S_2,US_2)=1 .
$$
If $C$ is generated by the designated cuts or is a rank limit of such subspaces, then $UC=C$. Hence
$$
                  1\le \rho(S_2,C)+\rho(C,US_2)=2\rho(S_2,C).
$$
Zero attains equality. This is the **largest possible distance** to the generated family in arity one, since both zero and $W$ are available and $\min(r(A),1-r(A))\le1/2$.

This explains the two meanings of a quarter in the original paper. Its particular first-slot subspace $J$ really is at distance $1/4$ from the generated family. The operator estimate from that same block was a lower bound. The full operator distance to scalars is one, and a different subspace attains the maximal distance $1/2$ from the generated family.

## 6. Simultaneous extension to many independent scalars

The same argument works with a much larger scalar field. First, every distinguished subspace is already linear over the field $\mathbb Q_2$ of 2-adic numbers in this realization. A 2-adic integer acts by its successive residues on function values, preserving every stage submodule. A unit acts bijectively. Every nonzero 2-adic integer is a unit times a fixed power of two, and division by two holds in each rational subspace of the limit. This defines the field action. Estimates (4) and (5) work over $\mathbb Q_2$ after clearing a fixed power of two.

Now choose a collection of disjoint slot blocks at each stage, and let $U_i$ use the shear on block $i$ only. Each fixes all limiting cuts by the same strip estimate. Suppose the finitely many blocks under consideration have sizes tending to infinity. In the separate degree coordinates write $U_i=I+2L_i$. In a nonzero polynomial of the block operators take the lexicographically greatest exponent vector $a$ and coefficient $c$. On any homogeneous input the highest shift of the degree tuple is $a$ and the corresponding map is
$$
                          c\prod_i(2L_i)^{a_i}.
$$
Filtering the image by lexicographic order gives the same comparison as (4). Its normalized kernel length is at most
$$
              v_2(c)/N+\sum_i a_i(1-d_{N,m_i}),
$$
after clearing denominators, where $m_i$ is the size of block $i$. Unused slots only repeat the matrices. Thus every nonzero polynomial is invertible in the limit and preserves each generated subspace in both directions.

For a single family indexed by all infinite binary sequences, take $N$ blocks of $N$ slots each among the $2N^4$ slots. Name $2^{\lfloor\log_2 N\rfloor}$ of the blocks by the binary strings of length $\lfloor\log_2 N\rfloor$. A sequence $\omega$ uses the block named by its current prefix. Call the resulting limiting operator $V_\omega$. Any finite list of distinct sequences eventually uses distinct blocks. All the remaining slots together form another block whose size tends to infinity. Include the original all-slot shear $U$ as well. On the finite list the all-slot variable is the product of the selected variables and the remaining block variable. Substitution is injective on polynomials, since the exponent of the remaining variable recovers the original all-slot exponent.

It follows that the generated subspaces in every arity are simultaneously vector spaces over
$$
       \mathbb Q_2\big(t,(t_\omega)_{\omega\in\{0,1\}^{\mathbb N}}\big),
 \qquad t\mapsto U,\quad t_\omega\mapsto V_\omega .
$$
Each rational expression uses only finitely many variables. Distinct field elements act by operators whose difference is a bijection. Every nonzero field element preserves every generated subspace. This is a lower bound on the symmetry of the realization. It does not classify the whole stabilizer or require other realizations to have this field.

## 7. Evidence and scope

The original finite strip argument, the rational function-quotient construction and the later history argument are linked above. The [existing Lean proof map](https://github.com/graviterra/mathematics/blob/480c20a008b0c852f6f0cb61741406577847a319/preprints/gaussian-flags/seven-closure/FORMAL.md) describes the formalized seven-reading statements. The finite distance formula, polynomial argument, decompositions and simultaneous field extension here are **written proofs**. They have no new Lean replay or external peer review.

The finite calculation checked all $3{,}060$ cases with $1\le m\le6$, $1\le N\le8$ and every residue $\lambda\bmod 2^N$. It used the original tensor matrix in each component with $s$ active planes,
$$
 \begin{pmatrix}1&0\\2&1\end{pmatrix}^{\otimes s}-\lambda I,
 \qquad\text{multiplicity }\binom ms 2^s4^{m-s}.
$$
For reproducibility, an odd pivot can be cleared in its row and column by invertible operations, contributing $N$ bits at current depth $N$. If all remaining entries are even, divide them by two and reduce the current depth by one. Stop at zero depth or the zero matrix. Add the component image lengths with the displayed multiplicities and divide by $N8^m$. In all 48 depth and slot pairs the minimum was attained at $\lambda=1$ and agreed exactly with (2). For example $d_{8,6}=2037/4096$. The larger table in Section 2 uses the formula alone.

The conclusions apply to setwise preservation of the designated cuts and operations built from them. A measurement of a particular vector, an extra ambient subspace such as $S_2$, or the graph of an internal operator can distinguish actions that these tests cannot. There is no claim of pointwise fixation, of preservation of every subspace in the full ambient lattice, or of priority.
