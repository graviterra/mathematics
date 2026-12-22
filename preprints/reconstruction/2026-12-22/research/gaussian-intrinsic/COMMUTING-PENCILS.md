# A single sign chart has the universal ranks of a five-by-two Manin matrix

**Graviterra · Gaussian flags · Written proof**

This extends [the two Pascal letters](FREE-PASCAL.md) to a full chart of [the four-chart theorem](DIVISION-CHARTS.md). The ordinary substitutions are now subject to explicit quadratic equations. They use no arithmetic limits.

Fix one sign chart and use the letter with $\alpha=\beta=0$ and endpoint $r=0$ or $1$ in the notation of [the encoded line](TWISTS.md). Conjugate back by the one common sign operator. There are three types of factors.

* For each distinct nonconstant factor $e$ independent of $z$, write $C_e$ for the lower letter. The upper letter is zero. For $e=1$ set $C_e=1$.
* For $z$ the endpoints are $0,1$.
* For each of the five factors
$$
                    1+z,\qquad -y-xz+\delta z+\epsilon
                    \quad(\delta,\epsilon\in\{0,1\})
$$
write $A_i,B_i$ for its two endpoints in order. The signs in these polynomials refer to the original lifted factors, before the substitution on the encoded line.

These conventions are in limiting rank. Each $C_e$ is a unit commuting with all the letters. Indeed multiplication by its encoded power shifts exponents by at most $O(L^2)$ on an interval of length $M=L^3$, giving the endpoint commutation estimate. A lowest unit coefficient gives a unit minor on all but $O(L^2)$ positions. The other $\alpha,\beta$ in each chart multiply the corresponding letters by $C_x^{-\alpha} C_y^{-\beta}$ up to the same endpoint errors, using the evenness of $L$.

**Theorem.** For every fixed polynomial matrix $P$ in these symbols over $\mathbb Q_2$, allowing negative powers of $C_e$, its chart rank is
$$
   \boxed{\quad r(P)=\sup_{d\ge1}\ \sup_{\text{admissible substitutions}}
                         \frac1d\,\operatorname{rank}P(C,A,B) .\quad} \tag{1}
$$
Here the substitutions are $d$ by $d$ matrices over $\mathbb Q_2$, the $C_e$ are invertible and commute with every matrix in the list, and the five matrix pencils commute **with one common indeterminate $u$**,
$$
                   [A_i+u B_i,A_j+u B_j]=0
                                     \qquad\text{for all }i,j.       \tag{2}
$$
For a rational $P$ the same supremum is obtained using rational matrices alone. One can even require the $C_e$ to be scalars. Thus (1) determines all the identities of a single chart by concrete characteristic-zero matrices. In particular $[A_i,B_j]$ need not vanish separately, since the middle coefficient of (2) imposes only $[A_i,B_j]=[A_j,B_i]$.

Equivalently, the five rows $(A_i,B_i)$ form a **column Manin matrix** in the convention of [Chervov and Falqui](https://arxiv.org/abs/0711.2236). The defining relations and the normal form for the abstract algebra are established mathematics. What we prove here is that the Gaussian chart realizes exactly that algebra, with independent central variables, and gives the supremal normalized finite-matrix rank for every polynomial matrix over it.

## 1. Homogeneous ranks by ordinary polynomial equations

Use the free weight group on the $e$, on $z$ and on the five factors $f_i$. The degrees of $A_i,B_i$ are $f_i,f_i/z$. The $C_e$ have degrees $e$. First take a homogeneous matrix with entry degrees $a_j^{-1}b_k$ in row $j$, column $k$. In both the chart and the admissible substitutions all $C_e$ may be set to one for this calculation by invertible row and column changes.

Choose distinct nonzero ordinary rational numbers $c_i$. For each positive integer $q$ define $A_i^{(q)},B_i^{(q)}$ by multiplication by $(1+c_i t)^q$ and extraction of the lower and upper intervals of length $q$. These are admissible. Indeed multiplication on all polynomials, in blocks of length $q$ with block variable $u=t^q$, is exactly the matrix pencil $A_i^{(q)}+u B_i^{(q)}$, so these pencils commute. For any homogeneous $P$,
$$
       r(P)=\lim_{q\to\infty}
                    q^{-1}\operatorname{rank}P(1,A^{(q)},B^{(q)}). \tag{3}
$$

Here are details of the homogeneous comparison, including the precise constant equation system used below. Write a kernel system with individual word steps, retaining both outputs in
$$
                 F_i^q v=v_0+t^q v_1,\qquad F_i=1+c_i t .
$$
All slots have length $q$ before transport. As in [the Pascal comparison](FREE-PASCAL.md#1-the-homogeneous-test), a slot of weight $z^a\prod_i f_i^{b_i}$ is multiplied by $t^{qa}\prod_i F_i^{qb_i}$, with a single common translation chosen to make all exponents nonnegative. At a step with input multiplier $H F_i^q$ use $H$ and $Ht^q$ on the two outputs. This gives constant equations with coefficient kernel $E$ and weighted slot domains. Denote the lists of slot exponents by $a,b_i$. Put $c=a+\sum_i b_i+\mathbf 1$. By the [ordinary Wronskian formula](WRONSKIAN.md) the kernel dimension divided by $q$ tends to
$$
        \max_{W\subseteq E}
              \left(-H_W(a)-\sum_i H_W(b_i)-H_W(-c)\right),         \tag{4}
$$
where $H_W(v)$ maximizes the coordinate weight sum over restriction bases of $W^*$.

For the actual chart use the polynomial choice of $L$ in [the two-size comparison](TWISTS.md). Replace each encoded factor by the lift with unit-separated distinct roots as in [the lift calculation](TWISTS.md#5-separated-lifts-for-equal-weight-quotients). This preserves homogeneous ranks. The replacement multiplies each occurrence of the factor by a common invertible symbol up to zero rank error, and the powers of each symbol cancel by row and column rescaling. Each lifted factor has degree $L^2$ or $L^2+1$. Its $L$th power on a length $M$ input may produce one extra tail past degree $2M-1$ with at most $L$ positions. Requiring that tail to vanish at each step costs at most $L/M$ in normalized rank per occurrence. With this harmless tightening one uses exactly the constant equations above, replacing $t^q$ by $s^M$ and $F_i^q$ by the respective lifted powers.

The [six-place calculation](DIVISION-CHARTS.md#2-six-places-suffice-for-the-homogeneous-calculation) now gives (4) for the chart kernel as well. To recall why, the five factor polynomials and $s^{L^2}$ have pairwise common root multiplicity of total size $O(L)$ modulo two. They are pairwise distinct linear polynomials in $z$ over the binary function field in $x,y$, so each pair's determinant after $x=s,\ y=s^L$ is nonzero of degree $O(L)$. Counting their $L$th powers, dropping common root overlaps changes the costs by $O(L^2)$, uniformly in $W$. The remaining total orders per factor are $M+O(L^2)$, and the degree ceilings are $Mc+O(L^2)$. The [uniform Wronskian estimate](TWISTS.md#6-the-one-variable-estimate-with-a-growing-number-of-places) applies with $O(L^2)$ places, fixed equations and $\log M=o(N)$. This proves the comparison of kernels and hence (3).

## 2. Every admissible substitution gives a lower bound on chart rank

For a homogeneous test use (4). We may assume all $A_i,B_i$ invertible and the five determinant polynomials $\det(A_i+uB_i)$ pairwise relatively prime. Indeed add scalar multiples of the identity to the $B_i$ to make them invertible. Then perturb the $A_i$ similarly and successively avoid the finitely many roots of the earlier determinants, including zero among the forbidden values. At each step the exceptional scalar set is finite by the monic determinant in the perturbation parameter. These perturbations preserve (2), and can additionally preserve the nonvanishing of a chosen maximal minor of the test at each step.

Replace $F_i^q$ above by
$$
                         G_i(t)=A_i+t^q B_i .
$$
The steps now implement the given pair on each of the $q$ coefficients. The $G_i$ commute by (2) so the same transport works. In a slot the transported domain has degree ceiling $q c_j$ exclusive. It consists, under this ceiling, of precisely the vectors divisible by $t^{q a_j}$ and in the images of every $G_i^{b_{ij}}$ on polynomial vectors. To verify the intersection assertion, for two commuting factors $P_1,P_2$ with coprime determinants use a Bézout combination of those determinants on a vector in both images. Each term belongs to the product image, since $\det P_i$ maps all polynomial vectors into the image of $P_i$ and the factors commute. Iterate. The degree assertion follows from invertibility of the leading matrices.

Now apply the [matrix polynomial dimension count](FREE-PASCAL.md#2-any-matrix-pair-supplies-the-opposite-inequality-on-kernels). The nested image conditions for factor $i$ have codimensions $d q b_{ij}$ by polynomial division. On coefficient columns in $W\subseteq E$ they therefore cost at most $d q H_W(b_i)$ dimensions by the greedy restriction basis. The degree and zero conditions give the same counts as in that calculation. The substituted kernel has dimension at least $dq$ times (4), and it is exactly $q$ copies of the ordinary substituted kernel before transport. Hence the chart rank dominates the normalized rank of every admissible substitution on every homogeneous test.

## 3. Passing to all words

Clear any central negative powers by one common unit. Write $P=\sum_{g\in E_0}P_g$ by weights. Use the homogeneous convolution
$$
              C_D=(P_{\delta^{-1}\sigma})_{\delta\in D,\ \sigma\in DE_0}.
$$
For increasing boxes $D$ in the free weight group, the [chart block bounds](DIVISION-CHARTS.md#4-every-nonzero-graded-sum-is-a-unit) give
$$
                  |D|r(P)\le r(C_D)\le |DE_0|r(P).                 \tag{5}
$$

On any ordinary substitution define $P(Z)=\sum_g Z^gP_g$ in commuting Laurent variables indexed by the free generators. This is precisely the family of substitutions scaling $C_e$ by $Z_e$, $A_i$ by $Z_{f_i}$ and $B_i$ by $Z_{f_i}/Z_z$. All these changes preserve admissibility, and rational nonzero scalings suffice to attain the generic Laurent rank since the rational numbers form an infinite field. Write $h$ for that generic ordinary rank. Then
$$
                |D| h\le \operatorname{rank} C_D\le |DE_0|h .       \tag{6}
$$
Indeed take $h$ independent rows of $P(Z)$ over the rational function field. Their $|D|$ translates are independent over the constants. Conversely projection of the rational row space onto some $h$ coordinates is injective, and on these coordinates all translated rows have support in $DE_0$. These are precisely the rows of the convolution in the Laurent monomial basis.

For a given admissible substitution, Section 2 applied to $C_D$ and the lower bound of (6) give $r(C_D)\ge |D|\,\operatorname{rank}P(C,A,B)/d$. Letting boxes grow in (5) gives one direction of (1). Conversely (3) applied to $C_D$ and the upper bound of (6) show $r(C_D)$ is at most $|DE_0|$ times the supremum in (1), even using just the rational models of Section 1 with rational weight rescalings. Use (5) again to conclude. This proves (1), including the claimed restrictions on the substitutions. $\square$

**Scope.** Equations (1) and (2) describe each separate chart by a universal test on finite matrices. They give no common substitutions between different charts. In particular a joint extension requiring every nonzero polynomial to have rank one fails by the [fractional-rank example](DIVISION-CHARTS.md#5-two-charts-already-give-fractional-rank).

## 4. Exact presentation and a normal form

Let $k$ be a subfield of $\mathbb Q_2$. The polynomial algebra of one chart over $k$ with the $C_e$ inverted is exactly
$$
     k[C_e^{\pm1}: e]\ \otimes_k\
       k\langle A_i,B_i:1\le i\le5\rangle/
       \left([A_i,A_j],[B_i,B_j],[A_i,B_j]+[B_i,A_j]\right)_{i,j}.
                                                                    \tag{7}
$$
Indeed (1) implies all the displayed relations. Conversely a nonzero polynomial class has a nonzero specialization at some nonzero rational values of the $C_e$, since one can first apply a linear functional to the coefficient space to obtain a nonzero Laurent polynomial. The remaining algebra in (7) is graded by total word length. Truncate it above the degree of the given polynomial. The quotient is finite-dimensional, and the left regular action of its generators satisfies (2) and detects the polynomial on the vector $1$. Equation (1) now implies the polynomial was nonzero in the chart.

For clarity we give the two-column calculation of the irreducible-word basis of [Foata and Han, Theorem 1](https://arxiv.org/abs/math/0603463). Use all words avoiding the substrings
$$
                    A_i A_j,\quad B_i B_j,\quad B_i A_j
                           \qquad (i>j).
$$
Sort the first two types of adjacent descents, and for the third use
$$
                 B_i A_j\ \longmapsto\
                         B_j A_i+A_j B_i-A_i B_j .
$$
These replacements strictly decrease words of the same length in lexicographic order with all $A$ before all $B$ and each family in increasing order. Disjoint replacements commute. Overlapping adjacent descents within one family sort uniquely. On $B_i A_j A_k$ with $i>j>k$ both orders reduce to
$$
    B_k A_j A_i+A_k B_j A_i+A_k A_j B_i-A_i B_k A_j-A_k A_i B_j .
$$
The case $B_i B_j A_k$ follows by reversing words, interchanging $A,B$ and replacing each index $h$ by $6-h$, which preserves the rules. Induction in the decreasing word order thus gives one normal form per word and makes each relation in any context reduce to zero. Linear extension proves the asserted basis.

## 5. The center, including individual fractions

In the chart division ring, take two polynomials $P,Q$ from (7) with $Q\ne0$. If $PQ^{-1}$ commutes with the chart, then
$$
                         PQ^{-1}\in k(C_e:e).                     \tag{8}
$$
The same holds for $Q^{-1}P$. In particular the center of (7) itself is exactly the Laurent polynomial ring in the $C_e$.

Indeed centrality implies $P W Q=Q W P$ for every word $W$. Use
$$
                         W=A_5^r B_1^r
$$
where $r$ exceeds the lengths of all normal words in $P,Q$. For any two such normal words $u,v$ the concatenation $uWv$ is already normal. At the left joint the next index is maximal, and at the right joint the last index is minimal. Furthermore it uniquely determines $u,v$, since the transition from at least $r$ consecutive $A_5$ to at least $r$ consecutive $B_1$ occurs at just one position. Comparing coefficients gives $p_u q_v=q_u p_v$ on all pairs. Thus $P,Q$ are proportional over the fraction field of the central Laurent polynomial ring. This proves (8). Taking $Q=1$ proves the polynomial-center statement.

This argument for individual fractions does not assume that the polynomial algebra is an Ore domain. It makes no assertion that every matrix inverse expression can be written with one scalar denominator.
