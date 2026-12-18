# Four exchanges force an error of at least one half

**The bound survives correlations between the inclusion bits.** A natural way to change the [four-direction construction](../four-directions/FOUR.md) is to keep only certain exterior degrees, give some degrees more copies, or score the same count differently in each degree. This can destroy the independent-bit law behind the Walsh calculation. The same sharp bound still holds. Four comparisons of positive frame totals suffice, and they can be chosen before the scores are known.

## The model and the claim

A binary frame consists of three independent vectors in the three-dimensional vector space over the field with two elements. A line consists of the three nonzero vectors in a binary plane. In each slot $j$ fix a finite-dimensional rational space $V_j$ and a subspace $A_{p,j}$ of dimension $m_j>0$ for each nonzero binary point $p$. Require each outside point to meet the entire span of a line trivially. In particular any two point spaces sum directly, as do the three spaces of a frame. The zero and nonsingular pairings in the four-direction model imply this hypothesis.

Take any nonempty finite direct sum of spaces

$$
\bigotimes_j \Lambda^{k_j} V_j, \qquad 0\le k_j\le\dim V_j.
$$

The list of degrees can be repeated, and the multiplicities need not factor across slots. Call a summand, including its copy index, a sector. In a basis adapted to a point, let $a_j$ count how many factors in a wedge monomial come from $A_{p,j}$. Within sector $b$ use a common real score $f_b((a_j)_j)$ for every point. It may be any coordinatewise nondecreasing function. Thus upper score cuts are intrinsic. Changing the adapted basis can only increase the counts of a term, and the inverse change gives equality of the cuts. In a frame use one basis displaying all three point spaces in each slot and sum their scores.

Probabilities are dimensions divided by the **whole** dimension. Equivalently, pick a sector proportionally to its dimension, then pick a uniform subset of size $k_j$ of the basis positions in each slot, independently across slots conditional on the sector. Assume the three point scores of a frame are independent with variance one under the whole law. The score distribution in any other frame is identical. No independence conditional on the sector is assumed.

For two frame totals use their mean squared difference in a basis adapted to both total flags. Let $D$ be the maximum of these errors, optionally including comparisons of negative totals as well. Then

$$
D\ge \tfrac12.
$$

This lower bound needs no further matrix independence assumption. The full exterior algebra in the four-direction example attains equality with exact signed matrix independence. The proof below concerns count-based flags. It leaves general rational flags open.

## 1. Four lines cover a point's dimension

Suppress the slot and write $m=m_j$. For a line $L=\{p,q,r\}$ put

$$
e_L=\dim(A_p+A_q+A_r)-2m.
$$

Equivalently, $e_L$ is the codimension inside $A_p$ of the vectors belonging to $A_q+A_r$. Choose a binary basis $x,y,z$ and put $d=x+y$, $e=x+z$, $f=y+z$, $g=x+y+z$. Use the same four lines in every slot. The [four-error inequality](../four-directions/FOUR.md#the-linear-constraint) is

$$
m\le e_{gdz}+e_{gey}+e_{gfx}+e_{dxy}.
$$

Indeed, require a vector $v$ of $A_g$ to belong to $A_d+A_z$, $A_e+A_y$ and $A_f+A_x$. In the first decomposition require its $A_d$ component to belong to $A_x+A_y$. These four linear restrictions cost at most the indicated codimensions. The last restriction puts $v$ in $A_x+A_y+A_z$. Write $v=X+Y+Z$ there. The first decomposition now has $A_d$ component $X+Y$. The second must have $A_e$ component $X+Z$, since $A_y$ misses $A_e+A_x+A_z$. Similarly the third has $A_f$ component $Y+Z$. Thus $2v$ belongs to the line span $A_d+A_e+A_f$ and to $A_g$, so $v=0$ over the rationals. This proves the inequality.

## 2. A comparison costs at least one exchange

For each of these four lines, in any fixed order $p,q,r$ of its points, choose a common outsider $z'$ and compare the frames $(p,q,z')$ and $(r,q,z')$. Write $D_L$ for this error. In each slot pass to the associated grading by the number of factors in $A_q$, then by the number in the image of $A_{z'}$ modulo $A_q$.

Here is why this gives a lower bound. At each grading step the dimension of every cut stays the same. The graded space of an intersection embeds in the intersection of the graded spaces. Consequently the joint mass above any two thresholds can only increase. Shift both totals by a common constant to be nonnegative and sum these joint masses times the successive threshold increments in both coordinates. Their product expectation can only increase. Their individual second moments stay fixed, so the squared error can only decrease.

On either side the two common spaces and the third point sum directly. A basis adapted to those three spaces exhibits the grading just described, with the same counts on its graded monomials. In the quotient by $A_q+A_{z'}$ the two other point spaces have dimension $m$ and intersect in dimension $m-e_L$. Indeed $A_{z'}$ misses the entire line span. Display that intersection and the two complements in one basis. Now both totals split together, the $q,z'$ terms cancel, and the remaining scores differ by replacing exactly $e_L$ of the $m$ positions in this slot. This works in every slot simultaneously and preserves the sector index.

To compare the four lines on the same probability space, designate $m_j$ reference positions and $m_j$ disjoint replacement positions in each slot. Pair them by any fixed bijection. For a set $A$ of those pairs let $U_A$ act on functions of the masks by swapping the two bits in each chosen pair. Write $F$ for the score of the reference positions and

$$
c(A)=\mathbb E[(F-U_AF)^2].
$$

The mask law within each sector is invariant under every permutation of positions in each slot. Thus $c(A)$ depends only on how many pairs are selected in each slot. The graded calculation gives $c(A)\le D_L$ whenever $A$ uses exactly $e_{j,L}$ pairs from slot $j$. No replacement bit is required to be independent of the bit it replaces.

## 3. Two identities for exchanges

All the swaps are measure-preserving commuting involutions. For a fresh pair $i$ outside $A$, write $U_i$ for its swap. Expanding the squares gives

$$
c(A\cup\{i\})-c(A)
=\mathbb E[(F-U_iF)\, U_A(F-U_iF)]\ge0.
$$

For each mask, both differences have the sign of the reference bit at $i$ minus its replacement bit, or are zero. The other swaps leave those two bits untouched. This is where monotonicity enters.

For disjoint $A,B$ there is also an exact identity

$$
c(A)+c(B)-c(A\cup B)
=\tfrac12\mathbb E[(F-U_AF-U_BF+U_AU_BF)^2]\ge0.
$$

This follows by expanding and using the same symmetries. It needs no monotonicity.

## 4. The four comparisons suffice

Partition the reference pairs into four sets $A_L$, one per indicated line, assigning at most $e_{j,L}$ pairs from slot $j$ to $A_L$. This is possible separately in every slot by the four-error inequality. Enlarge each set separately to its exact capacities when applying the graded bound. Monotonicity gives $c(A_L)\le D_L$.

Swapping **all** pairs replaces a whole support by a disjoint one in every slot. By exchangeability, the old and new scores have the joint law of two members of a frame. They are independent, identically distributed and of variance one. Therefore

$$
2=c\left(\bigcup_L A_L\right)\le \sum_L c(A_L)\le \sum_L D_L\le 4D.
$$

[Lean source](lean/TetraStereo/Combinatorics/FourCuts.lean) covers the rational subspace inequality and the exchange calculations under their stated hypotheses. The exterior grading, identification of the probability law, and allocation of swaps to slots are written arguments.
