# Graviterra | What the Gaussian observations recover about scalars

[Current checkpoint and verification levels](CHECKPOINT.md) · **Research notes on the seven-reading geometry** · [The checked argument](BRIDGE.md) · [Proof guide](INDEX.md) · [Formal checks and scope](formal/README.md)

The original shear $U$ fixes every limiting score cut. Its normalized rank distance from any rational scalar was first bounded below by $1/4$. The [finite calculation](../gaussian-shear-rank/README.md) improves the limiting distance to **one**, even allowing the best scalar at each depth. This raised a different question. Can the observations themselves distinguish a shear from ordinary scalar multiplication?

## The answer on the original space

**No.** Let $D$ consist of all the cuts, their finite rational constructions in every arity and their limits in rank distance. On the original rational function space $W$ there is an involution $J$ such that
$$
           J^{\times n}P=P\quad(P\in D_n),\qquad
           J U J^{-1}=M_c .
$$
Here $M_c$ is ordinary multiplication by a 2-adic number. The Lean theorem works for **all but countably many** ordinary $c$. The exact criterion uses the [local fields](formal/TetraStereo/Gaussian/ScalarLocalSelected.lean). Reducing that criterion to transcendence over the single visible field $B$ below uses additional hypotheses. See the [scope of the reduction](CHECKPOINT.md). The same $J$ commutes with the 168 original binary frame permutations. Every observation stays in exactly the same place.

In the original arithmetic table $M_c$ commutes with every operator whose graph is in the table. Another such operator takes $U$ to $U^3\ne U$ by conjugation. Thus $J$ must change the ambient arithmetic table. In the transported table the very same $U$ is an ordinary scalar. This proves that the assignment of that role depends on the realization. There is no conflict with the distance calculation. The conjugating map is rational linear and need not be $\mathbb Q_2$-linear.

* [The short proof](DIRECT.md) evaluates a two-variable observation at a square of rational pairs. Averaging in either order gives the same rank, even after exchanging the shear and the ordinary scalar.
* [Conjugacy](CONJUGACY.md) proves the theorem by matching finite tests and then extending partial matches of vectors.
* [Lifting](LIFTING.md) arranges that the two scalar fields commute and meet precisely in the part of $\mathbb Q_2$ algebraic over $B$.
* [Simultaneous symmetry](SYMMETRY.md) realizes **every permutation of continuum many** such fields by a group action, keeping the same observations and frame maps. The original shear and all independent block shears can be assigned in advance to transcendence bases of these fields.

## What is intrinsic

The chamber description in this section is a written argument. Its decomposition hypotheses are separate from the checked exchange theorem.

Write $A$ for the rational operators with graphs in $D$. On a faithful complete model let $E_D$ consist of the rational maps preserving every label by inclusion on tuples. Define $E_{\rm cut}$ using just the original weighted cuts. These rings include maps whose graphs are not labels. The completed geometry recovers
$$
 E_D'=A,\qquad Z(E_D)=Z(A)=L^0(X,\mu;B),\qquad
                         \mathbb Q\subseteq B\subseteq\mathbb Q_2.
$$
Here the prime denotes the commutant, $Z$ the center, and $L^0$ measurable functions modulo equality almost everywhere. The space $X$ records the three ordered limiting highest weights. The coefficient field $B$ consists of those ordinary constants whose multiplication graphs belong to $D$. It is common to the chamber and countable. Whether $B=\mathbb Q$ is a separate [arithmetic question](EXACT.md).

For raw cuts the center consists of those same functions admitting a representative locally constant on a conull open set. In particular the raw central projections are exactly the events with a representative of null boundary. The completed center has all measurable events. Any division ring of invisible operators carried into itself by **every** observation-preserving automorphism is central and fixed pointwise. See [reconstruction](BICOMMUTANT.md), [constant coefficients](COEFFICIENT-CUTS.md) and [automorphisms](ORBITS.md).

## When existence depends on the vectors

A faithful model realizes the same named subspaces, operations and ranks. In the next table, completeness of a model means that arbitrary meets are literal and the **vectors** are complete for the metric given by the rank of their least supporting label. The diagram of labels is rank complete throughout. Actions are unital and rational linear. A field acts invisibly if every nonzero element preserves all specified subspaces setwise.

| Models quantified over | Observations to preserve | Characteristic-zero fields acting invisibly in every such model |
|---|---|---|
| All faithful models | Raw cuts or all of $D$ | [Exactly those embeddable in $B$](UNIVERSAL.md) |
| All complete models | Raw cuts | [Exactly those of size at most continuum](RAW-SIZES.md) |
| All complete models | All of $D$ | [Exactly the countable fields](MULTIPLICITY.md) |
| All complete models | All of $D$, with field graphs required in a ranked extension | [Exactly those embeddable in a finite extension of $B$](ODOMETER.md) |

There is a concrete way to tell the original complete realization from others of the same rational dimension. On a faithful complete model $V$ of size at most continuum,
$$
 V\cong_D W
 \quad\Longleftrightarrow\quad
 \exists T\in E_D(V)\ \ \forall a\in A,\quad T-a\ \text{is bijective}.
$$
The original $U$ passes this test. On the regular model $V=A$, any $T\in E_D(V)$ agrees at the nonzero vector $1$ with the old operator of left multiplication by $T(1)$. This model fails the test, although its **raw** cuts are isomorphic to those on $W$. See [the unary criterion](UNARY.md) and [classification on raw cuts](RAW-SIZES.md).

## How much can one recover after naming the shear?

Let $f=p/q\in B(t)$ be nonconstant, in lowest terms and of degree $d=\max(\deg p,\deg q)$. Allow arbitrary old labels and auxiliary variables. Count each use of the graph of $U$ in a finite construction. With an integer budget $h\ge 0$, the [sharp approximation law](DEGREE.md) for total operators is
$
        \min_{\mathrm{cost}(\Gamma_T)\le h}
            \operatorname{rk}(T-f(U))=\max(0,1-h/d).
$
For example, three uses recover $U^7$ on at most $3/7$ of the input rank, and that much is attainable. The proof compares the $d$ preimages of a generic value of $f$. Each unit of agreement on one branch has to be paid for on all $d$ branches. Conversely one can encode $d$ successive inputs on a smaller summand into the available $h$ coordinates.

The calculation detects a difference between generating an object and fixing it by symmetries. Name only $U^3$. Finite constructions and even their rank limits cannot recover $U$. Some vector automorphisms keep the old labels and $U^3$ fixed while moving $U$. Yet **every automorphism of the entire enlarged ranked diagram** fixing the old labels and $U^3$ fixes $U$. In that diagram the available substitutions are fractional linear over $B$, and the only cube root of unity in $\mathbb Q_2$ is 1. For $U^2$ the substitution $U\mapsto -U$ remains. See [the three closures](STABILIZERS.md#4-the-three-closures-for-hidden-scalars), [the vector argument](PARAMETER-RIGIDITY.md) and [the exact operator ring determined by intersections](QUOTIENT.md).

Finally, knowing all finite inclusions involving a proposed external operator does not in general determine its orbit on the vectors. [The orbit criterion](INJECTIVE.md) gives the additional hypotheses, and [the counterexamples](RESOLVENT-DEFECT.md) exhibit $2^{\mathfrak c}$ distinct orbits with identical finite tests.

## Reading the evidence

The [Lean package](formal/README.md) includes an independently replayed proof of the exchange on the original space. The [checkpoint](CHECKPOINT.md) lists additional results and distinguishes replayed proofs, compilation checks, conditional results and drafts. The [proof guide](INDEX.md) collects the written arguments. No claim of priority is made.
