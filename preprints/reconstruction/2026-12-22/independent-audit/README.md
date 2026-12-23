# Graviterra · An independent two-parity proof at indices two through six

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

**Finite result.** Under all geometric hypotheses of Paper 4, §23, no simple top of index 2 through 6 occurs at a last-blocked budget of at most 29. Simplicity means four edges through the top. The hypotheses include emptiness of the lattice hull, parity coverage and extremality of each normalized contact ray.

A single missing parity rules out 1,023 residual tops. A pair of incompatible parities rules out the last five. No complete contact assignment has to be searched.

## The reduction

Use the negatives of the four primitive edge vectors from the top as axes. Write \(p\) for the lattice index and scale the coordinates by \(p\). Let \(Q\) be the top, \(g=Q-v\) a contact deficit, \(A_i=Q-p e_i\) the anchors, \(|x|\) the coordinate sum and \(M=|Q|-p\). The lattice now contains \(p\mathbb Z^4\). The coefficients \(w_i\) of the original cost in the unscaled axes are positive integers. Thus \(w\cdot A_i\le29p\).

The deficits are nonnegative. Two distinct contact deficits add to at most \(Q\) coordinatewise by applying descent to the sum of the two contacts. This gives \(Q_i\ge p\). Equality would make all contact deficits except \(p e_i\) have zero coordinate there, contradicting the eight odd parity classes for the primitive coordinate functional. Comparing each nonaxis deficit with every scaled axis gives \(g_i\le Q_i-p\). All anchors are positive, so \(M\le29p\).

The quotient by \(p\mathbb Z^4\) has order \(p\). Every nonzero residue has least-coordinate sum greater than \(p\) by emptiness of the reflected simplex with vertices zero and the scaled axes. At orders 2 through 6 the only possible noncyclic case is order four with two independent half vectors. Each has at least three nonzero coordinates, so their difference has at most two. This violates the same simplex condition. Thus \(\Lambda=p\mathbb Z^4+\mathbb Za\).

Select the lexicographically least sorted generator in each unit orbit. The 30 selected rows all have an entry equal to one. Within coordinates with equal \(a_i\), sort \(Q_i\) in increasing order. Every residue \(f=ka\bmod p\) starts at \(u_i=p+f_i\) when \(f_i>0\), and \(u_i=2p\) otherwise. Enumerate \(Q=u+pt\) with \(t\ge0\) and \(|t|\le\lfloor(30p-|u|)/p\rfloor\). This gives 140 base rows before taking shifts.

**Price test.** If \(|a|\not\equiv0\pmod p\), the all-ones cost fails integrality. Some coefficient \(w_j\) is at least two. Taking any anchor \(A_i\) with \(i\ne j\) gives \(29p\ge M+Q_j\). Reject when \(|Q|+\min Q_i>30p\).

## The fractional anchor cell

The transform \(W(y)=|y|Q-My\) sends \(A_i\) to \(pM e_i\). The half-open anchor parallelepiped has transformed lattice points given by least representatives of the group generated modulo \(pM\) by \(pQ\) and \(|a|Q-Ma\). This follows by mapping the generators of \(\Lambda\) and adding or subtracting whole anchors. A breadth-first traversal generates the group. Its size is \(M\) since the determinant of the anchor matrix has magnitude \(p^3 M\) and the covolume of \(\Lambda\) is \(p^3\).

For every nonzero point \(z\) of that group, put \(r=|z|/p\) and \(y=(rQ-z)/M\). A point on just one axis would give a proper fractional lattice multiple of an anchor, contradicting primitivity. Otherwise the point is a mixed combination of anchors. It is strict for every exposing form, so descent forces \(y\ge Q\). Equivalently \((r-M)Q_i\ge z_i\) for every \(i\). Reject any violation, in particular \(r\le M\).

## One more ray

If \(y\) is strict for all exposing forms, then \(x=y-Q\ge0\) and \(x\) dominates the deficit assigned to its own parity. Indeed the descent expansion of \(x\) is a sum of deficits with coefficients \(1,2,4,\ldots\). Only the first survives modulo \(2\Lambda\). This applies to each surviving anchor point, each sum of different anchors and each mixed point below.

For a proposed deficit \(g\) write \(v=Q-g\) and \(h=W(v)\). Reject \(h\ge0\) by extremality. For every \(j\) with \(h_j<0\) and every nonzero cell point \(z=W(y)\), put
\[
 \lambda=(z_j-pM)/h_j,\qquad L_i=\left\lfloor\frac{z_i-\lambda h_i}{pM}\right\rfloor.
\]
Then \(Y=y-\sum_i L_i A_i\) is a lattice point and \(W(Y)-\lambda h\) has all entries in \([0,pM)\). If that remainder is nonzero, \(Y\) is a positive combination of \(v\) and at least one anchor. Apply the same first-digit inequality to \(Y-Q\). The integer arithmetic uses positive denominator \(-h_jpM\) for the floors and performs no rounding of real numbers.

For each parity class enumerate all possible deficits in the box. Remove any violating a necessary bound given by an anchor mixture, its own proposed digit or a fixed digit. For each surviving candidate, retain upper bounds that it imposes on every other parity class. Five tops have at least one candidate per class. For each of these five, a pair of classes has no compatible choices.

## Exact counts

The script applies the anchor test before the price test. The two middle columns count first rejections.

| Index | Generators | Tops | Anchor cell | Price | One class | Two classes |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 9,051 | 8,652 | 75 | 320 | 4 |
| 3 | 4 | 57,611 | 57,285 | 56 | 269 | 1 |
| 4 | 5 | 126,513 | 126,336 | 25 | 152 | 0 |
| 5 | 10 | 467,240 | 467,118 | 21 | 101 | 0 |
| 6 | 9 | 474,621 | 474,425 | 15 | 181 | 0 |
| **Total** | **30** | **1,135,036** | **1,133,816** | **192** | **1,023** | **5** |

Run `python3 -SB index_audit.py` with Python 3.10 or later and compare standard output with [the log](index_audit.log). Each solo or paired line gives the index, four generator coordinates, four top coordinates and the queried parity slots. The [script](index_audit.py) imports no prior search code. It uses the first unit entry of the generator as pivot. The Lean residual project moves that entry into second position by a simultaneous swap of the first two coordinates when needed. It verifies the exclusions against a more generous candidate box without relying on Python's candidate reductions.

The audit is independent of the earlier 113,500-table computation. The formal packages record their own statements. Extending the conclusion to larger indices or nonsimple tops remains a separate question.

## Comparing the two enumerations

From this directory, compare the checker output with [the reconciliation log](reconciliation.log) using an exact checkout of [the proof sources](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499).

```sh
proofs=$(mktemp -d)
git clone --quiet https://github.com/graviterra/reconstruction-proofs.git "$proofs"
git -C "$proofs" checkout --quiet --detach 654c1c689c39da5369dfa3bb295b27db235e8499
python3 -SB verify_census.py "$proofs" --audit index_audit.log
```

The [checker](verify_census.py) reconstructs the original packed data from the proof modules, verifies its SHA-256 digest, decodes all 140 layers and tests each claimed price or lattice obstruction against its own top. For the price-first order this gives 300,292 price rejections and 833,716 explicit obstructing points. It also checks that the 1,028 residual labels are distinct and compares each pair of printed parity slots with the witness lists in the two Lean projects after the pivot permutation. Agreement of the printed slots does not require the two searches to visit them in the same order.
