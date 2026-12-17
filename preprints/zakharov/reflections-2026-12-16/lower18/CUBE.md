# At most twenty labels with a unit middle cube

Consider a four-dimensional rational unit configuration in three equally spaced layers with middle eight. If the eight form a unit cube for the affine lattice of the middle section, there are at most twenty labels in total. Here a unit cube means the eight sums of subsets of three lattice basis vectors, translated by a common lattice point. This result uses only the elementary line and plane caps and the three-dimensional cap of nine. It needs neither a classification of nine-label sets nor any restriction on how far cross midpoints can leave the cube. It is a written proof with an exact finite enumeration.

## A discrete intersection condition

Choose coordinates in the generated lattice of the whole configuration with layer coordinate 0,1,2. Extend the three coordinates of the middle cube to all layers using any lattice step changing layer by one. If the total population is at least 21, retain 13 outer labels, reversing layers as necessary to get sizes $(n,13-n)$ with $n=4,5,6$ by the nine-label bound. Write $A$ for the triples on the first outer layer and $B$ for the triples on the other.

**Every pair of triples $a\in A,b\in B$ has $a_i+b_i=1$ at some coordinate $i$.** Otherwise the three coordinates of $R=(a+b)/2$ are each at most zero or at least one by integrality. Let $v$ be the cube corner obtained by replacing them with the corresponding zero or one. For sufficiently small positive $t$, $v+t(v-R)$ is inside the closed cube. This violates extremality of $v$ in the full polytope. In the case $R=v$ the original two outer points already violate extremality.

Thus every triple of $A$ agrees in at least one position with each triple of $1-B$. Within each layer, a fixed value at one position occurs at most four times, and fixed values at two positions occur at most twice, by the plane and line caps. No triple repeats. The next counting lemma rules this out. In particular the argument would work just as well if the labels of the three positions were arbitrary symbols.

## Enumeration of cross-intersecting triples

A position on the first layer is a partition of its $n$ labels, with parts of size at most four. Give parts numbers in order of first appearance. For each of three positions, enumerate these codes and retain sorted triples of codes satisfying the two-position and distinctness tests. Row permutation gives a simultaneous action by relabeling then recomputing the three codes. Keep only the lexicographically smallest triple after this action and sorting. The same minimality test on the first one or two positions is safe since any reduction of a sorted prefix reduces the whole sorted triple.

Encode a triple from $1-B$ in the same symbols, using a wildcard at each position with a value absent from that position of $A$. Enumerate all signatures agreeing with every row of $A$ at some position. A signature with $j$ wildcards can occur at most $2^j$ times by the caps, since $j$ is at most two. Enumerate multisets of $13-n$ signatures subject to these multiplicities. Impose the one-position and two-position caps wherever the positions being tested are specified. Ignoring all further constraints on the wildcards can only enlarge the search.

| First layer | Opposite layer | First-layer orbits | Enough signatures with multiplicities | Surviving multisets |
|---:|---:|---:|---:|---:|
| 4 | 9 | 50 | 28 | 0 |
| 5 | 8 | 256 | 56 | 0 |
| 6 | 7 | 2,065 | 112 | 0 |

Replay with Python 3.10 or later using `python3 -B cube.py`. Both the [enumeration](cube.py) and the [log](cube.log) use only integers.
