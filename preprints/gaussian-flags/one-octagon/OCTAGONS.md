# Two octagons and a hidden involution

[Lean certificate](lean/TetraStereo/Combinatorics/CycleGluing.lean) · [Kernel replay](evidence/lean.log)

A family of local models has two distinct gluing questions. Can we choose coordinates so that **the marks agree** everywhere? Can we also make **all transition operators** the identity? For the binary three-axis problem, a pair of short cycle tests suffices for the marks. A single order-two ambiguity can survive at the operator level.

## The incidence graph

A frame is an unordered basis of the three-dimensional binary vector space. A chart is an outside point and its complementary plane. Each frame is adjacent to the three charts obtained by singling out one point and spanning the other two. Conversely a chart offers three choices of basis for its plane. Hence there are 28 frames, 28 charts and 84 edges. A change of one basis vector to its sum with another moves through a common chart. These elementary moves and reordering generate all basis changes. This proves connectivity and gives cycle rank 84 − 56 + 1 = 29.

For each oriented edge from vertex i to vertex j let A(i,j) carry data at j to data at i. Products act from the left, and reversing an edge inverts its operator. The group can be noncommutative. For instance, operators may be rational changes of basis, or those changes modulo scalars. Local marks such as subspaces must agree under each transition on their common domain.

## The tests

Start with an ordered binary basis x,y,z. Write s = x + y, r = y + z, u = x + z and w = x + y + z. Concatenation in the table means an unordered frame. Insert the indicated chart between consecutive frames, including the return to the first. Each plane is spanned by the other two points of the preceding frame.

| Walk | Successive frames | Outside points |
|---|---|---|
| I | xyz, xyr, xyw, xyu | x, y, x, y |
| II | xyz, xyr, ysr, ysz | x, r, s, z |
| D | xyz, xyr, xyw, xsw, xsz | x, y, w, x, z |

Test the product around each walk at all 168 ordered bases. When the local data are equivariant and changes of base transport closed products by conjugation, one representative suffices for each row.

The two octagon rows exhaust the simple eight-edge cycles. Every first frame move can be written uniquely as xyz to xyr. After excluding that chart, the next frame is xyw, yrw, ysr or xsr. Checking ordinary frame adjacency, the common neighbors of xyz and this next frame, apart from xyr, are respectively xyu, none, ysz, none. Thus the 168 first moves each allow two continuations, with eight choices of start frame and traversal direction per cycle. This gives 42 octagons.

## What a successful test buys

**D alone at all ordered bases.** Operators glue exactly. Choose gauges on a spanning tree of 55 edges. The Lean list `steps` gives 29 ordered bases with an edge position for each. Nine edges of each decagon have already been fixed when it is tested. Its identity product fixes the tenth, in the stated multiplication order. All 84 edges are then covered. This proves `globalGauges`.

**I and II at all ordered bases.** Choose gauges on the same tree. Keep the value h on one further edge, called `cut`. The list `steps8` forces the remaining 28 operators one at a time. Every resulting value is 1, h or its inverse. The first octagon on the basis (6,7,2) now reads h squared, so h equals its own inverse. Here a point is encoded by the three binary digits of an integer from 1 through 7. All 168 translated decagons read exactly h in this gauge, as proved by `commonInvolution`.

This is sharp. For any h with h squared equal to 1, assigning h to the 21 undirected edges in `positive` and identity to the others passes both octagon tests. Every D walk returns h. See `involutionExample`. A nonidentity h thus prevents strict operator gluing. The theorem `oneMoreTest` proves that checking D once, at (1,2,4), in addition to all octagons removes this last ambiguity even without equivariance.

## Why the ambiguity disappears on the marks

Every frame in D contains the point x. Its dual frame always contains the linear functional Z with kernel spanned by x and y. Each intervening chart also carries both readings. The decagon product therefore fixes every cut of each of these two readings at its starting frame. By reordering x,y,z, each of the three positive and three negative readings at that frame can be chosen in turn. The same h fixes all six in the common gauge.

Consequently an edge operator 1, h or its inverse gives identical marked data at the two ends. This conclusion is simultaneous for the entire system. Lean's `markedGluing` states it for an arbitrary group action and any mark carried around the corresponding decagon and across the edge under consideration.

For a given positive mark p the frames containing p form a connected subgraph through the charts carrying that mark. Modulo p one can reach every unordered basis of the binary quotient plane by adding one remaining basis vector to the other. Each lift can independently be changed by adding p. Every chart carrying p has an adjacent frame containing p. The dual argument applies to negative marks. Thus all copies of each mark agree across their entire domain.

The finite group identities, numerical incidence counts, elimination certificates and conditional marked-edge statement are kernel-checked. The incidence interpretation of the marks, walk enumeration and connectivity arguments above are written deductions. The method does not supply the required local models with small covariance defect. If they exist and satisfy the stated tests, transport preserves the local marks and therefore preserves any exact matrix independence already proved for those marks.
