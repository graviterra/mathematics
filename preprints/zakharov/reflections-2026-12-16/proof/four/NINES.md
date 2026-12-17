# Extra observation about the prismatic nine

This argument is optional and independent of the final parity count in
CONTACTS.md. It gives a local exclusion. It applies whenever the following
conditions hold on a three-dimensional prismatic nine F in an affine lattice.

- The nine vertices are in the form in CONTACTS.md, with no five coplanar.
- F has a relative-interior lattice site.
- All lattice sites of F together have cubic evaluation rank at most eleven.

These conditions are incompatible. In particular, the conclusion applies
as soon as the contact argument in CONTACTS.md has shown that a proposed
nine has only private nonvertex sites. No general convex positivity theorem
for a quadratic or classification of the projected lattice is needed.

## Shortcuts forced by cubic rank

Use Aᵢ, Bᵢⱼ⁺, Bᵢⱼ⁻, λᵢ, t, sᵢⱼ, v as in CONTACTS.md. Choose A₁,A₂ of the same
parity, with integral midpoint m in the base quadrilateral λ₃=0. Set m as
origin when taking vector differences. Fix any relative-interior lattice
site q. It has λ₁λ₂λ₃>0. The nine original rows are independent by the
quadratic rank test after cutting by a plane through three support basis
points if the support has rank four. In ranks three or less the plane cap
already suffices. The quadratic H from CONTACTS.md has H(m)≠0 and vanishes
at all old vertices. Thus the nine vertices, m and q already have rank eleven.

1. No three vertices have the same parity. The triangle-midpoint argument
   in CONTACTS.md would give three new independent rows.
2. The base quadrilateral has no lattice sites except its four vertices and
   m. An extra r there would give three independent additions m,r,q. First
   λ₁λ₂λ₃ eliminates q from a putative relation. Cut by λ₃ to eliminate all
   five off-base vertices by quadratic independence. The four base vertices
   and the two added points are cubically independent by the two-marker
   test in CONTACTS.md.
3. Two distinct lattice sites z,w with all λᵢ positive must both have
   λ₃=1/2. To see this, write d=λ₃−1/2. The four cubics
     
       λ₃ · (λ₁λ₂, λ₁d, λ₂d, td)

   vanish on the nine old vertices and m. Their joint evaluations at z,w
   must be proportional by the rank budget. On dividing by the first
   coordinate we recover d/λ₂ and d/λ₁. If d≠0 they determine λ₁,λ₂
   uniquely, since d+λ₁+λ₂=1/2 fixes the common scale. We then recover t
   from the last coordinate. Hence the two sites would coincide.

## The middle triangle

Project along the primitive direction v to the quotient of the affine
lattice in the span of F. Denote projected points by a bar. Let
U=bar(B₁₃⁺), V=bar(B₂₃⁺). With m as origin, the midpoint triangle is
D=conv(0,U,V). Here U−V=bar(A₁), bar(A₂)=V−U, bar(A₃)=U+V. The condition
for a projected point of the corner triangle to lie in D is λᵢ≤1/2 for all i.
Every quotient lattice point in D lifts to a lattice point of F. Indeed
each of the three vertical intervals above its vertices has length at
least one in units of v, so convex combinations supply a closed interval
of length at least one above each point of D. Lattice lifts form a coset
of the integral multiples of v. Above the origin the interval has length
at least two, since s₁₂ is a positive integer.

No lattice site with all λᵢ positive can have λ₃=1/2. Its projection would
be strictly between U and V. Subtracting one endpoint gives a quotient
lattice vector ±a(U−V) with 0<a≤1/2 by choosing the nearer endpoint. This
vector lies over the base quadrilateral, whose vertical interval there
has length at least 2(1−a)≥1. Any resulting lattice lift contradicts item 2.

Consequently q is the only lattice site with all λᵢ positive, by item 3.
Its projection belongs to D. Otherwise some λᵢ>1/2, and subtracting its
projection from the sum of the projected midpoints on the two sides
incident at i gives the different lattice point with coordinates
1−λᵢ, 1/2−λⱼ, 1/2−λₖ. All three are positive and less than 1/2, so it
lifts, a contradiction.

Suppose bar(q) lies strictly on an edge of D. It cannot lie on UV by the
λ₃ test. On 0U the reflection U−bar(q) has positive corner coordinates
and lifts, so uniqueness forces bar(q)=U/2. Thus U is even in the quotient.
Since V=U−bar(A₁), V has the parity of bar(A₁). Now B₂₃⁺, B₂₃⁻ have
different parities upstairs, because their sum is A₂+A₃ and A₂,A₃ have
different parities by item 1. The two possible parities over a fixed
quotient parity differ by v. Hence one lift has the same parity as A₁,A₂,
contradicting item 1. The edge 0V is symmetric. A vertex of D cannot be
bar(q) because one corner coordinate would vanish.

Finally write bar(q) in strictly positive barycentric coordinates α relative
to D. If αᵢ≥1/2 for some i, doubling and subtracting that vertex gives a
different lattice point in D which is not a vertex, again impossible. If
all αᵢ<1/2, subtract twice bar(q) from the sum of the three vertices of D.
The new coordinates 1−2αᵢ are positive, so uniqueness forces αᵢ=1/3
throughout. Thus bar(q) is the projection of the corner centroid
c=(A₁+A₂+A₃)/3. The fiber contains c+tv for −2/3≤t≤2/3 by averaging
the three lift pairs, since s₁₂≥1 and s₁₃,s₂₃≥1/2. As 3c is integral,
the coset of integral lifts above this base point differs from c by a
multiple of v/3. Either there are two different such lifts in that closed
interval, or c itself is integral. In the latter case c has the parity of
A₃ because A₁,A₂ have identical parity. The lattice midpoint of c and A₃
has all λᵢ positive and differs from c, the final contradiction.
