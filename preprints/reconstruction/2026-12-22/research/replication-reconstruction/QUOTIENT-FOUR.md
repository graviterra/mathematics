# Quotient geometry of the first win

**Graviterra** · Independent composition

Assume a parity-complete configuration as in [DESCENT.md](DESCENT.md).
Let $K=\operatorname{cone}(V)$, let $q$ be the top point and let
$\pi$ be projection along $q$. Since $q$ is primitive, $L=\pi(\mathbb Z^d)$
is a lattice of rank $d-1$. Normalize volume in the quotient to make a
fundamental parallelotope of $L$ have volume one.

## A centrally symmetric body

Consider
$$
 B=\pi\bigl(K\cap(q-K)\bigr).
$$
This compact convex body is centrally symmetric about zero and has
nonempty interior since $q$ lies in the interior of $K$.

**Theorem.** Its lattice points are exactly
$$
 B\cap L=\{0\}\cup\{\pi(v):v\in V,\ q-v\in V\}.
$$
Every nonzero lattice point lies on its boundary. In particular
$\operatorname{vol}(B)\le 2^{d-1}$.

**Proof.** Lift a nonzero point of $B\cap L$ to $x$ with $x,q-x\in K$.
There is an integral $y=x+\lambda q$ such that
$0\le c(y)<T=c(q)$, by shifting an integral representative by multiples
of $q$. If $\lambda>0$, then $y$ lies in the interior of $K$, contrary
to descent. If $\lambda<0$, then $q-y$ lies in the interior of $K$ and
has cost at most $T$. Descent forces $q-y=q$, contrary to the nonzero
projection. Thus $x=y$. Both $x$ and $q-x$ are nonzero lattice points
of $K$ cheaper than $q$, hence are multiples of contacts. The rays are
distinct. A multiplicity greater than one would let us subtract one
copy of that contact from $q$ while retaining an off-ray point of
smaller cost. So $x$ and $q-x$ themselves are contacts.

Conversely every such pair contributes its two projections. For
$v+w=q$, normalize exposing forms $h_v,h_w$ to have value one at $q$.
Then $h_w-h_v$ descends to the quotient, has maximum at most one on $B$
and attains one at $\pi(v)$. The volume bound follows by packing the
interiors of the translates of $B/2$ by $L$. ∎

Equivalently, let $P=\{f\in K^*:f(q)=1\}$, a polytope in the affine
dual. A lift $x$ can be shifted into $K\cap(q-K)$ exactly when the
interval of values of $f(x)$ on $P$ has length at most one. Hence every
nonzero integral direction modulo $q$ has width at least one on $P$,
with equality precisely for the complementary contacts.

## A determinant obstruction

For any positive representation $q=\sum_{i=1}^d t_i v_i$ by $d\ge3$
independent contacts, put $\Delta=|\det(v_1,\ldots,v_d)|$. Then
$$
 \boxed{d\Delta\prod_i t_i<2^{d-1}.}
$$
In fact the projected parallelotope
$Z=\pi(\sum_i[0,t_i]v_i)$ contains **no** nonzero lattice point.
The proof above would force the two lifts $x,q-x$ in this parallelotope
to be complementary contacts. Extremality of each ray would force the
positive representation to use just those two contacts, impossible.

Since $Z$ is compact there is a slight dilation still avoiding every
nonzero lattice point. The packing bound thus gives strict inequality.
To compute its volume, subtract a multiple of $q$ until at least one
coefficient of the lift vanishes. This partitions the projected body
into the images of the $d$ lower faces with overlaps of volume zero.
The face omitting $v_i$ has volume
$|\det(q,(v_j)_{j\ne i})|\prod_{j\ne i}t_j
=\Delta\prod_j t_j$, since $q$ is primitive. ∎

## Simple tops in four dimensions

Suppose the top vertex is **simple**, with exactly four edges, of
lattice index $p$. Use the negatives of their edge vectors as basis
over the reals. The lattice is then a superlattice $\Lambda$ of
$\mathbb Z^4$ of index $p$. As in the [smooth case](SMOOTH-FOUR.md),
each deficit $g=q-v$ is nonnegative and every pair of distinct contact
deficits satisfies $u+v\le q$ coordinatewise. The unit deficits are
present, so $q_i\ge1$. If $q_i=1$ then all deficits other than $e_i$
have that coordinate zero. This contradicts parity completeness applied
to the primitive integral multiple on $\Lambda$ of that coordinate
functional. Thus $q_i>1$, and for every nonunit contact deficit
$0\le g_i\le q_i-1$.

Write $S=\sum q_i$ and $m=S-1$. Original costs on the basis are
positive integers. Since each $a_i=q-e_i$ is strictly positive,
$N\ge m$. The coordinate sum itself is an admissible real auxiliary cost. It need not be integer-valued on the superlattice. The representation
$q=\sum_i(q_i/m)a_i$ has $\Delta=pm$. The determinant obstruction yields
$$
 \boxed{p<\frac{2(S-1)^3}{\prod_i q_i}.}
$$
Since $\prod_i q_i>S-3$ and the function $(S-1)^3/(S-3)$ is increasing
for $S>4$, every such configuration through budget 29 has $p\le1806$.

## Excluding the first five nonsmooth indices

**Finite result.** At budgets $N\le29$, among simple tops of index
$p\le6$, only the three [smooth examples](SMOOTH-FOUR.md) survive.
This does not address indices $7$ through $1806$ or nonsimple tops.

Run `python3 -SB simple_four.py` from the checks directory. The
[verifier](checks/simple_four.py) uses the same integer obstruction as
the smooth case. Its [log](checks/simple_four.log) lists each index.

1. For $2\le p\le6$ the quotient $\Lambda/\mathbb Z^4$ is cyclic.
   The only possible noncyclic case has order four and consists of half
   vectors. The simplex $\operatorname{conv}(0,e_1,\ldots,e_4)$ is
   empty in $\Lambda$ since it is part of the translated reflected empty
   polytope and all displayed points are vertices. Thus every nonzero
   half vector has support at least three. Two distinct such binary
   vectors have a sum of weight at most two modulo two, impossible.

2. Work with scaled lattice $p\Lambda=p\mathbb Z^4+\mathbb Za$.
   Enumerate sorted generators $a$ modulo $p$, up to multiplication by
   units and permutation. For every nonzero residue row $f=ka\bmod p$,
   emptiness of the unit simplex forces $\sum f_i>p$ for least residues.
   In each surviving generator the script checks that some $a_j=1$.
   The columns $a$ and $p e_i$ for $i\ne j$ form a lattice basis.
   Primitivity and parity are evaluated in this basis.

3. Enumerate $Q=pq$ with $Q_i>p$ and $\sum Q_i\le30p$, sorting entries
   only within blocks of equal $a_i$. A positive integral vector $w$ of
   cost coefficients must have $w\cdot a=0\bmod p$ and
   $w\cdot Q\le p(29+\min_i w_i)$ by the anchor costs. It suffices to
   try minimal positive $w$ coordinatewise since all anchors are positive.
   For such $w$, $\sum(w_i-1)<p$. Otherwise form a list of $w_i-1$ copies
   of each $a_i$. Among the first $p+1$ partial sums, including zero,
   two agree modulo $p$, so a nonempty block could be removed.

4. Write $M=\sum Q_i-p$ and $W(y)=(\sum y_i)Q-My$ in scaled coordinates.
   This maps scaled anchors to $pM e_i$ and multiplies coordinate sums
   by $p$. For each residue row $f$ and $0<r<M$ with
   $r\equiv\sum f_i\pmod p$, let $b_i=rQ_i-Mf_i\bmod pM$ and
   $k=(\sum b_i-pr)/(pM)$. Then $k$ is integral and nonnegative.
   If $k=0$, $(rQ-b)/M$ is an extra cheap lattice point in the anchor
   cone. Otherwise each $z=b-pM\mathbf1_A$ with $|A|=k$ represents
   $W(y)$ for an integral lattice point of coordinate sum $r$.
   As in the smooth case, a positive combination of one candidate ray
   and at least one anchor cannot give such a point. Test this using
   `blocked` on $W(Q-g)$, where $g$ is now a scaled deficit.

5. Only 21 tops retain every parity. For each, enumerate every assignment
   of one candidate per parity. Successive subtraction of the forced
   parity digit and division by two must reduce $Q-u-v$ to zero for every
   pair of distinct contact deficits, without a negative entry. Every one
   of the 113,500 assignments fails this necessary condition.

## A bound from the integral-height subgroup

Use the real edge coordinates above for a simple top. Let
$\Lambda\supseteq\mathbb Z^4$, let $p=[\Lambda:\mathbb Z^4]$, let
$|x|=\sum_i x_i$, $m=|q|-1>3$, and write $t=q/m$.
The subgroup
$$
 H=\{[x]\in\Lambda/\mathbb Z^4:\ |x|\in\mathbb Z\}
$$
is cyclic. If $h=|H|$ and $e=\sum_i\lfloor 2t_i\rfloor$, then
$$
 2h+1\le (1+e)m,\qquad e\in\{0,1\}.
$$
In particular if coordinate sum is integral on the whole lattice, then
$p=h<m\le29$ under the budget in the question. When all $q_i<m/2$,
one has $h\le (m-1)/2$. For general lattices, if
$|\Lambda|_{\rm sum}=\{\sum_i x_i:x\in\Lambda\}=\frac1b\mathbb Z$
then $h=p/b$.

**Proof.** Represent classes by their least nonnegative coordinates.
Every nonzero class and its inverse have coordinate sums greater than
one by emptiness of the simplex of deficits. Thus for every nonzero
$\alpha\in H$ all four coordinates are positive and their sum is two.
Projection onto each coordinate is injective on $H$. Its image is therefore
exactly $\{0,1/h,\ldots,(h-1)/h\}$ modulo one.

Let $A z=|z|q-z$, the map sending the coordinate axes to the four
anchor contacts. If $0\ne z\in[0,1)^4$ with $Az\in\Lambda$, then
$$
 Az\ge q\quad\text{coordinatewise},\qquad
 1+1/m\le |z|\le |\operatorname{supp} z|-1-1/m .
$$
In fact one nonzero coordinate is impossible by primitivity of the
corresponding anchor. With at least two, all contact exposing forms are
strictly positive at $Az$, so descent gives the first inequality. Taking
sums gives the lower bound. Apply it also to the reflected vector
$\mathbf1_{\operatorname{supp} z}-z$ for the upper bound.

For a nonzero $\alpha\in H$ let $j=\lfloor2t+\alpha\rfloor$
coordinatewise and $z=2t+\alpha-j$. Then
$$
 |z|=4+2/m-|j|,\qquad Az=(4-|j|)q+j-\alpha\in\Lambda .
$$
Since $0<2/m<1$, the vector $z$ is nonzero. The bounds leave only
$|j|=2$ or 3. The latter would imply $j\ge\alpha$ from
$Az\ge q$, impossible since all four entries of $\alpha$ are
positive. Hence $|j|=2$. Summing over $H$, including zero, gives
$$
 \sum_i\lfloor2h t_i\rfloor=2(h-1)+e
$$
by the identity $\sum_{a=0}^{h-1}\lfloor x+a/h\rfloor=\lfloor hx\rfloor$.
Each $q_i<m$, and at most one $q_i$ can be at least $m/2$
since all four exceed one. Thus $e=0$ or 1.

Finally $z'=\{2ht\}$ has $Az'\in\Lambda$, since $At=q$.
Its coordinate sum is $2+2h/m-e>0$, hence at most $3-1/m$
by the reflected bound. Rearranging proves the claim. ∎
