# A height trade that fills five coordinates

**Theorem.** Fix any odd modulus p ≥ 3. Take either the [fifteen-gap triangle](README.md) or [family A](../odd/README.md) with its seven gaps. All gaps may be chosen independently in the invertible residues modulo p. The sums of p−1 points, allowing repetition, cover the whole five-dimensional space.

In particular every rational member of either family is inclusion-maximal. Reduce at arbitrarily large good primes and aim at the negative of a putative new point. Appending it gives a mixed zero sum of length p, impossible for a rational unit configuration by the [large-prime criterion](../odd/MIXED_TWENTY.md#consequences-over-the-rationals). The new point is completely unrestricted. The length is sharp at every odd modulus, using the zero-sum property proved below. If p−2 or fewer slots sufficed, the sumset would remain full at p−2 by translation. Aim at the negative sum of two distinct labels. Appending both contradicts the modular zero-sum property proved below.

The proof below is written mathematics. The construction alone has a kernel proof. Adding a signed pair ±g to a nonempty set increases its size by at least one unless already full. Otherwise the set is invariant under translation by 2g, a generator of the cyclic group since p is odd and g is invertible.

## 1. Recovering a lost height

Put N=p−1. Suppose a schedule of q Q slots and N−q P slots already gives the two desired triangle coordinates. Choose signed representatives for x,y with absolute values a,b satisfying

    a+b+q even,    a+b ≤ p,    a+q ≤ p,    b+q ≤ p.

We may name the two chosen directions positive by carrying the gaps with the signs. If a+b+q ≤ N, use all Q centers, a positive x and b positive y choices in P and fill the balance with opposite P pairs. The N independent height signs cover every residue.

Otherwise put d=(a+b+q−N)/2. Use d Q corners (1,1), q−d Q centers, a−d positive x and b−d positive y choices in P. These counts work because each of a,b,q is at least 2d−1 by the pair bounds. The d corners leave N−d freely signed heights.

Make a block of two P slots and a Q center, with the first two slots assigned to x and y respectively. Require the two P slots to use the same four gaps. Their three height signs give at least four sums unless already full. There is another way to attain the same projected total (1,1) in those three slots. Use the positive x site **twice** and the Q corner (−1,1). This realizes height zero. The union of choices is symmetric under negation, now contains zero and therefore has odd size, at least five unless already full. Process the blocks first, starting with the symmetric set {0}. If adding the three signed pairs has not already filled the group then the gain is at least three. Including the zero option restores a symmetric set containing zero. Its size must be odd, so the gain is at least four. Repeat for the remaining blocks, then add the individual signed pairs.

With d such blocks the available heights cover every residue. With d−1 blocks at least p−1 heights occur and the only possible omission by symmetry is zero. All three counts a−d,b−d,q−d are at least d−1, and at least d when the three pair bounds are strict.

## 2. The translated triangle A

Use the coordinates from [the translation proof](SHIFT.md). All P slots have matching gaps. For each plane target with barycentric entries summing to −1 modulo p, the admissible q in {0,…,N} are those for which the least residues of the target plus qc sum to N. The only other possible sum is 2p−1. Each coordinate runs through every residue once since each of 1/2,1/2,−1 is invertible. Averaging these sums gives 3N/2. Exactly (p+1)/2 values of q are admissible.

Let E and O be the smallest admissible even and odd values, writing O=p if no odd value occurs. E always exists. The excluded shorter values number at least E/2+(O−1)/2, so E+O ≤ p.

Let x ≥ y be the absolute values of shortest representatives for the two horizontal targets after possibly swapping the axes. Let R be the minimum with parity x+y and S the other minimum.

* If R < p−x take (a,b,q)=(x,y,R). All pair bounds are strict. This includes x=0.
* Otherwise S ≤ x and x > 0. Take (a,b,q)=(p−x,y,S) by changing the representative of x. This meets all pair bounds, strictly when x > y and S < x.

It remains to supply zero when x=y or S=x in the second case. Use q=E. Let X,Y be the absolute values of the unique even representatives in [−N,N]. Then X+Y ≤ N+E. Indeed if x=y then E=R ≥ p−x and X,Y ≤ p−x. If S=x, then R=p−x by the sum bound. When x is odd E=R and X=p−x. When x is even E=x and X=x. In each case X ≤ E.

Use all E corners with the two signs independent. They can leave absolute residuals max(0,X−E), max(0,Y−E) in the horizontal coordinates. Both are even and their sum is at most N−E because X,Y ≤ N and X+Y ≤ N+E. Fill each residual in pairs of equal P positions with opposite heights. Any unused slots form an even number. The unused slots can be filled in fours with two copies of each of two opposite P positions, cancelling heights within each identical pair. If there are two slots left over, first increase the x residual by two. This is allowed because E is positive and even in these boundary cases. When X ≥ E replace the corner total E by E−2 along the signed x direction. When X < E replace X by X−2. Both are possible totals from E corners. Use the two extra identical positive x positions with opposite heights.

## 3. The fifteen-gap triangle

Use the three barycentric entries summing to two as in the [construction](README.md). Their target residues sum to 2p−2 or p−2. Interpret each P as an edge contributing one end to two distinct colors, and each Q as a loop contributing two ends of one color.

If the sum is 2N, every count is at most N. Pair all ends without loops. For three colors the multiplicity on each edge is N minus the count of the opposite color. Now q=0. Any horizontal target can be produced by N choices of signed axes because the two readings x+y and x−y can be chosen independently as signs. All N slots have free heights.

If the sum is p−2, write the counts in increasing order m,u,v. Add p to m. Pair every end of colors two and three with color one, leaving m+1 loops of color one. If u>0 there is also a schedule with m+2 loops. Pair one end each of colors two and three together, freeing two ends of color one for the extra loop.

For p ≥ 17 and u>0 use the schedule whose q has parity x+y, with x,y the shortest absolute representatives as above. Since q ≤ (p−2)/3+2 and p ≥ 17 we have q ≤ N/2. Thus the pair bounds for (x,y,q) are strict. If d blocks are needed, 2d ≤ q because x+y ≤ N. Pair P slots of the same edge before choosing their horizontal positions. There are at least (N−q−3)/2 such pairs because at most three edges have odd counts. This suffices since 2q+3 ≤ N for p ≥ 20. For p=17,19 check q ≤ 7 directly, giving at least d pairs as well. Assign the two slots in each of d chosen pairs to x and y and apply the trade.

For any odd p ≥ 3, u=0 gives the target (0,0,p−2). All N slots can be loops of the last color, giving every horizontal target at height zero, or every height over (0,0) by using centers. For x>0 there is also the original schedule with q=1. If x+y is odd, then x+y ≤ N−1 and no corner is needed. Otherwise take (a,b)=(p−x,y). Here x−y is even, so either a+b+1 ≤ N or x=y and d=1. In the latter case the N−1 free height signs leave at most zero missing, already covered. This finishes this boundary case.

[Finite checks](verify.py) · [Results](verify.log)

## 4. Small moduli and sharpness

For p=7,9,11,13,15 with u>0, use the same parity choice of q. For q=m+1 the P multiplicities are (u,v,0). For q=m+2 they are (u−1,v−1,1). We need q ≤ N/2 and at least floor(q/2) identical pairs. For p=15 the bound follows from q ≤ 6 and at least eight P slots. For p=13 these follow from q ≤ 5 and N−q ≥ 7. For p=11 they hold for q ≤ 4 by the same count, while q=5 forces m=u=v=3 and gives (2,2,1). For p=9 the only shortage is at q=4 with counts (m,u,v)=(2,2,3) and x=y=4. The P multiplicities (1,2,1) give one block, leaving at most zero missing. Add 9 to v instead, giving (2,2,12), and eight Q corners supply any horizontal target at height zero. For p=7 we have q ≤ 3. The only shortage occurs at q=3 with (1,1,1), and a trade is needed only at (x,y)=(3,2). Switch to q=2 with (2,2,0) and take (a,b)=(4,2). The pair bounds are strict and one block suffices.

At p=3 and 5 direct addition of sets settles the fifteen-gap triangle. Signs of the parameters do not matter, so the counts are one and 2¹⁵ assignments respectively. The [replay](verify.py) checks the whole grid at each assignment. The proof for A already applies at every odd modulus.

For the fifteen-gap triangle, in a p-term zero sum the barycentric totals are multiples of p summing to 2p. Thus one is zero. On that edge the sums of the three cube coordinates x,y,L are multiples of p and their combined total is odd. At least one is ±p, forcing one face. The two readings gu±H from the [construction](README.md) are each signs times a fixed nonzero g. The sum of p signs is odd and between −p and p, so divisibility forces all signs equal. Every point is therefore the same.

For A use the plane condition in [the translation proof](SHIFT.md). An odd number q of Q slots between 1 and p−2 is impossible. For even q < p the number of P slots is odd, so the x and y totals cannot both be zero as integers. One is ±p. The P slots therefore all use a fixed signed axis with a common gap. The Q slots are corners with height zero. The odd number of P heights cannot sum to zero modulo p unless all p slots are P with the same sign. In this case the triangle coordinates force a common P site. For q=p the plane similarly forces a common Q site. Within Q, either all are corners with fixed signs, or both horizontal totals vanish as integers. Then the corner count is even, and an odd number of center heights can sum to zero only if all p entries are identical centers.

Consequently both constructions are inclusion-maximal for the modular test at **every odd modulus**, and the first full sumset occurs at exactly p−1. This statement is about the two constructions. It does not replace the general stabilization theorem.
