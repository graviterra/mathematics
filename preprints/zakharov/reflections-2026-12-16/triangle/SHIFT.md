# A forced translation

Take the [P and Q groups](README.md), with the same four signed-axis gaps in each P. The three Q groups may have different central gaps. Put the P groups at three noncollinear sites U in a plane. Put the Q groups at U−c, a common translation. The plane coordinates supplement (x,y,H) to give five coordinates.

**Theorem.** For rational data the unit condition holds precisely when the three entries of c in barycentric displacement coordinates are a permutation of (1/2,1/2,−1). In particular an attempted extension obtained by first sliding the three Q groups together has no extra parameter to exploit.

Normalize U to the three unit vectors in a plane of coordinate sum one. The entries of c sum to zero. The indicated displacement gives [family A](../odd/README.md). Indeed in its (z,t) coordinates take U = {(1,1),(−1,1),(0,0)}. This c represents (0,1), exactly the difference from Q to P. Sufficiency follows from the seven-gap theorem. A permutation of U is harmless because all P groups agree.

## Forcing the parity rule

Work modulo a sufficiently large odd prime p, where all gaps remain nonzero. A unit configuration has no mixed zero sum of length p by the [large-prime comparison](../odd/MIXED_TWENTY.md#consequences-over-the-rationals).

For an odd number q with 1 ≤ q ≤ p−2, suppose we can make the plane sum zero with q Q slots and p−q P slots. Choose just one Q corner at (1,1) and use centers in every other Q slot. The even number p−q of P slots can give (−1,−1) using one negative x and one negative y choice, and opposite pairs for the rest. The p−1 slots other than the corner have independent choices of two different heights. Their sums fill the field, by iterated Cauchy–Davenport. Thus they can also make H zero, a contradiction.

Write [r] for the residue in {0,…,p−1}. The plane sum vanishes exactly when the three multiplicities at U reduce to qc. Thus

    [qc₁]+[qc₂]+[qc₃] = 2p    for odd q between 1 and p−2.

Indeed the possible totals are 0, p and 2p. The first two permit the required multiplicities, with q slots then designated as Q. This also proves all three cᵢ are nonzero. Negating gives total p for every even q between 2 and p−1.

## Recovering the displacement from one frequency

Let aᵢ=2cᵢ modulo p and m=(p−1)/2. The function ∑ᵢ[saᵢ] equals p at 1 ≤ s ≤ m and 2p at m+1 ≤ s ≤ p−1. The triple (1,1,−2) has exactly the same function. For a nonzero a, the imaginary part of

    ∑ₛ [sa] exp(2πis/p)

equals −(p/2) cot(π[a⁻¹]/p). Substitute j=[sa] and differentiate the finite geometric sum to get this formula. Hence the three cotangents for the unknown triple sum to

    2 cot(π/p) + cot(πm/p) > 2 cot(π/p).

If at most one aᵢ equals one, monotonicity bounds this by cot(π/p)+2 cot(2π/p), strictly less than 2 cot(π/p) by the double-angle identity. Thus two aᵢ equal one. Their zero sum forces the last to be −2. This holds for every sufficiently large prime, hence for the original rational displacement by passing to a repeated permutation and clearing denominators.

This is a written proof. The [finite check](verify.py) scans the displacements independently at small primes. It does not test independent movements of the three Q sites.
