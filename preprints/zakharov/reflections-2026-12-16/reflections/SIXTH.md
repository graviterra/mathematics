# A second route when no private family saturates

**Conditional research note.** At 121 vertices, suppose no private carrier spans the quartic quotient. Retain the [geometric assumptions](README.md) but replace the condition on exact pairs by the following one. Each exact-pair list is collinear or contains no three collinear sites. Assume the [direct assignment](../investigation/MERGE.md) remains valid with unpaid rank-one collisions as described below. We derive a contradiction. This supplementary argument is independent of the principal reduction. The direct assignment and its compatibility with rank-one charges require separate review.

## The required cost inequality

Let M count all carriers, w,v be the private family credits in [the exterior table](OUTSIDE.md), and H the number of same-color old pairs whose midpoint is not private. The needed inequality is

    H + 3(2−1/M) Σ(w+v) ≤ 192.                         (1)

Here is the proposed bridge. Use the direct assignment in the full and each exterior count. Credit each old vertex once and each nonprivate midpoint pair at weight 1/6 in the full count only. Ordinary exact pairs on a line can be split in advance. For each nonempty line list the net credit is at least one per count, even after truncation, hence at least 2−2/M after averaging the exterior count. This pays for at most eight midpoint pairs by the path and four-cycle argument. Other exact-pair lists use the direct charge from MERGE, separately for each count. The only costs left are the private reservations and splits.

For a private family whose two credit estimates agree use the full split procedure. For a family with improved second credit, carry out in advance the splits over the weak set of locations (admissible points and all retained low-rank markers). Here the improved rows have no three private sites collinear. An unordered pair of private trisections determines at most one pair of endpoints. A remaining collision of common rank one has at least one endpoint outside the weak set. That endpoint can host only midpoint weight, at most one half. The other location can host at most one unit, including a possible marker. Charging half per remaining conflict is sufficient by the pairwise loss estimate in MERGE, counting any marker as a full location. For precision, the bound on weak conflicts is an upper estimate, not a number of splits one must use. If there are a actual weak conflicts and at most e potential conflicts in all, the total cost is at most a+(e−a)/2. Subtract from the list size to retain at least (w+v)/2. Low-rank markers do not occur on a face of rank three or higher. This is why the proposed extra unresolved conflicts should leave the local moves on such a face unchanged.

A rank-one charge involving an exterior payment belongs to a carrier other than the omitted face. Thus adding the full count to the averaged exterior count costs at least 242−31 old units and (2−1/M)Σ(w+v)/2 private units. The total budget is 243 by reflecting through one private marker of the omitted face. Multiplying the remainder by six gives (1). The numerical argument below only needs (1).

## Eight or more carriers

Apply the [degree-two argument](../investigation/EIGHTCARRIER.md) with the improved [triangle estimate](TETRA.md), now to all 121 vertices. The individual incidence contributions after triangle charges are at least 14/3. Thus

    31M ≥ 3·121−5·32 + (14/3)M = 203 + (14/3)M.

This gives M≥8. Distinct private colors also give M≤32. At M=8 a row with five colors, t=12, h=0 and w+v=−6 in the local bounds is impossible. Indeed this row must have five independent sites and eight conflicts, so the conflict graph is connected and all sites are interior. The [order-three split](../investigation/FIVEPAY.md) forces the twelve old arrows to be all arrows between the two parts of sizes two and three. Every source color repeats, so g≥12, and no private midpoint is active. Thus the contribution of this carrier is at least 25−24+12=13 with no shortfall or triangle charges. But 203+13+7·14/3 exceeds 31·8.

## A different tangent for eight carriers

Write z=13/2 at M=8 and z=7 otherwise. Put y=7z−21. Then binom(s,2)≥zs−y for every nonnegative integer s, by interpolation between the two neighboring integer tangents. Each carrier uses c private colors having t vertices and at least b=max(0,t−c,2t−3c) pairs. Subtract h, the upper bound for pairs centered privately on that carrier, only once. Applying the tangent to all other colors gives the necessary inequality

    121z−32y−192 + Σ [yc−zt+b−h+3(2−1/M)(w+v)] ≤ 0.

The [integer check](sixth.py) uses the matching count t from the private tables, with the single exclusion above. Whenever t is only an upper bound, this is conservative because increasing t by one increases b by at most two while z is at least 6.5. At M=8 the minimum bracket is 24.25 and the left side is at least 4.5. At M=9 it is at least 14 in total. Every larger M through 32 gives a positive margin as well. [Output](sixth.log) uses scale factor 4M. This proves the implication from (1) without assuming the stronger weight 5/24 on nonprivate pairs.

## A check on the proposed assignment

A useful way to test (1) is to run the full assignment once, then drop all midpoint tokens when forming each exterior count. Retain only the assignments of exterior old vertices and the exterior low-rank markers. Pattern containment keeps their locations exterior. All these locations are weak, so no unresolved rank-one charge should survive. For each unresolved exact pair the only surviving losses should be old–old, already covered by the direct cost. If these properties hold with the stated split order, one can retain the weak credit v for each exterior private family and the average (w+v)/2 in the full count. This would even give

    H + Σ [3w+(9−6/M)v] ≤ 192.

It implies (1) since the difference of the two left sides is 3(1−1/M)Σ(v−w)≥0. The open verification is that the high-rank moves and the final choice of free locations remain valid in the presence of every delayed rank-one collision, including a collision involving a reserved marker. This observation is separate from the verified numerical implication.
