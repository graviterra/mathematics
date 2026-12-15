# 014 · A distant contact can block a reversal

**Raise one minimum squared distance from 48/25 to 2. Both endpoint poses still fit, yet one can no longer turn into the other.** No changed constraint touches the site that turns over.

[Read the study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/contacts/README.md) · [Inspect the Lean statements](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalContactResults.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-contacts.zip)

## Six sites and one bottleneck

Three tips share a triangular base ABC. Each tip and C lies one unit from both A and B. Each tip also has a fixed distance to C. The shape of the base varies with the squared distance AB².

To change sides, tip 0 must enter the plane of the base. In the example, that forces AB² = 244/125. At this value the squared separation of tips 1 and 2 is at most 48/25, although it reaches 64/25 at both endpoints. Lean verifies the complete test for a rational lower bound on that separation.

| Minimum squared separation | Result for the two specified poses |
|---|---|
| At most 48/25 | A motion exists with distinct sites. |
| Above 48/25 through 64/25 | Both poses fit, with no connecting motion. |
| Above 64/25 | The endpoints fail. |

The full example has two path components at 48/25 and four at 2. Endpoints failing a test alone would say nothing about other poses.

## When can one parameter choice suffice?

In this shared triangular frame a single base length can represent every attainable weak orientation pattern, with either sign allowed at zero volume. The tips may occupy different positions for different patterns.

There is a separate theorem for finite systems of closed contact bands that each read one parameter. With finitely many parameters taking values below four, a common tuple works uniformly over all bands and upper bounds exactly when the domain contains the coordinatewise maximum of each pair of its tuples. Applying this to a polycycle still requires proving that the tuples describe actual joint placements.

**Next test.** Find a pair of coupled frames whose common-site constraints break this closure property.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
