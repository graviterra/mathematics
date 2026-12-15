# 012 · Which energy ceilings let a ring turn over?

**Two poses can both have energy zero and still require a ceiling of four to move between them.** In a four-site model, a single moving vertex must pass through a flat ring. At the critical height, allowing equality changes the answer.

[Read the study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/energy/README.md) · [Inspect the Lean statements](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalEnergyResults.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-energy.zip)

## An exact reversal

Hold three corners at (−1, 0, 0), (0, 1, 0) and (1, 0, 0). Give all four sides length √2. The last corner then has coordinates (0, *y*, *z*) with *y*² + *z*² = 1. Restrict *y* to be nonpositive and set the energy to (5*y* + 3)².

Start at *y* = −3/5, *z* = −4/5 and end at the same *y* with *z* = 4/5. Any continuous path must cross *z* = 0, forcing *y* = −1 and energy 4. Following the intervening arc achieves that bound. Neither endpoint alone reveals it.

## A finite list for the whole model

Specify a finite set of real coordinates, constraints given by Boolean combinations of rational polynomial comparisons, and a potential from the study’s allowed operations. Take any two poses joined under some finite ceiling. Consider the infimum of all ceilings allowing a continuous path.

The infimum is at least the higher endpoint energy. Lean verifies that whenever it is strictly larger, it belongs to **one finite, computable set of real algebraic numbers**. One list covers all pairs, even for open or unbounded domains. Every listed value occurs for some pair. A separate question asks whether a path exists at the infimum itself.

The four-site energy has no physical calibration. In a separate numerical control, two force fields rank the same two cyclotetradecane conformations in opposite orders. A model’s exact threshold cannot establish a molecular lifetime.

**Next test.** Let a fifth point move away from the flat ring at a quadratic cost. Use the study’s strict clearance rule to see why every ceiling above four can work while four itself fails.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
