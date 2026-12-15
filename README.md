# Graviterra Mathematics

**Can every ring close on its own while the whole structure fails to close?**

Three bridges join two benzene rings in a fixed projection. Each ring lies at one depth. Try E at all eight alkene sites. Each pair of bridges agrees on a depth difference between the rings, but each pair requires a *different* value. In every joint solution the eighth alkene must be Z.

[![Three rows of possible cap depths. A and B share zero, A and C share 5.12, and B and C share 5.20 angstroms. No column contains three dots.](assets/bridges.svg)](families/002/)

[**Explore all 20 families**](CONTENTS.md) · [Illustrated overview of 001–011](OVERVIEW.pdf) · [Motion and measurement, 012–019](GEOMETRY.pdf) · [Arithmetic, 020](ARITHMETIC.pdf) · [Find a paper](preprints/) · [Check a result](verification/)

## The sixth count determines every count

Two 14-dimensional lattice simplices have the same volume, the same group of lattice classes and the same lattice-point counts at the first five dilations. Enlarge each by a factor of six. One contains **38,778** integer points and the other **38,781**. Under the [precise group and emptiness assumptions](preprints/empty-simplices/2026-12-15/), those are the only two possibilities. Lean verifies that this one count determines the counts at every integer dilation.

[**Read the 16-page empty-simplex draft**](preprints/empty-simplices/2026-12-15/manuscript.pdf) · [See the classification proof](preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexClassification.lean) · [Reproduce the results](preprints/empty-simplices/2026-12-15/REPLAY.md)

## Straight-edge motion of ring skeletons

[**Six-vertex motion · 16 pages**](manuscript/original/manuscript.pdf) · [Integrated draft](manuscript/integrated/manuscript.pdf) · [Sources, verification data and controls](manuscript/) · [98 offline study packages](verification/packages/)

The manuscript and its evidence are also available in [Stereolib](https://github.com/graviterra/stereolib). Some archived PDFs retain their original private review labels. See the [edition history](HISTORY.md) for release details.

## When a tie is the answer

An ideal 72-carbon ring has **2,048 shapes up to reflection** in a family with twelve independent height choices. Compare any two different classes using squared distances through eight bonds. The best possible error is always the same. But the number of hydrogen assignments that tie for best takes **97 distinct values**.

For one pattern, three reference comparisons leave 226, then 29, then nine possible classes. A fourth reference separates the last nine. [Try the decoder](https://www.graviterra.org/stereolib#sl-counts) or [read how the count works](families/018/). This is an exact mathematical model. Experimental access to the counts remains open.

[**Read the four-page illustrated supplement**](GEOMETRY.pdf) · [When local matches conflict](families/017/) · [What three dimensions force](families/019/) · [How a contact blocks motion](families/014/)

## Can seven mixed readings isolate one prime?

Each reading combines three prime factors of 1,611,580,399. Group the readings by the parity of a three-bit test. In the ratio of two products, six primes cancel and **17 survives four times**. [Try the calculation](families/020/).

[Family 020](preprints/arithmetic/) follows the question from shared witnesses in ring geometry to integer factorization. The calculation uses supplied readings. Obtaining enough of them efficiently from every integer remains open.

[Illustrated example](ARITHMETIC.pdf) · [23 findings](preprints/arithmetic/notes/DISCOVERIES.md) · [293 research notes](preprints/arithmetic/notes/NOTE_INDEX.md) · [Reproduce the checks](verification/#check-the-arithmetic-in-family-020)

## Four more starting points

| If you have a minute | What you can check |
|---|---|
| [**Hear two chords**](families/008/) | Two different chords contain every interval once. On a larger scale one of them becomes a detector for a difference that every three-note test misses. [Open the listening experiment](experiments/) |
| [**Release one turn**](families/010/) | Five choices force two atoms to coincide. Remove just one and either two or four spatial arrangements survive, depending on which choice you release. |
| [**Follow two incompatible records**](families/007/) | A conversion gives the same text for two observations that each allow 20 configurations and have none in common. |
| [**Count the missing dimensions**](families/001/) | The largest cyclicity rank of an empty simplex falls short of its dimension by a logarithmic term. What determines the coefficient? |

**How much precision does the musical example need?** In the two molecular models, a four-carbon shape occurs three times in one and twice in the other. [The distinction survives rounding distances to whole picometres](families/008/#does-the-difference-survive-rounding).

## One atom, one position

When two rings share an atom, both must use the same coordinates. [Family 011](families/011/) turns that simple requirement into an exact decision procedure for finite systems of polynomial constraints. Its [fourteen-carbon example](verification/data/cyclotetradecane.json) comes with coordinates for every hydrogen. The procedure takes the geometric rules and ligand order as inputs. Choosing a chemically adequate model remains a separate problem.

## How this research was made

M. Reale, Ph.D., directed this work at Graviterra in collaboration with **ChatGPT Astra**. The project began with stereochemical nomenclature and led to questions about motion, arithmetic and how much can be inferred from partial observations. [Research process and attribution](METHODOLOGY.md)

- [**Catalogue**](catalogue/) · 277 results, examples and questions in 23 subjects, each linked to a comparison with earlier work.
- [**Formal proofs**](formalizations/) · Named Lean theorems, input assumptions and the limits of each proof.
- [**Edition history**](HISTORY.md) · Source versions, corrections and work still under investigation.

**Public edition · 15 December 2026** · [Stereolib source snapshot](https://github.com/graviterra/stereolib/tree/a03da418a67a4122d98554c581d9f0e74ff4c3f0) · [Citation and permitted use](CITATION.md)
