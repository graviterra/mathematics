# Sharp margins and integer delay under pairwise exclusions

**Michael J Reale, Ph.D. and ChatGPT Astra · Graviterra**  
Research draft · 22 December 2026

[Read the manuscript](manuscript.pdf) · [Publication assessment](precedent.md) · [Verification and replay](verification.md)

The main theorem identifies the best continuous common margin with the reciprocal of a minimum weighted path sum. The strict integer delay for arbitrary positive gains remains open on general graphs.

* [LaTeX source](source/manuscript.tex) includes the text, bibliography and vector diagram.
* [Lean source](TetraStereo/Replication) contains the 56 local proof modules. The [extrema](TetraStereo/Replication/GraphExtrema.lean) and [pentagon](TetraStereo/Replication/GraphPentagon.lean) are convenient starting points.
* [Evidence](evidence) contains the two build plans, replay logs, module lists, source hashes and [133 distinct axiom reports](evidence/Axioms.log).
* [SHA256SUMS](SHA256SUMS) covers the other files in the archive. Use the instructions in [verification.md](verification.md) for independent replay in a prepared TetraStereo checkout.

The coauthor ChatGPT Astra is an AI system. This is an internal review package. It has not been submitted for publication.

## Rebuilding the paper

With Tectonic 0.17.0, the cached TeX bundle, Lato Regular and Bold, Liberation Serif and Liberation Mono installed, run the following in Bash from this folder. The new PDF goes into a separate directory.

```bash
mkdir -p rebuilt
cd source
tectonic --only-cached --reruns 2 --outdir ../rebuilt manuscript.tex
```
