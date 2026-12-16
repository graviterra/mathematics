# One direction and four marks determine a spatial ring

**TetraStereo research manuscript · 16 December 2026**

[**Read the nine-page PDF**](four-marks.pdf) · [Try a flip](https://www.graviterra.org/discoveries#four-marks) · [Read online](manuscript.md) · [Proof guide](BUILDING.md) · [Download the complete package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/four-marks/2026-12-16/reproduction.zip)

A single drawing and 22 edge lengths admit **705,432** closed assignments of depth. Just **2,730** give a simple polygon. Pick one of two directions and any four of 15 slots. That is an exact description of one of the survivors.

[![A ring with five projected edges through the origin and a simple lift on eight depth levels.](ring.svg)](https://www.graviterra.org/discoveries#four-marks)

## What happens when one vertex moves?

Move the mark at slot 2 into slot 3. The two paths still agree, and only the shared endpoint B changes depth. In the example below it drops from 7 to 5. Each direction gives a connected set of 1,365 assignments. A shortest route within it needs at most 44 flips.

![Moving one mark lowers the shared endpoint.](slide.svg)

The argument holds for a family of cycles of every size $4n+2$ with $n\geq3$. The [history in Section 7](manuscript.md#7-historical-context-and-scope-of-the-result) connects an orthographic loop equation to token graphs. The fixed drawing forces a central run of equal signs. This is why moving around a closed ring leads to four tokens on a **path**.

The model fixes the projection and the labelled vertices. It counts simple polygons with zero-thickness edges, retaining reflections. A flip compares two endpoint assignments. No continuous molecular motion, energy or chemical stability follows.

## Reproduce the result

* Open [ring.html](ring.html) locally for the interactive example. The initial setting attains the eight-level minimum.
* Run `node verify.mjs` here. The [independent census](verify.mjs) tests actual intersections for 14, 18 and 22 edges and checks every candidate one-vertex flip in the simple lifts. Compare with [counts.txt](counts.txt).
* Follow [BUILDING.md](BUILDING.md) for the 31 checked ring targets and their dependencies. The [source for the PDF](typesetting/) uses Tectonic and the included vector figures.
* Cite as Graviterra, TetraStereo. *One direction and four marks determine a spatial ring*. Research manuscript, 16 December 2026. [Public edition](https://github.com/graviterra/mathematics/tree/main/preprints/four-marks/2026-12-16).

