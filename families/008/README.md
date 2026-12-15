# 008 · Musical ambiguity and multiscale reconstruction

**Can a list of intervals tell you which chord you heard?** Play C, C♯, E, F♯. Then play C, C♯, E♭, G. On a twelve-position pitch clock, measure the shorter distance between each pair of notes. Both chords contain every distance from one to six exactly once. No rotation or reversal turns one chord into the other.

[Try the two stencils with the full recording](../../experiments/)

[Hear all 20 seconds](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/assets/intervals.wav) · [Follow the score](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/music-and-rings.md) · [Read the molecular study](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/fiber-note.pdf)

> The source of ambiguity at one scale becomes the instrument of resolution at another.

## Turn each chord into a measuring tool

At eight seconds the recording switches to two patterns on a 24-step octave. Pick any two different offsets from 1 to 23. Count starting notes where the notes at both offsets clockwise are also present. The patterns agree on all 253 counts.

Make two four-hole stencils using the original chords’ step numbers. On this larger clock each step spans half the angle. Slide the stencil around and add the number of complete matches in both directions.

| Stencil | First pattern, 8–14 s | Second pattern, 14–20 s |
|---|---:|---:|
| 0, 1, 4, 6 | 2 | 2 |
| 0, 1, 3, 7 | 1 | 2 |

**Finite result.** Among 699,252 binary patterns up to rotation, directed counts through triples leave six ambiguous pairs after identifying reversals. Together these two stencils separate all six. The [enumeration](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/check_ring_music.py) checks all 256 four-hole stencils up to rotation and reversal. No single stencil separates more than four pairs. Combining directions before comparing triples leaves 68 pairs and raises the minimum to four stencils.

[Try the same two stencils on prime labels](ARITHMETIC.md). In a 17-step example every triple agrees. Recovering an unknown shift takes exactly three four-point tests chosen in advance.

## How far can the two questions go?

[Two four-note counts](MUSIC-MATH.md) distinguish the recorded patterns and their mirror images. On the 24-step clock, 172 patterns up to rotation choose exactly one note from every opposite pair. Given their interval counts, **four fixed tests or two adaptive tests** recover any of those patterns. Both bounds are sharp. The same study recovers the 17 arithmetic shifts in two adaptive measurements by rescaling a single stencil.

[Reconstructing a pitch pattern when some harmonics vanish](ANCHORED.md) explains why keeping two stencil holes one step apart suffices on whole families of clocks. The proof covers 18, 24, 30, 36, 42 and 72 steps. It uses the full collection of such counts. The two-test bound above is specific to the 24-step family.

## Why this matters for rings

The written construction places methyl groups around a common 72-carbon backbone. Two configurations have identical indexed R/S letters and identical inventories of element-labelled triangles, even including hydrogen. A different stencil, 0, 1, 4, 11, selects a shape of four outer methyl carbons that occurs three times in one configuration and twice in the other. These are exact model coordinates. Experimental resolution remains open. The stencil census is computational evidence, with no Lean certification claimed here.

**Earlier work.** The chords are the familiar [4-Z15 and 4-Z29](https://musictheory.pugetsound.edu/mt21c/ListsOfSetClasses.html). The 24-step pair already appears as P.4 in [Jan Simon’s thesis, Example 3.15](https://publications.rwth-aachen.de/record/698365/files/698365.pdf?subformat=pdfa#page=108). [Comparison M01](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/M.md#m01) gives the exact rotation and reflection. Priority for using these two stencils across scales remains open.

## Does the difference survive rounding?

**Yes, for this pair of models.** Pick four carbons from the 96 in either model. Round the six pair distances to the nearest picometre. Look for the following edge lengths, with the same numbering of all four corners throughout.

| Edge | 1–2 | 1–3 | 1–4 | 2–3 | 2–4 | 3–4 |
|---|---:|---:|---:|---:|---:|---:|
| Distance in pm | 441 | 1,605 | 3,185 | 1,236 | 3,100 | 2,550 |

The [finite check](../../verification/rounded_shape.py) counts **three** matches in the first paper example and **two** in the second. The audio presents these patterns in reverse order. The [five matches](../../verification/data/rounded-shape.txt) list the carbon numbers in the order of the four corners.

The verifier encloses all 4,560 carbon-pair distances in each model using integer interval arithmetic. Even if every distance changes independently by at most 0.18 pm **before rounding**, no pair can enter or leave any of the six bins used in this test. Other rounded distances can change. This bound concerns individual distances in the ideal models. It gives no error bound on atom positions or real instruments.

**Next test.** Can a different four-carbon shape distinguish the same pair with wider uncertainty in the individual distances?

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
