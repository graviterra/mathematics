# Independent source review of the signed circuit construction

I checked the eight Lean modules listed below against the stated circuit claim, through `LeapGateMotion`. All names below are relative to `TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple`. I found no gap in that scope. I matched source hashes to successful focused build records and inspected the proofs and dependencies. This review did not rerun Lean.

* `LeapGate.Circuit.realize` uses rational affine stages, free fan-out through retained wires, and binary products. An input consumes one slot. Each product adds two slots, so the witness has exactly n + 2b slots. This is an existence theorem. No minimality or bound on rational bit sizes follows. Zero slots give the empty case.
* `Chain.probe_present`, `probe_topology`, `connected`, `observed_eq` and `ray_normalized` tie these readings to present atoms of one connected, translated chain with three ordered E sites per ring. All four signed normals per site have the same normalized projection. The free variables are one normal per ring at fixed atom positions. Affine rows may couple distant rings.
* The decoded quantities are H = p₀², X = (5/3)p₀a and S = a² for a = −p₁ + 3p₂/4. The H pin, X drive and carrier signs select the single chart branch for |t| ≤ 1/8. Centering the two product inputs at their rational reference values, scaling both sums into this interval, then undoing the shift after polarization reproduces their product. `Layout.Good.margin` gives normalized carrier projection strictly above 63/100 for every exact lifted slot.
* `Layout.Good.unique`, `Layout.Good.bilipschitz`, `Realizes.correct` and `Realizes.motion` give the inverse on the legal set, circuit-dependent linear correction and continuous trajectory transfer. Motion predicates see decoded inputs and outputs. Continuity is on the chosen set, while box or legality holds at every parameter. Error is measured on the affine residuals and decoded inputs, with unit length and strict signs exact. The field norm is the maximum of per-slot Euclidean norms.
* Two boundary tests explain these assumptions. Negating an exact normal preserves every squared reading and violates the carrier signs. For `Layout.start 1`, the signed vector chart(7/25) = (375,176,468)/625 satisfies both structural rows exactly and reads 56/25. The input-box condition, or an input tolerance relative to a box point, is therefore essential.

## Reviewed SHA-256 values

```
7963aaae58809c87a75b736bd103474c0183c0d730613013462e28749c57baf1  LeapGateChart.lean
c932a95e4353c560783107e10d18ff33581f98a05c5f9ccdec63fe1175b1f9ba  LeapGateStability.lean
8331d78ae7803a80612c29f54db00096e03dc00738a758c3e341657daffe0671  LeapGateWire.lean
7e8a1b7183394df58cf039454f8929feb6e35ed369e9529199bf67213c44357b  LeapGateLayout.lean
75410721899f7ed41250412af8e3126cc4b999e7b437547c6601f37545310615  LeapGateExtend.lean
0a3fa36f10384a5162e729c51af78b0c012a8762836006dd83fbc55299337e16  LeapGateProduct.lean
0480c4ceded0cb1348c043fc125765d9d551dae1a7fd79bb403cbcf8f97cd52a  LeapGateCircuit.lean
1f08a2f3a55fe8a6121b41f6e8711375c7083cfe30e706808ff9cffb4ccd264d  LeapGateMotion.lean
```
