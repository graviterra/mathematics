import TetraStereo.Combinatorics.CubicResult

/-! # Incidences of vertices with nontrivial maximal supports

Count a support at a vertex exactly when the support contains that
vertex and at least one further vertex. Group the incidences by parity.
-/

namespace Zakharov.Lattice

open Finset Family
open scoped Classical

variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)} {i : Fin n}

noncomputable def nontrivialPeaks (b : Fin 5 → Row (Fin n)) :=
  (peaks b).filter (fun F => 1 < F.card)

noncomputable def incident (b : Fin 5 → Row (Fin n)) (i : Fin n) :=
  (nontrivialPeaks b).filter (fun F => i ∈ F)

noncomputable def degree (b : Fin 5 → Row (Fin n)) (i : Fin n) :=
  (incident b i).card

noncomputable def massAt (b : Fin 5 → Row (Fin n)) (c : Fin 5 → Fin 2) :=
  ∑ i ∈ vertexColor b c, degree b i

@[simp] theorem mem_nontrivialPeaks :
    F ∈ nontrivialPeaks b ↔ Peak b F ∧ 1 < F.card := by
  simp [nontrivialPeaks]

@[simp] theorem mem_incident :
    F ∈ incident b i ↔ F ∈ nontrivialPeaks b ∧ i ∈ F :=
  mem_filter

assert_kernel_only mem_nontrivialPeaks
assert_kernel_only mem_incident
#print axioms Zakharov.Lattice.mem_incident

end Zakharov.Lattice
