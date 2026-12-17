import TetraStereo.Combinatorics.TernaryActual
import TetraStereo.Combinatorics.NarrowBound

/-! # A numerical bound with no supplied matching, routes, palette or ticket hypothesis -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B : Finset (Fin n)}
  {x y z w : Pt} {s : Finset (Fin n)}
variable {U : Finset (Finset (Fin n))} {q : ↥U → Pt} {p : ↥s → ↥s} {a : ↥s → Pt}
  {G : Finset (Fin n)}
noncomputable def singles (b : Fin 5 → Row (Fin n)) :=
  univ.filter (fun G => ∃! y, Site b G y)

@[simp] theorem mem_singles : F ∈ singles b ↔ ∃! y, Site b F y := by
  simp [singles]

theorem palette_limit (ho : HollowImage b) (hu : UnitConfig (vertex b)) (low : Scarce b s)
    (hF : F ∈ singles b) :
    2 * (s.card + (singles b).card) ≤ 244 + F.card ∧
    s.card + (singles b).card ≤ 138 ∧
    (F.card ≤ 32 → s.card + (singles b).card ≤ 137) := by
  have ex (i : ↥(singles b)) : ∃ q, Lone b i.val q := by
    obtain ⟨q,hq,uniq⟩ := mem_singles.mp i.property
    exact ⟨q,hq,uniq⟩
  choose r hr using ex
  obtain ⟨p,w,hp,ha⟩ := match_colors hu low
  have inj := key_inj hu ha hr
  let f : ↥(singles b) := ⟨F,hF⟩
  have atF := at_private ha hr inj f
  have le : 2 * (s.card + (singles b).card) ≤ 244 + F.card := by
    rw [←palette_card inj]
    exact atF.bound
  have peak : Peak b F := atF.site.peak
  have large := peak_cap_33 ho hu peak
  refine ⟨le,by omega,fun cap => ?_⟩
  rw [←palette_card inj]
  exact atF.routed_limit ho hu cap ∅ (by simp)
    (fun i _ => actual_routes hp ha inj peak i)

theorem small_face_limit (ho : HollowImage b) (hu : UnitConfig (vertex b))
    (low : Scarce b univ) (hF : F ∈ singles b) (cap : F.card ≤ 32) :
    n + (singles b).card ≤ 137 := by
  simpa using (palette_limit ho hu low hF).2.2 cap

assert_kernel_only palette_limit
assert_kernel_only small_face_limit
#print axioms Zakharov.Lattice.Ternary.palette_limit
#print axioms Zakharov.Lattice.Ternary.small_face_limit
end Zakharov.Lattice.Ternary
