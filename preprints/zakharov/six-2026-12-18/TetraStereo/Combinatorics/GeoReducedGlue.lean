import TetraStereo.Combinatorics.GeoReducedFacets
import TetraStereo.Combinatorics.GeoActualGain

/-!
# Gluing the necessary tetrahedral patches

An occupied edge must belong to at least one original facet with a
gain. This includes the case of two exceptional facets whose common
edge is empty. A nonempty comparison at the centre of an exceptional
facet forces a gain on its reduced support. An unused facet does not
count against the number of patches available for gluing.
-/
namespace Zakharov.Family
open Finset Face Specialize
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3}

theorem TwoGain.first_patch {I : Support (Fin n)} (h : f.TwoGain B.b I) :
    f.PatchGain B.b I := by
  obtain ⟨r,_,hr,_,ng,_⟩ := h
  refine ⟨r,hr,?_⟩
  rintro ⟨m,c,hm,a,ha⟩
  apply ng
  exact ⟨m,hm,fun j => j.elim c a,fun i hi => by
    simpa [Fintype.sum_option, layers, extra] using ha i hi⟩

namespace Tetra
variable (P : Tetra B)

/-- Only occupied shared edges impose a condition on the original facets. -/
def Edges :=
  ∀ j k, j ≠ k → (∃ i, facet P.c j i ∧ facet P.c k i) →
    f.PatchGain B.b (facet P.c j) ∨ f.PatchGain B.b (facet P.c k)

noncomputable def necessary (j : I) : Support (Fin n) :=
  if f.PatchGain B.b (facet P.c j) then facet P.c j else P.core j

theorem necessary_cover (hp : Cover.Pulls B P.coord) (edge : P.Edges)
    (w : Comparison (Fin n)) (hw : ∀ j, w.agrees (B.b j)) :
    ∃ j, w.On (P.necessary j) ∧ f.PatchGain B.b (P.necessary j) := by
  have original (j) (on : w.On (facet P.c j)) (gain : f.PatchGain B.b (facet P.c j)) :
      ∃ j, w.On (P.necessary j) ∧ f.PatchGain B.b (P.necessary j) := by
    refine ⟨j,?_⟩
    rw [necessary,if_pos gain]
    exact ⟨on,gain⟩
  rcases P.core_or_edge w hw with ⟨j,hj⟩ | ⟨j,k,ne,hj,hk⟩
  · by_cases gain : f.PatchGain B.b (facet P.c j)
    · exact original j (fun t => P.core_sub j _ (hj.on_reduced t)) gain
    refine ⟨j,?_⟩
    rw [necessary,if_neg gain]
    exact ⟨hj.on_reduced,P.core_gain hp j ⟨w,hj⟩⟩
  · obtain ⟨t,_,_⟩ := w.mixed
    exact (edge j k ne ⟨w.left t,hj t,hk t⟩).elim (original j hj) (original k hk)

theorem all_deficient (hp : Cover.Pulls B P.coord) (hn : L 5 < n) (edge : P.Edges) :
    ∀ j, f.PatchGain B.b (P.necessary j) ∧ ¬ f.TwoGain B.b (P.necessary j) := by
  let D := univ.filter fun j =>
    f.PatchGain B.b (P.necessary j) ∧ ¬ f.TwoGain B.b (P.necessary j)
  intro j
  by_contra miss
  have lt : #D < #(univ : Finset I) :=
    card_lt_card ⟨filter_subset _ _,fun le => miss (mem_filter.mp (le (mem_univ j))).2⟩
  have small : Fintype.card (↥D) ≤ 3 := by
    rw [Fintype.card_coe]
    rw [card_univ,Fintype.card_fin] at lt
    omega
  apply hn.not_ge
  refine f.fewPlus (d:=3) B.b B.mem B.free (fun g : ↥D => P.necessary g.val) small ?_
    (fun g => (mem_filter.mp g.property).2.1)
  intro w hw
  obtain ⟨a,ha,hg⟩ := P.necessary_cover hp edge w hw
  by_cases full : f.TwoGain B.b (P.necessary a)
  · exact Or.inr ⟨P.necessary a,ha,full⟩
  · exact Or.inl ⟨⟨a,mem_filter.mpr ⟨mem_univ _,hg,full⟩⟩,ha⟩

theorem no_full (hp : Cover.Pulls B P.coord) (hn : L 5 < n) (edge : P.Edges) :
    ∀ j, ¬ f.TwoGain B.b (facet P.c j) := by
  intro j full
  have no := (P.all_deficient hp hn edge j).2
  rw [necessary,if_pos full.first_patch] at no
  exact no full

theorem mass_twenty (models : SolidClassification) (hp : Cover.Pulls B P.coord)
    (hn : L 5 < n) (edge : P.Edges) (d : I) : mass (facet P.c d) ≤ 20 := by
  have choose : ∀ d : I, ∃ a b c, Distinct a b c d := by decide +kernel
  obtain ⟨a,b,c,hd⟩ := choose d
  by_contra! big
  apply P.no_full hp hn edge d
  apply P.facet_gain21 models hp hd hn
  rw [P.face_mass hd]
  exact big

assert_kernel_only necessary_cover
assert_kernel_only all_deficient
assert_kernel_only no_full
assert_kernel_only mass_twenty
end Tetra
end Zakharov.Family
