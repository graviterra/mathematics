import TetraStereo.Combinatorics.ThreeCode
import TetraStereo.Combinatorics.ThreePlane
import TetraStereo.Combinatorics.ThreeLayerCap

/-! # A relation on three sections is determined by two smaller sets of coefficients -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable [Fact p.Prime] {v : Fin n → Space p 5}

def QuadraticBound (p d : ℕ) [Fact p.Prime] : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : ι → Space p 4}, Hollow p x →
    ∃ E : Finset ι, E.card ≤ d ∧
      ∀ w : ι → ZMod p, Kills x w 3 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0

theorem section_defect {d : ℕ} (bound : QuadraticBound p d) (hv : Hollow p v) {S : Finset (Fin n)}
    {f g k : Fin n → ZMod p} (ff : Section v f) (gg : Section v g) (kk : Section v k)
    (large : 20 < (S.filter (fun i => f i = 0)).card)
    (cover : ∀ i ∈ S, f i = 0 ∨ g i = 0 ∨ k i = 0) :
    Defect v S (d + 30) := by
  let A := S.filter (fun i => f i = 0)
  let D := S.filter (fun i => f i ≠ 0 ∧ g i = 0)
  let C := S.filter (fun i => f i ≠ 0 ∧ g i ≠ 0)
  obtain ⟨r,hr⟩ := ff.project (S:=A) hv (fun i hi => (mem_filter.mp hi).2)
  obtain ⟨t,ht⟩ := gg.project (S:=D) hv (fun i hi => (mem_filter.mp hi).2.2)
  obtain ⟨u,hu⟩ := kk.project (S:=C) hv (fun i hi => by
    obtain ⟨h,ne,n⟩ := mem_filter.mp hi
    exact ((cover i h).resolve_left ne).resolve_left n)
  obtain ⟨B,e₂,β⟩ := bound ht
  obtain ⟨J,e₃,γ⟩ := three_affine_cap hu
  let K := B.image Subtype.val
  let M := J.image Subtype.val
  refine ⟨K ∪ M,?_,?_⟩
  · have eb : K.card ≤ d := card_image_le.trans e₂
    have ec : M.card ≤ 30 := card_image_le.trans e₃
    exact (card_union_le K M).trans (Nat.add_le_add eb ec)
  intro w hw off zero
  have outsideC (i) (hi : i ∉ C) : w i * f i * g i = 0 := by
    by_cases h : i ∈ S
    · by_cases hf : f i = 0
      · rw [hf,mul_zero,zero_mul]
      have hg : g i = 0 := by
        by_contra ne
        exact hi (mem_filter.mpr ⟨h,hf,ne⟩)
      rw [hg,mul_zero]
    rw [off i h,zero_mul,zero_mul]
  have fk := ff.mul (d:=3) hw
  have fgk := gg.mul (d:=2) fk
  have zc := γ _ (kill_project fgk outsideC u) (fun i hi => by
    have h := zero i.val (mem_union_right _ (mem_image_of_mem Subtype.val hi))
    simp [h])
  have outsideD (i) (hi : i ∉ D) : w i * f i = 0 := by
    by_cases h : i ∈ S
    · by_cases hf : f i = 0
      · rw [hf,mul_zero]
      have hg : g i ≠ 0 := fun eq => hi (mem_filter.mpr ⟨h,hf,eq⟩)
      exact (mul_eq_zero.mp (zc ⟨i,mem_filter.mpr ⟨h,hf,hg⟩⟩)).resolve_right hg
    rw [off i h,zero_mul]
  have zd := β _ (kill_project fk outsideD t) (fun i hi => by
    have h := zero i.val (mem_union_left _ (mem_image_of_mem Subtype.val hi))
    simp [h])
  have outsideA (i) (hi : i ∉ A) : w i = 0 := by
    by_cases h : i ∈ S
    · have hf : f i ≠ 0 := fun eq => hi (mem_filter.mpr ⟨h,eq⟩)
      apply (mul_eq_zero.mp (show w i * f i = 0 from ?_)).resolve_right hf
      by_cases d : i ∈ D
      · exact zd ⟨i,d⟩
      exact outsideD i d
    exact off i h
  have za : (fun i : ↥A => w i.val) = 0 := by
    by_contra ne
    have h := layer_cubic_small hr (kill_project hw outsideA r) ne
    rw [Fintype.card_coe] at h
    exact large.not_ge h
  intro i
  by_cases hi : i ∈ A
  · exact congrFun za ⟨i,hi⟩
  exact outsideA i hi

assert_kernel_only section_defect
end Zakharov.Lattice
