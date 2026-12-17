import TetraStereo.Combinatorics.GeoTenModels
import TetraStereo.Combinatorics.GeoPlaneNine

/-!
# The remaining three-dimensional input as a statement about integer arrays

The statement does not mention primes, stabilization, or unit configurations.
The affine change in the definition of Covered need only recover the rows
over the rationals. All twelve list bounds are independent of this premise.
-/
namespace Zakharov
open Family Finset Filter
variable {n k d : ℕ}

def Full (b : Fin k → Row (Fin n)) :=
  ∀ c : ℤ, ∀ a : Fin k → ℤ,
    (∀ i, c + ∑ l, a l * b l i = 0) → c = 0 ∧ ∀ l, a l = 0

theorem Family.Free.full {f : Family d n} {b : Fin k → Row (Fin n)}
    (fre : f.Free b) : Full b := by
  intro c a ha
  have zero : ∀ᶠ j in (u : Filter ℕ), (c : ZMod (f.p j)) = 0 ∧
      ∀ l, (a l : ZMod (f.p j)) = 0 := by
    refine fre.mono fun j hj => hj c (fun l => a l) ?_
    intro i
    simpa only [Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_zero] using
      congrArg (Int.cast (R := ZMod (f.p j))) (ha i)
  constructor
  · by_contra hc
    obtain ⟨_,hz,hne⟩ := (zero.and (f.eventually_ne hc)).exists
    exact hne hz.1
  · intro l
    by_contra hl
    obtain ⟨_,hz,hne⟩ := (zero.and (f.eventually_ne hl)).exists
    exact hne (hz.2 l)

def Projects (b : Fin 3 → Row (Fin n)) :=
  ∃ z : Fin 2 → Row (Fin n), Full z ∧ HollowImage z ∧
    ∀ j, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, z j i = c + ∑ l, a l * b l i

/-- Only arrays with at least nine distinct sites enter the proof.
The distinction is essential when several labels coincide at one site. -/
def SolidClassification :=
  ∀ {m : ℕ} (b : Fin 3 → Row (Fin m)), Full b → HollowImage b →
    8 < (univ.image (fun i l => b l i)).card →
    Projects b ∨ Ten.Covered (fun i l => b l i)

theorem unit_sites {b : Fin 3 → Row (Fin n)}
    (hu : UnitConfig (fun i l => b l i)) (hn : 8 < n) :
    8 < (univ.image (fun i l => b l i)).card := by
  rw [card_image_of_injective _ (Ten.unit_inj hu),card_univ,Fintype.card_fin]
  exact hn

theorem Family.Base.four_sites {g : Family 4 n} (D : Base g 3)
    (hn : 16 < n) : 8 < (univ.image (fun i l => D.b l i)).card := by
  have le := card_le_mul_card_image (f:=fun i l => D.b l i) univ (L 1) fun z _ =>
    recurs_le stable_one (D.fiber (e:=1) _ z fun i hi => congrFun (mem_filter.mp hi).2)
  rw [card_univ,Fintype.card_fin,L_one] at le
  omega

assert_kernel_only unit_sites
assert_kernel_only Family.Base.four_sites

theorem Family.Base.project {f : Family d n} (B : Base f 3) (h : Projects B.b) :
    ∃ z : Fin 2 → Row (Fin n), (∀ j, f.Global (z j)) ∧ f.Free z ∧ HollowImage z := by
  obtain ⟨z,hz,ho,hr⟩ := h
  refine ⟨z,?_,f.free_of_integral _ hz,ho⟩
  intro j
  obtain ⟨c,a,ha⟩ := hr j
  rw [funext ha]
  exact B.affine a c

/-- Any excess over nine would already disprove a purely geometric covering
statement. In fact the missing array would have to be a unit configuration. -/
theorem three_missing (h : 9 < L 3) :
    ∃ b : Fin 3 → Row (Fin (L 3)), Full b ∧ HollowImage b ∧
      UnitConfig (fun i l => b l i) ∧ ¬ Projects b ∧ ¬ Ten.Covered (fun i l => b l i) := by
  obtain ⟨_,B,ho,no⟩ := three_extreme h
  refine ⟨B.b,B.free.full,ho,B.full_unit,?_,fun hc => h.not_ge (Ten.nine B.full_unit hc)⟩
  intro p
  obtain ⟨z,hz,hf,hh⟩ := B.project p
  exact no z hz hf hh

theorem three_eq (models : SolidClassification) : L 3 = 9 := by
  refine le_antisymm ?_ nine_le
  by_contra! h
  obtain ⟨b,hb,ho,hu,np,nc⟩ := three_missing h
  exact (models b hb ho (unit_sites (b:=b) hu (by omega))).elim np nc

assert_kernel_only Family.Free.full
assert_kernel_only Family.Base.project
assert_kernel_only three_missing
assert_kernel_only three_eq
end Zakharov
