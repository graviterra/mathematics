import TetraStereo.ZakharovLower

/-!
# Patching intrinsic configurations

A support is recorded as a predicate. A chart can be reduced to a smaller
support or split in adjacent layers. The only global datum needed below is
a simultaneous integer lift with local generation of the obstructing rows.
-/
namespace Zakharov
open Finset

variable {ι κ : Type} {d n : ℕ}

namespace Comparison
variable {w : Comparison ι} {u v : ι → ℤ}

def On (w : Comparison ι) (I : ι → Prop) := ∀ i, I (w.left i)
def Integral (w : Comparison ι) (u : ι → ℤ) :=
  ∃ z : ℤ, ∑ i, u (w.left i) = (w.len : ℤ) * z

theorem agrees.integral (h : w.agrees u) : w.Integral u :=
  ⟨_, h⟩

theorem On.right_mem {I : ι → Prop} (h : w.On I) (j : w.terms) : I (w.right j) := by
  obtain ⟨i, hi⟩ := w.support j
  rw [← hi]
  exact h i

theorem agrees.congr (h : w.agrees u) (he : ∀ i, u (w.left i) = v (w.left i)) :
    w.agrees v := by
  have he' (j : w.terms) : u (w.right j) = v (w.right j) := by
    obtain ⟨i, hi⟩ := w.support j
    rw [← hi]
    exact he i
  unfold agrees at *
  simpa only [he, he'] using h

theorem constant (w : Comparison ι) (c : ℤ) : w.agrees (fun _ => c) := by
  simp [agrees, ← Finset.sum_mul, w.mass]

theorem agrees.plus (h : w.agrees u) (g : w.agrees v) :
    w.agrees (fun i => u i + v i) := by
  unfold agrees at *
  simp only [mul_add, Finset.sum_add_distrib, h, g]

theorem agrees.scale (h : w.agrees u) (k : ℤ) : w.agrees (fun i => k * u i) := by
  unfold agrees at *
  rw [← Finset.mul_sum, h, mul_left_comm k, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _))

theorem agrees.cancel {k : ℤ} (hk : k ≠ 0) (h : w.agrees (fun i => k * u i)) :
    w.agrees u := by
  unfold agrees at *
  apply mul_left_cancel₀ hk
  rw [← Finset.mul_sum] at h
  rw [h, mul_left_comm k]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem sum_rows (s : Finset κ) (R : κ → ι → ℤ) (h : ∀ i, w.agrees (R i)) :
    w.agrees (fun i => ∑ k ∈ s, R k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w.constant 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).plus ih

theorem Integral.binary (h : w.Integral u)
    (hb : ∀ i, u (w.left i) = 0 ∨ u (w.left i) = 1) :
    (∀ i, u (w.left i) = 0) ∨ (∀ i, u (w.left i) = 1) := by
  obtain ⟨z, hz⟩ := h
  by_cases hlo : z ≤ 0
  · left
    by_contra hn
    push_neg at hn
    obtain ⟨j, hj⟩ := hn
    have hpos : 0 < ∑ i, u (w.left i) :=
      Finset.sum_pos' (fun i _ => by have := hb i; omega)
        ⟨j, mem_univ j, by have := hb j; omega⟩
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hlo))
      (hz ▸ hpos)
  · right
    by_contra hn
    push_neg at hn
    obtain ⟨j, hj⟩ := hn
    have hlt : ∑ i, u (w.left i) < ∑ _ : Fin w.len, (1:ℤ) :=
      Finset.sum_lt_sum (fun i _ => by have := hb i; omega)
        ⟨j, mem_univ j, by have := hb j; omega⟩
    have hge : (w.len : ℤ)*1 ≤ (w.len : ℤ)*z :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hz] at hlt
    exact hge.not_gt hlt

def map (w : Comparison ι) (f : ι → κ)
    (h : ∀ i j, f (w.left i) = f (w.left j) → w.left i = w.left j) :
    Comparison κ where
  len := w.len
  left := f ∘ w.left
  mixed := by
    obtain ⟨i,j,hij⟩ := w.mixed
    exact ⟨i,j,fun he => hij (h i j he)⟩
  terms := w.terms
  right := f ∘ w.right
  support := by
    intro j
    obtain ⟨i,hi⟩ := w.support j
    exact ⟨i,congrArg f hi⟩
  coeff := w.coeff
  mass := w.mass

end Comparison

theorem unit_reindex {X : Configuration ι d} (hX : UnitConfig X)
    (f : κ ↪ ι) : UnitConfig (fun i => X (f i)) := by
  intro w hw
  exact hX (w.map f fun _ _ he => f.injective he) hw

def pairLift (X : Configuration ι d) : Configuration (Fin 2 × ι) (d+1) :=
  fun x => Fin.cons ((x.1.val : ℤ)) (X x.2)

theorem unit_pairLift {X : Configuration ι d} (hX : UnitConfig X) :
    UnitConfig (pairLift X) := by
  intro w hw
  have hl : w.agrees (fun x => (x.1.val : ℤ)) := by simpa [pairLift] using hw 0
  have levels := hl.integral.binary (fun i => by
    have := (w.left i).1.isLt
    omega)
  have hinj (i j : Fin w.len) (he : (w.left i).2 = (w.left j).2) : w.left i = w.left j := by
    refine Prod.ext (Fin.ext ?_) he
    rcases levels with h|h <;> have := h i <;> have := h j <;> omega
  apply hX (w.map Prod.snd hinj)
  intro j
  simpa only [pairLift, Fin.cons_succ, Comparison.agrees, Comparison.map, Function.comp_apply]
    using hw j.succ

theorem dimension_step (d : ℕ) : 2 * L d ≤ L (d+1) := by
  obtain ⟨X,hX⟩ := lAttained d
  have he : Fintype.card (Fin (2*L d)) ≤ Fintype.card (Fin 2 × Fin (L d)) := by simp
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le he
  exact le_csSup (lBounded (d+1))
    (show 2 * L d ∈ lSizes (d+1) from ⟨_, unit_reindex (unit_pairLift hX) f⟩)

abbrev Support (ι : Type) := ι → Prop
abbrev Row (ι : Type) := ι → ℤ
abbrev BoundedRows (ι : Type) := Support ι → Row ι → Prop

/-- Clearing denominators in a rational affine relation on a patch. -/
def Generated (X : Configuration ι d) (I : Support ι) (r : Row ι) : Prop :=
  ∃ k c : ℤ, k ≠ 0 ∧ ∃ a : Fin d → ℤ, ∀ i, I i → k * r i = c + ∑ j, a j * X i j

theorem Generated.agrees {X : Configuration ι d} {I : Support ι} {r : Row ι}
    {w : Comparison ι} (hg : Generated X I r) (hw : w.On I)
    (he : ∀ j, w.agrees (fun i => X i j)) : w.agrees r := by
  obtain ⟨k,c,hk,a,ha⟩ := hg
  apply Comparison.agrees.cancel hk
  apply ((w.constant c).plus (Comparison.sum_rows univ (fun j i => a j * X i j)
    fun j => (he j).scale (a j))).congr
  exact fun i => (ha _ (hw i)).symm

def Comparison.imageSupport (w : Comparison ι) : Support ι := fun i => ∃ j, w.left j = i

/-- Restricted-row conclusion of the Haar obstruction in Wu–Peng Lemma 5.1. -/
def HaarObstruction (D : BoundedRows ι) : Prop :=
  ∀ w : Comparison ι, (∀ r, D w.imageSupport r → w.Integral r) → False

def Patch (X : Configuration ι d) (D : BoundedRows ι) (I : Support ι) : Prop :=
  ∀ J : Support ι, (∀ i, J i → I i) → ∀ r, D J r → Generated X J r

def Covers (X : Configuration ι d) (D : BoundedRows ι) (I : Support ι) : Prop :=
  ∀ w : Comparison ι, (∀ j, w.agrees (fun i => X i j)) → w.On I →
    ∃ J, w.On J ∧ Patch X D J

theorem Patch.covers {X : Configuration ι d} {D : BoundedRows ι} {I : Support ι}
    (h : Patch X D I) : Covers X D I := fun _ _ hw => ⟨I, hw, h⟩

theorem adjacent_children {X : Configuration ι d} {D : BoundedRows ι} {I : Support ι}
    {r : Row ι} (gen : Generated X I r) (bin : ∀ i, I i → r i = 0 ∨ r i = 1)
    (h₀ : Covers X D (fun i => I i ∧ r i = 0))
    (h₁ : Covers X D (fun i => I i ∧ r i = 1)) : Covers X D I := by
  intro w he hw
  rcases (gen.agrees hw he).integral.binary (fun i => bin _ (hw i)) with h|h
  · exact h₀ w he fun i => ⟨hw i, h i⟩
  · exact h₁ w he fun i => ⟨hw i, h i⟩

theorem glue {X : Configuration ι d} {D : BoundedRows ι} (hH : HaarObstruction D)
    (cover : Covers X D (fun _ => True)) : UnitConfig X := by
  intro w he
  obtain ⟨I, hI, hp⟩ := cover w he fun _ => trivial
  apply hH w
  intro r hr
  have hi : ∀ i, w.imageSupport i → I i := by
    rintro _ ⟨j,rfl⟩
    exact hI j
  exact ((hp w.imageSupport hi r hr).agrees (fun i => ⟨i,rfl⟩) he).integral

assert_kernel_only Zakharov.dimension_step
assert_kernel_only Zakharov.adjacent_children
assert_kernel_only Zakharov.glue

end Zakharov
