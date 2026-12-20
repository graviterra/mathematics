import TetraStereo.Combinatorics.AlphabetPlacementDiagram

/-!
# Entropy of the entire placed code

The ordinary entropy limit includes the first signed layer and all
padding. No negligible set is discarded when evaluating the entropy.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet Real Fintype Filter SignedSelection SignedOrbit
open scoped Topology
noncomputable section
variable {A X Y : Type} [Fintype A]

theorem determined (f : A → X) (g : A → Y) (h : ∀ a b, f a = f b → g a = g b) :
    conditional f g = entropy f - entropy g := by
  have m (a : A) : mass (pair f g) a = mass f a := by
    apply le_antisymm
    · exact mass_le_of_refines _ f (fun _ _ e => congrArg Prod.fst e) _
    · exact mass_le_of_refines f (pair f g) (fun a b e => Prod.ext e (h a b e)) _
  rw [chain]
  simp only [entropy,m]

namespace Format
variable (C : Format) {n w K : ℕ} {v : ℝ → C.space → X} {first : ℝ}

def detailCost (K : ℕ) := 6 * K * log 2 + C.arity * C.sizeCost K

/-- The exact entropy surplus over the visible word is nonnegative
and uniformly small, including before the first negative loss. -/
theorem surplus (h : LossPath v first) (t : ℝ) (hn : 1 ≤ n) (ar : C.arity ≤ K)
    (pad : ((w - C.need n : ℕ) : ℝ) ≤ K * (√(n:ℝ) + 2)) :
    0 ≤ entropy (C.coded n w v first t) - entropy (observeCode C.pos (v t) n) ∧
    entropy (C.coded n w v first t) - entropy (observeCode C.pos (v t) n) ≤
      C.detailCost K * √(n:ℝ) := by
  haveI : Nonempty (Inputs C.radix n) := ⟨fun _ => ⟨0,by positivity⟩⟩
  haveI : Nonempty (Fin (2 ^ (w - C.need n))) := ⟨⟨0,by positivity⟩⟩
  let a := Equiv.refl (C.storage n w)
  let y := fun z : C.storage n w => observeCode C.pos (v t) n z.1
  have same : entropy y = entropy (observeCode C.pos (v t) n) :=
    entropy_fst _ _ (by positivity)
  have recov : ∀ x z, C.coded n w v first t x = C.coded n w v first t z → y x = y z :=
    fun _ _ e => congrArg Prod.fst e
  rw [← same,← determined _ _ recov]
  refine ⟨conditional_nonneg _ _,?_⟩
  obtain ⟨S,loss,core⟩ := pullCore (block C.pos n) a (blockLoss C.pos n)
  rw [card_fin] at loss
  have ex := exceptionCost S loss (C.paddedSize hn pad)
  refine (C.hidden a h t y id S (fun _ _ => rfl) core).trans ?_
  rw [detailCost,add_mul]
  exact add_le_add (C.paddedIndex hn ar pad) ex

theorem codedLimit (h : LossPath v first) (t : ℝ) (width : ℕ → ℕ) (ar : C.arity ≤ K)
    (pad : ∀ n, ((width n - C.need n : ℕ) : ℝ) ≤ K * (√(n:ℝ) + 2)) :
    Tendsto (fun n : ℕ => entropy (C.coded n (width n) v first t) / n)
      atTop (𝓝 (entropy (v t))) := by
  have u := profileLimit C.pos (v t)
  have r := Tendsto.div_atTop (tendsto_const_nhds (x := C.detailCost K))
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' u
    (show Tendsto (fun n : ℕ => entropy (observeCode C.pos (v t) n) / n +
      C.detailCost K / √(n:ℝ)) atTop (𝓝 (entropy (v t))) by simpa using u.add r)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (sub_nonneg.mp (C.surplus h t hn ar (pad n)).1) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [← sub_le_iff_le_add',← sub_div]
    refine (div_le_div_of_nonneg_right (C.surplus h t hn ar (pad n)).2 p.le).trans_eq ?_
    rw [div_eq_div_iff p.ne' (by positivity),mul_assoc,← sq,Real.sq_sqrt p.le]

end Format

namespace Diagram
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q)
  {f : ∀ n, ∀ j : Index q, D.source n j.1 ≃ D.target n j}
  (P : ∀ n, Layout q (D.source n) (D.target n) (f n))

/-- Even if every stage makes different choices of source and copy
locations, both normalized entropy profiles have the specified limit. -/
theorem placedLimit (j : Index q) {v : ℝ → (D.toFormat j).space → X} {first : ℝ}
    (h : LossPath v first) (t : ℝ) :
    Tendsto (fun n : ℕ => entropy (D.original (P n) j v first t) / n) atTop (𝓝 (entropy (v t))) ∧
    Tendsto (fun n : ℕ => entropy (D.moved (P n) j v first t) / n) atTop (𝓝 (entropy (v t))) := by
  constructor
  · have u := (D.fromFormat j).codedLimit (h.pull (D.move j.1 j.2)) t
      (fun n => D.width n j.1) (D.bounded j.1 none) (fun n => D.overhead n j.1 none)
    rw [← entropy_perm (D.move j.1 j.2) (v t)]
    refine u.congr' (Eventually.of_forall fun n => ?_)
    exact congrArg (fun z : ℝ => z/n)
      (entropy_perm ((P n).left j.1)
        ((D.fromFormat j).coded n (D.width n j.1) (fun u => v u ∘ D.move j.1 j.2) first t)).symm
  · refine ((D.toFormat j).codedLimit h t (fun n => D.width n j.1)
      (D.bounded j.1 (some j.2)) (fun n => D.overhead n j.1 (some j.2))).congr'
        (Eventually.of_forall fun n => ?_)
    exact congrArg (fun z : ℝ => z/n)
      (entropy_perm (D.transported (P n) j)
        ((D.toFormat j).coded n (D.width n j.1) v first t)).symm

end Diagram
#print axioms Format.surplus
#print axioms Format.codedLimit
#print axioms Diagram.placedLimit
end
end Graviterra.AlphabetPlacement
