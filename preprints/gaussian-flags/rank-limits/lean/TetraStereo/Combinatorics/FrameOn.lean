import TetraStereo.Combinatorics.SeedBase

/-! # Common coordinates for the represented seed

A support derivation admits a common coordinate frame. One
simultaneous relabeling suffices for all its summands.
The relabeling itself need not be unique.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection
noncomputable section

variable {s t : Finset ℕ} {a : Code} {g k : Perm} {b : ℕ → Bool} {w : ℕ → ℝ}

def frame (s : Finset ℕ) (g : Perm) (b : ℕ → Bool) (w : ℕ → ℝ) : Code :=
  ∑ i ∈ s, w i • point (rename g (mark i (b i) 0))

theorem moveFrame (s : Finset ℕ) (g k : Perm) (b : ℕ → Bool) (w : ℕ → ℝ) :
    actCode g (frame s k b w) = frame s (g*k) b w := by
  simp only [frame,map_sum,map_smul,movePoint,rename_mul,Equiv.Perm.mul_apply]

theorem frame_on (hg : Within s g.val) (hw : ∀ i ∈ s, 0 ≤ w i) :
    On s (frame s g b w) := by
  rw [← mul_one g, ← moveFrame]
  refine On.relabel hg ?_
  simp only [frame,rename_one,Equiv.Perm.one_apply]
  clear hg
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have h : On {j} (w j • point (mark j (b j) 0)) :=
      .scale (hw j (by simp)) (.basic (mark_supported (by simp) _ _))
    simpa only [Finset.singleton_union] using On.add (by simpa using hj : Disjoint ({j} : Finset ℕ) s)
      h (ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)))

theorem On.frameForm (x : On s a) :
    ∃ (g : Perm) (b : ℕ → Bool) (w : ℕ → ℝ), Within s g.val ∧
      (∀ i, 0 ≤ w i) ∧ a = frame s g b w := by
  induction x with
  | zero s =>
    exact ⟨1,fun _ => true,fun _ => 0,Within.one _,fun _ => le_rfl,by simp [frame]⟩
  | @basic s l h =>
    obtain ⟨i,hi,g,hg,e⟩ := h
    refine ⟨g,fun _ => l.sign,fun j => if j = i then 1 else 0,hg,?_,?_⟩
    · intro j; dsimp only; split <;> norm_num
    unfold frame
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [hj])]
    dsimp only
    rw [if_pos rfl,one_smul]
    conv_lhs => rw [e]
    rfl
  | @scale s a c hc _ ih =>
    obtain ⟨g,b,w,hg,hw,rfl⟩ := ih
    refine ⟨g,b,fun i => c*w i,hg,fun i => mul_nonneg hc (hw i),?_⟩
    simp only [frame,Finset.smul_sum,mul_smul]
  | @add s t a d hs _ _ h₁ h₂ =>
    obtain ⟨g,b,w,hg,hw,rfl⟩ := h₁
    obtain ⟨k,e,v,hk,hv,rfl⟩ := h₂
    refine ⟨g*k,(fun i => if i ∈ s then b i else e i),
      (fun i => if i ∈ s then w i else v i),
      (hg.mono Finset.subset_union_left).mul (hk.mono Finset.subset_union_right),?_,?_⟩
    · intro i; dsimp only; split; exact hw _; exact hv _
    unfold frame
    dsimp only
    rw [Finset.sum_union hs]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos hi,if_pos hi,rename_mul,Equiv.Perm.mul_apply,
        mark_fixed hk (Finset.disjoint_left.mp hs hi)]
    apply Finset.sum_congr rfl
    intro i hi
    have he := Finset.disjoint_left.mp hs.symm hi
    rw [if_neg he,if_neg he,commute hg hk hs,rename_mul,Equiv.Perm.mul_apply,mark_fixed hg he]
  | @relabel s a k hk _ ih =>
    obtain ⟨g,b,w,hg,hw,rfl⟩ := ih
    exact ⟨k*g,b,w,hk.mul hg,hw,moveFrame _ _ _ _ _⟩
  | @mono s t a st _ ih =>
    obtain ⟨g,b,w,hg,hw,rfl⟩ := ih
    refine ⟨g,b,fun i => if i ∈ s then w i else 0,hg.mono st,?_,?_⟩
    · intro i; dsimp only; split; exact hw _; exact le_rfl
    unfold frame
    rw [← Finset.sum_subset st (f := fun i => (if i ∈ s then w i else 0) •
      point (rename g (mark i (b i) 0))) (fun i _ hi => by simp [hi])]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi]

theorem on_iff :
    On s a ↔ ∃ (g : Perm) (b : ℕ → Bool) (w : ℕ → ℝ), Within s g.val ∧
      (∀ i, 0 ≤ w i) ∧ a = frame s g b w := by
  refine ⟨On.frameForm,?_⟩
  rintro ⟨g,b,w,hg,hw,rfl⟩
  exact frame_on hg (fun i _ => hw i)

#print axioms moveFrame
#print axioms frame_on
#print axioms On.frameForm
#print axioms on_iff
end
end Graviterra.Seed
