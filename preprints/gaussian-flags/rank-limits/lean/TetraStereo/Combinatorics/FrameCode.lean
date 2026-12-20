import TetraStereo.Combinatorics.FrameOn
import TetraStereo.Combinatorics.AlphabetPlacementBlocks

/-! # Reading a coordinate frame from the coefficient function

The positive labels, together with their weights and signs, are intrinsic.
Zero-weight coordinates can be changed without being detected.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection
noncomputable section
variable {s : Finset ℕ} {a : Code} {g k : Perm} {b e : ℕ → Bool} {w v : ℕ → ℝ}
  {l : Label} {i j : ℕ}

def axisAt (g : Perm) (b : ℕ → Bool) (i : ℕ) := rename g (mark i (b i) 0)

lemma axesDistinct (g : Perm) {i j : ℕ} (h : i ≠ j) (b e : ℕ → Bool) :
    axisAt g b i ≠ axisAt g e j := by
  intro eq
  have r : mark i (b i) 0 = mark j (e j) 0 := (rename g).injective eq
  have u : Supported {i} (mark i (b i) 0) := mark_supported (by simp) _ _
  rw [r] at u
  exact AlphabetPlacement.exclusive u
    (mark_supported (Finset.mem_singleton_self _) _ _) (by simpa using h)

open scoped Classical in
lemma frame_value (s : Finset ℕ) (g : Perm) (b : ℕ → Bool) (w : ℕ → ℝ) (l : Label) :
    frame s g b w l = ∑ i ∈ s, if l = axisAt g b i then w i else 0 := by
  classical
  rw [frame,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have q : relevel (rename g (mark i (b i) 0)) 0 = axisAt g b i := rfl
  simp only [Pi.smul_apply,smul_eq_mul,point,q]
  split <;> simp

theorem frame_at (hi : i ∈ s) :
    frame s g b w (axisAt g b i) = w i := by
  classical
  rw [frame_value,Finset.sum_eq_single_of_mem i hi (fun j _ hj =>
    if_neg (axesDistinct _ hj.symm _ _)),if_pos rfl]

theorem frame_nonzero (x : frame s g b w l ≠ 0) :
    ∃ i ∈ s, l = axisAt g b i ∧ frame s g b w l = w i := by
  classical
  by_contra! h
  refine x ?_
  rw [frame_value]
  refine Finset.sum_eq_zero fun i hi => if_neg fun eq => ?_
  exact h i hi eq (by rw [eq,frame_at hi])

theorem frame_unique (z : frame s g b w = frame s k e v)
    (hi : i ∈ s) (a : w i ≠ 0) :
    ∃! j, j ∈ s ∧ axisAt g b i = axisAt k e j ∧ b i = e j ∧ w i = v j := by
  have r : frame s k e v (axisAt g b i) = w i := by rw [← z,frame_at hi]
  obtain ⟨j,hj,eq,u⟩ := frame_nonzero (r ▸ a : frame s k e v (axisAt g b i) ≠ 0)
  refine ⟨j,⟨hj,eq,congrArg Label.sign eq,r.symm.trans u⟩,?_⟩
  intro m hm
  by_contra d
  exact axesDistinct k d e e (hm.2.1.symm.trans eq)

theorem frame_recover (g : Perm) (s : Finset ℕ) (b e : ℕ → Bool) (w : ℕ → ℝ) (hi : i ∈ s) :
    frame s g b w (axisAt g e i) = if e i = b i then w i else 0 := by
  by_cases d : e i = b i
  · rw [if_pos d,show axisAt g e i = axisAt g b i by simp [axisAt,d],frame_at hi]
  rw [if_neg d]
  by_contra v
  obtain ⟨j,_,a,_⟩ := frame_nonzero v
  have ij : i = j := by_contra fun ne => axesDistinct g ne e b a
  subst j
  exact d (congrArg Label.sign a)

theorem On.nonnegative (x : On s a) (l : Label) : 0 ≤ a l := by
  obtain ⟨g,b,w,_,hw,rfl⟩ := x.frameForm
  by_cases v : frame s g b w l = 0
  · exact v.ge
  obtain ⟨i,_,_,e⟩ := frame_nonzero v
  rw [e]
  exact hw i

theorem On.localized (x : On s a) (y : a l ≠ 0) :
    Supported s l ∧ l.threshold = 0 := by
  obtain ⟨g,b,w,hg,_,rfl⟩ := x.frameForm
  obtain ⟨i,hi,rfl,_⟩ := frame_nonzero y
  exact ⟨rename_supported hg (mark_supported hi _ _),rfl⟩

#print axioms frame_at
#print axioms frame_nonzero
#print axioms frame_unique
#print axioms frame_recover
#print axioms On.nonnegative
#print axioms On.localized
end
end Graviterra.Seed
