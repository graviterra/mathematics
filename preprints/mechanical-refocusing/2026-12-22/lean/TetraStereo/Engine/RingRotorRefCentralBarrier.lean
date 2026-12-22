import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCentralVirial

/-!
# Collision barriers under superposition

A common low energy bound makes each contribution individually bounded
above, because all the others are bounded below. This gives exact simultaneous
cutoffs even when different interactions have different collision sets.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured

open Set
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Ω Λ : Set X} {U V : X → ℝ} {F G : X → X} {a b A B : ℝ}

structure BarrierSystem (Ω : Set X) (F : X → X) (U : X → ℝ) (a A : ℝ) : Prop where
  work : WorkOn Ω F U
  lower : ∀ x ∈ Ω, -a ≤ U x
  floor : Floor Ω F U A
  models : ∀ E, ∃ H Q, Cutoff Ω F U E H Q

theorem BarrierSystem.bounded_model (h : BarrierSystem Ω F U a A) (E : ℝ) :
    ∃ H Q, Cutoff Ω F U E H Q ∧ ∀ x, -a ≤ Q x := by
  obtain ⟨H,Q,c⟩ := h.models (max E (-a))
  refine ⟨H,Q,⟨c.work,c.regular,c.bound,fun x hx =>
    c.agree x (hx.trans_le (le_max_left _ _)),fun x hx ht =>
    c.cover x hx (ht.trans_le (le_max_left _ _))⟩,fun x => ?_⟩
  rcases lt_or_ge (Q x) (max E (-a)) with ht | ht
  · obtain ⟨hx,_,he⟩ := c.agree x ht
    rw [he]
    exact h.lower _ hx
  · exact (le_max_right _ _).trans ht

theorem BarrierSystem.add (f : BarrierSystem Ω F U a A) (g : BarrierSystem Λ G V b B) :
    BarrierSystem (Ω ∩ Λ) (F+G) (U+V) (a+b) (A+B) := by
  refine ⟨?_,?_,?_,fun E => ?_⟩
  · intro x hx
    rw [Pi.add_apply,neg_add,map_add]
    exact (f.work x hx.1).add (g.work x hx.2)
  · intro x hx
    rw [neg_add,Pi.add_apply]
    exact add_le_add (f.lower x hx.1) (g.lower x hx.2)
  · intro x hx
    rw [Pi.add_apply,Pi.add_apply,inner_add_right]
    linarith only [f.floor x hx.1,g.floor x hx.2]
  obtain ⟨H,Q,c,hq⟩ := f.bounded_model (E+b)
  obtain ⟨K,R,d,hr⟩ := g.bounded_model (E+a)
  refine ⟨H+K,Q+R,?_,c.regular.add d.regular,?_,?_,?_⟩
  · intro x
    rw [Pi.add_apply,neg_add,map_add]
    exact (c.work x).add (d.work x)
  · obtain ⟨C,hc⟩ := c.bound
    obtain ⟨D,hd⟩ := d.bound
    exact ⟨C+D,fun x => (norm_add_le _ _).trans (add_le_add (hc x) (hd x))⟩
  · intro x hx
    rw [Pi.add_apply] at hx
    obtain ⟨hu,hf,eq⟩ := c.agree x (by linarith only [hx,hr x])
    obtain ⟨hv,hg,er⟩ := d.agree x (by linarith only [hx,hq x])
    exact ⟨⟨hu,hv⟩,congrArg₂ (·+·) hf hg,congrArg₂ (·+·) eq er⟩
  · intro x hx ht
    rw [Pi.add_apply] at ht
    have eq := c.cover x hx.1 (by linarith only [ht,g.lower _ hx.2])
    have er := d.cover x hx.2 (by linarith only [ht,f.lower _ hx.1])
    exact congrArg₂ (·+·) eq er

theorem BarrierSystem.zero : BarrierSystem (univ : Set X) 0 0 0 0 := by
  have hw : Work (0 : X → X) 0 := by
    intro x
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x)
  refine ⟨fun x _ => hw x,fun _ _ => by simp,fun _ _ => by simp,fun E => ?_⟩
  exact ⟨0,0,hw,contDiff_const,⟨0,fun _ => by simp⟩,fun _ _ => ⟨trivial,rfl,rfl⟩,
    fun _ _ _ => rfl⟩

theorem BarrierSystem.sum {ι : Type} {D : ι → Set X} {f : ι → X → X} {u : ι → X → ℝ}
    {c k : ι → ℝ} (s : Finset ι) (h : ∀ i, BarrierSystem (D i) (f i) (u i) (c i) (k i)) :
    BarrierSystem {x | ∀ i ∈ s, x ∈ D i} (∑ i ∈ s, f i) (∑ i ∈ s, u i)
      (∑ i ∈ s, c i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BarrierSystem.zero (X := X))
  | @insert i s hi ih =>
    have hd : {x | ∀ j ∈ insert i s, x ∈ D j} = D i ∩ {x | ∀ j ∈ s, x ∈ D j} := by
      ext x
      simp
    rw [hd,Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

assert_kernel_only BarrierSystem.bounded_model
assert_kernel_only BarrierSystem.add
assert_kernel_only BarrierSystem.zero
assert_kernel_only BarrierSystem.sum

end TetraStereo.Engine.RingSaddle.Passage.Punctured
end
