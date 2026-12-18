import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# One matrix distinguishes two copies of the same subspace lattice

Four lines of slopes zero, infinity, one and two are coupled to four
lines with the final slope changed to three. Testing against the first
copy gives the product rule on every meet and join. A linear relation
selects a nonzero line entirely in the first copy.
-/
namespace Graviterra.RationalWitness
open Module
noncomputable section

abbrev W := ℚ × ℚ
abbrev V := W × W
inductive Mark | x | y | d | e
open Mark

def v (t : ℚ) : Mark → W
  | x => (1,0)
  | y => (0,1)
  | d => (1,1)
  | e => (1,t)

def line (t : ℚ) (i : Mark) : Submodule ℚ W := ℚ ∙ v t i
def plane (i : Mark) := (line 2 i).prod (line 3 i)
def B : Submodule ℚ V := Submodule.prod ⊤ ⊥

theorem dim (t : ℚ) (i : Mark) : finrank ℚ (line t i) = 1 := by
  apply finrank_span_singleton
  cases i <;> simp [v,Prod.ext_iff]

theorem pair (t : ℚ) (ht : t = 2 ∨ t = 3) (i j : Mark) (hne : i ≠ j) :
    line t i ⊓ line t j = ⊥ := by
  apply eq_bot_iff.mpr
  rintro w ⟨hi,hj⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hi
  obtain ⟨b,h⟩ := Submodule.mem_span_singleton.mp hj
  change b • v t j = a • v t i at h
  change a • v t i = 0
  cases i <;> cases j <;> first | exact (hne rfl).elim | skip
  all_goals rcases ht with rfl|rfl <;>
    simp [v,Prod.ext_iff] at h ⊢ <;> linarith

theorem full (t : ℚ) (ht : t = 2 ∨ t = 3) (i j : Mark) (hne : i ≠ j) :
    line t i ⊔ line t j = ⊤ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (line t i) (line t j)
  rw [pair t ht i j hne,finrank_bot,dim,dim,add_zero] at h
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [h,finrank_top]
  simp [W,finrank_prod]

inductive Generated : Submodule ℚ V → Prop
  | empty : Generated ⊥
  | full : Generated ⊤
  | atom (i) : Generated (plane i)
  | inf {U T} : Generated U → Generated T → Generated (U ⊓ T)
  | sup {U T} : Generated U → Generated T → Generated (U ⊔ T)

theorem classify {S} (hs : Generated S) : S = ⊥ ∨ S = ⊤ ∨ ∃ i, S = plane i := by
  induction hs with
  | empty => exact .inl rfl
  | full => exact .inr (.inl rfl)
  | atom i => exact .inr (.inr ⟨i,rfl⟩)
  | inf _ _ h k =>
    rcases h with rfl|rfl|⟨i,rfl⟩
    · exact .inl (bot_inf_eq _)
    · rwa [top_inf_eq]
    rcases k with rfl|rfl|⟨j,rfl⟩
    · exact .inl (inf_bot_eq _)
    · exact .inr (.inr ⟨i,inf_top_eq _⟩)
    by_cases h : i = j
    · subst j; exact .inr (.inr ⟨i,inf_idem _⟩)
    left
    rw [plane,plane,Submodule.prod_inf_prod,pair 2 (.inl rfl) _ _ h,
      pair 3 (.inr rfl) _ _ h,Submodule.prod_bot]
  | sup _ _ h k =>
    rcases h with rfl|rfl|⟨i,rfl⟩
    · rwa [bot_sup_eq]
    · exact .inr (.inl (top_sup_eq _))
    rcases k with rfl|rfl|⟨j,rfl⟩
    · exact .inr (.inr ⟨i,sup_bot_eq _⟩)
    · exact .inr (.inl (sup_top_eq _))
    by_cases h : i = j
    · subst j; exact .inr (.inr ⟨i,sup_idem _⟩)
    right; left
    rw [plane,plane,Submodule.prod_sup_prod,full 2 (.inl rfl) _ _ h,
      full 3 (.inr rfl) _ _ h,Submodule.prod_top]

theorem dims (U T : Submodule ℚ W) :
    finrank ℚ (U.prod T) = finrank ℚ U + finrank ℚ T := by
  let f : U.prod T ≃ₗ[ℚ] U × T :=
    { toFun := fun w => (⟨w.val.1,w.property.1⟩,⟨w.val.2,w.property.2⟩)
      invFun := fun w => ⟨(w.1.val,w.2.val),w.1.property,w.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [f.finrank_eq,finrank_prod]

def balanced (S : Submodule ℚ V) : Prop :=
  finrank ℚ V * finrank ℚ ↥(S ⊓ B) = finrank ℚ B * finrank ℚ S

theorem lattice_pass {S} (hs : Generated S) : balanced S := by
  unfold balanced
  rcases classify hs with rfl|rfl|⟨i,rfl⟩
  · simp
  · rw [top_inf_eq,finrank_top,mul_comm]
  rw [plane,B,Submodule.prod_inf_prod,inf_top_eq,inf_bot_eq,dims,dims,dims,
    dim,dim,finrank_bot,finrank_top]
  simp [V,W,finrank_prod]

#print axioms lattice_pass


def witness : Submodule ℚ V :=
  let f := LinearMap.fst ℚ V V
  let g := LinearMap.snd ℚ V V
  ((plane x).prod (plane y) ⊓ (plane d).comap (f + g) ⊓
    (plane e).comap (f + (2:ℚ) • g)).map f

theorem detect : witness = (line 2 x).prod (⊥ : Submodule ℚ W) := by
  ext u
  constructor
  · rintro ⟨⟨p,q⟩,⟨⟨⟨hp,hq⟩,hd⟩,he⟩,rfl⟩
    change p+q ∈ plane d at hd
    change p+(2:ℚ) • q ∈ plane e at he
    refine ⟨hp.1,?_⟩
    change p.2 = 0
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hp.2
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hq.2
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hd.2
    obtain ⟨d,he'⟩ := Submodule.mem_span_singleton.mp he.2
    change a • v 3 x = p.2 at ha
    change b • v 3 y = q.2 at hb
    change c • v 3 Mark.d = p.2+q.2 at hc
    change d • v 3 e = p.2+(2:ℚ) • q.2 at he'
    rw [← ha,← hb] at hc he'
    rw [← ha]
    simp [v,Prod.ext_iff] at hc he' ⊢
    linarith
  · rintro ⟨hu,hz⟩
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hu
    have eq : u = ((a,0),0) := by
      apply Prod.ext
      · change a • v 2 x = u.1 at ha
        rw [← ha]
        simp [v]
      · exact hz
    rw [eq]
    refine ⟨(((a,0),0),((0,a),0)),⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,rfl⟩
    all_goals simp [plane,line,Submodule.mem_span_singleton,v,Prod.ext_iff]
    all_goals ring

theorem matrix_fails : ¬ balanced witness := by
  unfold balanced
  rw [detect,B,Submodule.prod_inf_prod,inf_top_eq,inf_bot_eq,dims,dims,
    dim,finrank_bot,finrank_top]
  simp [V,W,finrank_prod]

#print axioms detect
#print axioms matrix_fails

end
end Graviterra.RationalWitness
