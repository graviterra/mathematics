import TetraStereo.Combinatorics.TreeExtendMajority
import Mathlib.Tactic.Linarith

/-! # Half the leaves cannot determine a missing level

On a product with a bit, one path forgets that bit before the other
coordinates. The other path forgets everything at once. Their induced
partitions coincide on an exact half of the leaves at every threshold.
-/
namespace Graviterra.TreeExtend
open CubeAdapt
noncomputable section
variable {A : Type}

def layer (R : Setoid A) (t : ℝ) : Setoid A :=
  if t ≤ 0 then ⊥ else if t ≤ 1 then R else ⊤

private theorem atom_uniform : Uniform (⊥ : Setoid A) := by
  intro x y
  have one (a : A) : Nat.card {z // z = a} = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨a,rfl⟩,fun z => Subtype.ext z.property⟩
  exact (one x).trans (one y).symm

theorem layer_path {R : Setoid A} (u : Uniform R) : CubeAdapt.Path (layer R) where
  chain := by
    intro t s ht
    unfold layer
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | linarith
  uniform t := by
    unfold layer
    split_ifs
    · exact atom_uniform
    · exact u
    exact fun _ _ => rfl
  early := ⟨0,by rw [layer,if_pos le_rfl];exact fun _ _ e => e⟩
  late := ⟨2,by norm_num [layer]⟩
  left := by
    intro t x y h
    have earlier : ∃ s, s < t ∧ layer R s = layer R t := by
      by_cases a : t ≤ 0
      · exact ⟨t-1,by linarith,by rw [layer,layer,if_pos a,if_pos (by linarith)]⟩
      by_cases b : t ≤ 1
      · refine ⟨t/2,by linarith,?_⟩
        simp only [layer,if_neg a,if_pos b,if_neg (by linarith : ¬ t/2 ≤ 0),
          if_pos (by linarith : t/2 ≤ 1)]
      refine ⟨(t+1)/2,by linarith,?_⟩
      simp only [layer,if_neg a,if_neg b,if_neg (by linarith : ¬ (t+1)/2 ≤ 0),
        if_neg (by linarith : ¬ (t+1)/2 ≤ 1)]
    obtain ⟨s,l,e⟩ := earlier
    exact ⟨s,l,e.symm ▸ h⟩

def paired (A : Type) : Setoid (A × Bool) := Setoid.ker Prod.fst

theorem paired_uniform : Uniform (paired A) := by
  have two (a : A × Bool) : Nat.card {z // (paired A).r z a} = Nat.card Bool := by
    exact Nat.card_congr
      (⟨fun z => z.val.2,fun b => ⟨(a.1,b),rfl⟩,
        fun z => Subtype.ext (Prod.ext (Eq.symm z.property) rfl),fun _ => rfl⟩ :
        {z // (paired A).r z a} ≃ Bool)
  exact fun a b => (two a).trans (two b).symm

theorem half_fails (A : Type) [Fintype A] [Nonempty A] :
    ∃ (P Q : ℝ → Setoid (A × Bool)) (K : Finset (A × Bool)),
      CubeAdapt.Path P ∧ CubeAdapt.Path Q ∧ Nat.card (A × Bool) = 2*K.card ∧
      (∀ t x, x ∈ K → ∀ y, y ∈ K → ((P t).r x y ↔ (Q t).r x y)) ∧
      ¬∃ g : Equiv.Perm (A × Bool), ∀ t x y, (P t).r x y ↔ (Q t).r (g x) (g y) := by
  let a : A ↪ A × Bool := ⟨fun x => (x,false),fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨layer ⊥,layer (paired A),Finset.univ.map a,layer_path atom_uniform,
    layer_path paired_uniform,?_,?_,?_⟩
  · simp [Nat.card_eq_fintype_card,Fintype.card_prod,mul_comm]
  · intro t x hx y hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    unfold layer
    split_ifs
    · exact Iff.rfl
    · exact ⟨fun e => a.injective e,fun e => congrArg a e⟩
    exact Iff.rfl
  rintro ⟨g,h⟩
  obtain ⟨v⟩ := ‹Nonempty A›
  have eq := h 1 (g.symm (v,true)) (g.symm (v,false))
  rw [g.apply_symm_apply,g.apply_symm_apply,layer,layer,if_neg (by norm_num : ¬(1:ℝ) ≤ 0),
    if_neg (by norm_num : ¬(1:ℝ) ≤ 0),if_pos le_rfl,if_pos le_rfl] at eq
  exact (by decide : true ≠ false) (congrArg Prod.snd (g.symm.injective (eq.mpr rfl)))

#print axioms layer_path
#print axioms paired_uniform
#print axioms half_fails
end
end Graviterra.TreeExtend
