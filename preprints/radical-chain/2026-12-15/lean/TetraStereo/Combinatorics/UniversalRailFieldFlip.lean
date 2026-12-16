import TetraStereo.Combinatorics.UniversalRailFieldSyntax

/-! # Independent sign changes preserve all polynomial equations

Isolate one root at a time. The two expressions have the form a ± b√p,
where a and b belong to the field of all other roots. The new square
root cannot occur in this field, so vanishing is simultaneous.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
open Polynomial
namespace Conj

variable {ι : Type} [Fintype ι] {p : ι → ℕ} {f : ι → Bool} {x y : ℝ}

private theorem vanish {S : Finset ℕ} (hs : ∀ q ∈ S, Nat.Prime q)
    {n : ℕ} (hn : n.Prime) (h : n ∉ S)
    {a b : ℝ} (ha : a ∈ roots S) (hb : b ∈ roots S) :
    a+b*Real.sqrt n = 0 ↔ a-b*Real.sqrt n = 0 := by
  by_cases e : b = 0
  · simp [e]
  have avoid : Real.sqrt n ∉ roots S := fun h' =>
    no_square hs hn h hn.not_dvd_one h' (by simp [Real.sq_sqrt])
  constructor
  · intro t
    have eq : Real.sqrt n = -a/b := (eq_div_iff e).mpr (by linarith)
    exact (avoid (eq.symm ▸ div_mem (neg_mem ha) hb)).elim
  intro t
  have eq : Real.sqrt n = a/b := (eq_div_iff e).mpr (by linarith)
  exact (avoid (eq.symm ▸ div_mem ha hb)).elim

private theorem change_one [DecidableEq ι] (h : Conj p f x y)
    (i : ι) (hi : f i = true) :
    let K := roots ((Finset.univ.erase i).image p)
    ∃ z : ℝ, Conj p (Function.update f i false) x z ∧
      ∃ a ∈ K, ∃ b ∈ K, z = a + b*Real.sqrt (p i) ∧ y = a - b*Real.sqrt (p i) := by
  dsimp only
  induction h with
  | const r =>
    exact ⟨_,const _,(r:ℝ),SubfieldClass.ratCast_mem _ _,0,zero_mem _,by simp,by simp⟩
  | root j =>
    refine ⟨_,root j,?_⟩
    by_cases e : j = i
    · subst j
      exact ⟨0,zero_mem _,1,one_mem _,by simp,by simp [hi]⟩
    have u := root_mem (S := (Finset.univ.erase i).image p)
      (p := p j) (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩))
    refine ⟨if f j then -Real.sqrt (p j) else Real.sqrt (p j),?_,0,zero_mem _,
      by simp [e],by simp⟩
    split
    · exact neg_mem u
    exact u
  | add _ _ l r =>
    obtain ⟨_,h,a,ha,b,hb,rfl,rfl⟩ := l
    obtain ⟨_,k,c,hc,d,hd,rfl,rfl⟩ := r
    exact ⟨_,h.add k,a+c,add_mem ha hc,b+d,add_mem hb hd,by ring,by ring⟩
  | mul _ _ l r =>
    obtain ⟨_,h,a,ha,b,hb,rfl,rfl⟩ := l
    obtain ⟨_,k,c,hc,d,hd,rfl,rfl⟩ := r
    refine ⟨_,h.mul k,a*c+b*d*p i,add_mem (mul_mem ha hc) (mul_mem (mul_mem hb hd)
      (natCast_mem _ _)),a*d+b*c,add_mem (mul_mem ha hd) (mul_mem hb hc),?_,?_⟩
    all_goals linear_combination b*d*Real.sq_sqrt (Nat.cast_nonneg (p i))

theorem eq_zero (h : Conj p f x y) (hp : ∀ i, Nat.Prime (p i)) (inj : Function.Injective p) :
    x = 0 ↔ y = 0 := by
  classical
  suffices ∀ s : Finset ι, (∀ j, f j = true → j ∈ s) → (x = 0 ↔ y = 0) from
    this Finset.univ (fun j _ => Finset.mem_univ j)
  intro s
  induction s using Finset.induction_on generalizing f x y with
  | empty =>
    intro bound
    have eq : x = y := by
      induction h with
      | const => rfl
      | root i => rw [if_neg (fun a => Finset.notMem_empty i (bound i a))]
      | add _ _ l r => rw [l,r]
      | mul _ _ l r => rw [l,r]
    rw [eq]
  | @insert i s _ ih =>
    intro bound
    by_cases e : f i = true
    · obtain ⟨z,t,a,ha,b,hb,ez,ey⟩ := change_one h i e
      have small (j : ι) (v : Function.update f i false j = true) : j ∈ s := by
        by_cases k : j = i
        · subst j; rw [Function.update_self] at v; contradiction
        rw [Function.update_of_ne k] at v
        exact (Finset.mem_insert.mp (bound j v)).resolve_left k
      rw [ih t small,ez,ey]
      apply vanish _ (hp i) _ ha hb
      · intro q hq
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
        exact hp j
      intro m
      obtain ⟨j,hj,v⟩ := Finset.mem_image.mp m
      exact (Finset.mem_erase.mp hj).1 (inj v)
    apply ih h
    intro j k
    exact (Finset.mem_insert.mp (bound j k)).resolve_left (fun eq => e (eq ▸ k))

theorem minpoly (h : Conj p f x y) (hp : ∀ i, Nat.Prime (p i)) (inj : Function.Injective p) :
    aeval y (_root_.minpoly ℚ x) = 0 :=
  ((h.eval _).eq_zero hp inj).mp (_root_.minpoly.aeval ℚ x)

assert_kernel_only eq_zero
assert_kernel_only minpoly
end Conj
end TetraStereo.Combinatorics.Universal.Rail
