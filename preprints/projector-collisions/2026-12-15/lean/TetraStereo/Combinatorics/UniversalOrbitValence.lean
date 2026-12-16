import TetraStereo.Combinatorics.UniversalOrbitTopology

/-! # Hydrogen substitution preserves every valence -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip Twist FM Circuit
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ}

private theorem local_val (i : Fin 66) :
    ∑ j : Fin 66, Triple.order i j = if i.val < 24 then 4 else 1 := by
  rw [Fin.sum_univ_eq_sum_range (Triple.order i),← Triple.valence,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

private theorem exchange (k : Fin n) (i j : Fin 66) :
    (if Present (k,j) then Triple.order i j else 0) +
      (if j = 30 then if k.val + 1 < n ∧ i.val = 2 then 1 else 0 else 0) +
      (if j = 41 then if 0 < k.val ∧ i.val = 15 then 1 else 0 else 0) =
    Triple.order i j := by
  have p : ∀ r : Fin 66, Triple.order r (30:Fin 66) = if r.val = 2 then 1 else 0 := by
    decide +kernel
  have q : ∀ r : Fin 66, Triple.order r (41:Fin 66) = if r.val = 15 then 1 else 0 := by
    decide +kernel
  by_cases e : j = 30
  · subst j; simp only [p,Present]; split_ifs <;> omega
  by_cases f : j = 41
  · subst j; simp only [q,Present]; split_ifs <;> omega
  have h : Present (k,j) := ⟨Or.inl (by dsimp; omega),Or.inl (by dsimp; omega)⟩
  simp [h,e,f]

private theorem outward (k : Fin n) (i : Fin 66) :
    ∑ b : Address n, forward (k,i) b = if k.val+1 < n ∧ i.val = 2 then 1 else 0 := by
  by_cases h : k.val+1 < n ∧ i.val = 2
  · let t : Address n := (⟨k.val+1,h.1⟩,15)
    have e (b : Address n) : forward (k,i) b = if b = t then 1 else 0 := by
      simp only [forward,t,Prod.ext_iff,Fin.ext_iff]
      split_ifs <;> omega
    simp [e,h]
  have e (b : Address n) : forward (k,i) b = 0 := by unfold forward; dsimp; split <;> omega
  simp [e,h]

private theorem inward (k : Fin n) (i : Fin 66) :
    ∑ b : Address n, forward b (k,i) = if 0 < k.val ∧ i.val = 15 then 1 else 0 := by
  by_cases h : 0 < k.val ∧ i.val = 15
  · let t : Address n := (⟨k.val-1,by omega⟩,2)
    have e (b : Address n) : forward b (k,i) = if b = t then 1 else 0 := by
      simp only [forward,t,Prod.ext_iff,Fin.ext_iff]
      split_ifs <;> omega
    simp [e,h]
  have e (b : Address n) : forward b (k,i) = 0 := by unfold forward; dsimp; split <;> omega
  simp [e,h]

theorem valence {a : Address n} (ha : Present a) :
    ∑ b : Address n, bond a b = if a.2.val < 24 then 4 else 1 := by
  obtain ⟨k,i⟩ := a
  have e (b : Address n) : bond (k,i) b =
      (if k = b.1 then if Present b then Triple.order i b.2 else 0 else 0) +
        forward (k,i) b + forward b (k,i) := by
    by_cases hb : Present b
    · simp [bond,ha,hb]
    have x : b.2.val ≠ 2 := by unfold Present at hb; omega
    have y : b.2.val ≠ 15 := by unfold Present at hb; omega
    simp [bond,hb,forward,x,y]
  simp only [e,Finset.sum_add_distrib,outward,inward]
  have f := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => exchange k i j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,local_val] at f
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true] using f

assert_kernel_only valence
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
