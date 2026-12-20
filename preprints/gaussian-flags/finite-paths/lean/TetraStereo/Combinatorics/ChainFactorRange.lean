import TetraStereo.Combinatorics.ChainFactorTower

/-! # Enumerate all distinct levels of any comparable family

Add the trivial and discrete endpoints if absent. Each distinct
partition occurs once, including when the parameter set is infinite.
-/
namespace Graviterra.ChainFactor
open CubeAdapt
noncomputable section
variable {α : Type} {β : Type*} {P : β → Setoid α}

def levels (P : β → Setoid α) := insert (⊤ : Setoid α) (insert ⊥ (Set.range P))

theorem levels_uniform (u : ∀ i, Uniform (P i)) {Q : Setoid α} (mem : Q ∈ levels P) :
    Uniform Q := by
  rcases mem with rfl | rfl | ⟨i,rfl⟩
  · intro _ _
    rfl
  · intro x y
    have card (z : α) : Nat.card {v : α // (⊥ : Setoid α).r v z} = 1 := by
      change Nat.card {v : α // v = z} = 1
      exact Nat.card_eq_one_iff_exists.mpr ⟨⟨z,rfl⟩,fun ⟨w,e⟩ => Subtype.ext e⟩
    rw [card,card]
  exact u i

theorem levels_total (c : ∀ i j, P i ≤ P j ∨ P j ≤ P i) (a b : levels P) :
    a ≥ b ∨ b ≥ a := by
  obtain ⟨A,hA⟩ := a
  obtain ⟨B,hB⟩ := b
  change B ≤ A ∨ A ≤ B
  rcases hA with rfl | rfl | ⟨i,rfl⟩ <;>
    rcases hB with rfl | rfl | ⟨j,rfl⟩ <;> first | exact c j i | simp

theorem enumerate [Finite α] (c : ∀ i j, P i ≤ P j ∨ P j ≤ P i) (u : ∀ i, Uniform (P i)) :
    ∃ (m : ℕ) (T : Tower α m), Set.range T.level = levels P := by
  classical
  letI : Finite (Setoid α) := Finite.of_injective (fun R : Setoid α => R.r) (by
    intro R S h
    exact Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y))
  letI := Fintype.ofFinite (levels P)
  letI : Std.Total (α := levels P) (· ≥ ·) := ⟨levels_total c⟩
  let L := (Finset.univ : Finset (levels P)).sort (· ≥ ·)
  let f := fun i : Fin L.length => (L.get i).val
  have ran : Set.range f = levels P := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (L.get i).property
    intro hx
    obtain ⟨i,h⟩ := List.mem_iff_get.mp (show (⟨x,hx⟩ : levels P) ∈ L by simp [L])
    exact ⟨i,congrArg Subtype.val h⟩
  have dec : StrictAnti f := by
    intro i j e
    have a : L.get i ≥ L.get j := (Finset.pairwise_sort _ (· ≥ ·)).rel_get_of_le e.le
    exact lt_of_le_of_ne a (fun d => e.ne' (List.nodup_iff_injective_get.mp
      (Finset.sort_nodup _ _) (Subtype.ext d)))
  obtain ⟨i,_⟩ := (show (⊤ : Setoid α) ∈ Set.range f by rw [ran];exact Or.inl rfl)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show L.length ≠ 0 from
    (Nat.zero_lt_of_lt i.isLt).ne')
  let g : Fin (m+1) → Setoid α := fun i => f (i.cast hm.symm)
  have rg : Set.range g = levels P := by
    rw [← ran]
    ext x
    exact ⟨fun ⟨i,e⟩ => ⟨_,e⟩,fun ⟨i,e⟩ => ⟨i.cast hm,by simpa [g] using e⟩⟩
  have dg : StrictAnti g := fun i j h => dec (show i.cast hm.symm < j.cast hm.symm from h)
  have ug : ∀ i, Uniform (g i) := fun i => levels_uniform u (rg ▸ Set.mem_range_self i)
  obtain ⟨a,ha⟩ := (show (⊤ : Setoid α) ∈ Set.range g by rw [rg];exact Or.inl rfl)
  obtain ⟨b,hb⟩ := (show (⊥ : Setoid α) ∈ Set.range g by rw [rg];exact Or.inr (Or.inl rfl))
  exact ⟨m,⟨g,dg,ug,top_unique (ha.ge.trans (dg.antitone (Fin.zero_le _))),
    bot_unique ((dg.antitone (Fin.le_last _)).trans hb.le)⟩,rg⟩

/-- Every chain, including infinitely indexed ones, has a joint finite
product labeling. Equal partitions use the same prefix. -/
theorem adaptFamily [Finite α] [Nonempty α] (P : β → Setoid α)
    (c : ∀ i j, P i ≤ P j ∨ P j ≤ P i) (u : ∀ i, Uniform (P i)) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (e : α ≃ (∀ i, Fin (d i))) (j : β → Fin (m+1)),
      (∀ i, 1 < d i) ∧ (∀ b x y, (P b).r x y ↔ Same (j b) (e x) (e y)) ∧
      ∀ b b', j b = j b' ↔ P b = P b' := by
  obtain ⟨m,T,h⟩ := enumerate c u
  obtain ⟨a⟩ := ‹Nonempty α›
  have get (b : β) : P b ∈ Set.range T.level := by
    rw [h]
    exact Or.inr (Or.inr (Set.mem_range_self b))
  choose j hj using get
  refine ⟨m,T.width a,T.encode a,j,T.width_gt_one a,?_,?_⟩
  · intro b x y
    rw [← hj b]
    exact T.adapted a (j b) x y
  intro b b'
  rw [← hj b,← hj b',T.order.injective.eq_iff]

#print axioms enumerate
#print axioms adaptFamily
end
end Graviterra.ChainFactor
