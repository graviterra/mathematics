import TetraStereo.Combinatorics.ChainFactorPath

/-! # A single product chart for any comonotone family of paths

Individual paths may tie several digits. In a nonempty family,
every pair of consecutive digits is separated by at least one path.
Thus no redundant split was introduced in the common product.
-/
namespace Graviterra.ChainFactor
open CubeAdapt
noncomputable section
variable {α : Type} [Finite α] [Nonempty α] {I : Type*}

theorem common_family [Nonempty I] (P : I → ℝ → Setoid α) (p : ∀ i, Path (P i))
    (c : ∀ i j a b, P i a ≤ P j b ∨ P j b ≤ P i a) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (e : α ≃ (∀ i, Fin (d i))) (t : I → Fin m → ℝ),
      (∀ i, 1 < d i) ∧
      (∀ j, Antitone (t j) ∧ Set.range (t j) = lossSet (P j) ∧ Reads (P j) (t j) e) ∧
      ∀ i j, i < j → ∃ b, t b j < t b i := by
  let F : I × ℝ → Setoid α := fun z => P z.1 z.2
  have z : ∀ i j, F i ≤ F j ∨ F j ≤ F i := fun i j => c _ _ _ _
  obtain ⟨m,T,r⟩ := enumerate z (fun i => (p i.1).uniform i.2)
  obtain ⟨a⟩ := ‹Nonempty α›
  have sub (b : I) : Set.range (P b) ⊆ Set.range T.level := by
    rintro _ ⟨s,rfl⟩
    rw [r]
    exact Or.inr (Or.inr ⟨(b,s),rfl⟩)
  refine ⟨m,T.width a,T.encode a,(fun b => T.time (P b)),T.width_gt_one a,
    (fun b => ⟨T.anti (sub b) (p b),T.actual (sub b),T.reads (sub b) (p b) a⟩),?_⟩
  intro i j ij
  have occ : T.level i.succ ∈ levels F := by rw [← r];exact Set.mem_range_self _
  have mem : T.level i.succ ∈ Set.range F := by
    obtain ⟨b⟩ := ‹Nonempty I›
    rcases occ with ht | hb | hx
    · obtain ⟨s,hs⟩ := (p b).late
      exact ⟨(b,s),(Setoid.eq_top_iff.mpr hs).trans ht.symm⟩
    · obtain ⟨s,hs⟩ := (p b).early
      exact ⟨(b,s),(bot_unique hs).trans hb.symm⟩
    exact hx
  obtain ⟨⟨b,s⟩,e⟩ := mem
  change P b s = _ at e
  refine ⟨b,lt_of_lt_of_le ?_ ((T.cut (sub b) (p b) i s).mpr e.le)⟩
  rw [← not_le,T.cut (sub b) (p b) j,e]
  exact (T.order (Fin.succ_lt_succ_iff.mpr ij)).not_ge

theorem common {P Q : ℝ → Setoid α} (p : Path P) (q : Path Q)
    (c : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (e : α ≃ (∀ i, Fin (d i))) (x y : Fin m → ℝ),
      (∀ i, 1 < d i) ∧ Antitone x ∧ Antitone y ∧ Reads P x e ∧ Reads Q y e ∧
      ∀ i j, i < j → x j < x i ∨ y j < y i := by
  let F : Bool → ℝ → Setoid α := fun b => if b then Q else P
  have ok : ∀ b, Path (F b) := by rintro (_|_);exact p;exact q
  have chain : ∀ i j a b, F i a ≤ F j b ∨ F j b ≤ F i a := by
    rintro (_|_) (_|_) a b
    · exact (le_total a b).imp (fun h => p.chain h) (fun h => p.chain h)
    · exact c a b
    · exact (c b a).symm
    exact (le_total a b).imp (fun h => q.chain h) (fun h => q.chain h)
  obtain ⟨m,d,e,t,r,w,v⟩ := common_family F ok chain
  refine ⟨m,d,e,t false,t true,r,(w false).1,(w true).1,(w false).2.2,(w true).2.2,?_⟩
  intro i j h
  obtain ⟨(_|_),z⟩ := v _ _ h
  · exact Or.inl z
  exact Or.inr z

#print axioms common_family
#print axioms common
end
end Graviterra.ChainFactor
