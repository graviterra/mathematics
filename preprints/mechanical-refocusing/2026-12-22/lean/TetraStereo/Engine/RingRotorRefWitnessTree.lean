import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessOrder

/-! # Extracting a full independent incidence family from a cut condition -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

section
omit [Fintype Ω] [DecidableEq ι]

theorem tree_adjoin (hd : d ∉ S) (ha : a ∈ S) (h : B.Adj a d) {n : ℕ} (f : Fin n → ι)
    (hf : ∀ j, f j ∈ B.edges S) (hi : LinearIndependent ℝ (fun j => B.vec (f j))) :
    ∃ g : Fin (n + 1) → ι, (∀ j, g j ∈ B.edges (insert d S)) ∧
      LinearIndependent ℝ (fun j => B.vec (g j)) := by
  have ne : d ≠ a := fun e => hd (e.symm ▸ ha)
  obtain ⟨i,he⟩ := h
  have ei : i ∈ B.edges (insert d S) := by
    rcases he with ⟨u,v⟩|⟨v,u⟩ <;> simp [u,v,ha]
  have nz : B.vec i d ≠ 0 := by
    rcases he with ⟨u,v⟩|⟨v,u⟩ <;> simp [vec,point,u,v,ne,(B.pos d).ne']
  refine ⟨Fin.cons i f,Fin.cases ei (fun j => B.edge_sub (Finset.subset_insert d S) (hf j)),?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero,Fin.cons_succ] at hc
  have z : c 0 = 0 := by
    have e := congrFun hc d
    have old (j : Fin n) : B.vec (f j) d = 0 := by
      obtain ⟨l,r⟩ := B.mem_edges.mp (hf j)
      have el : d ≠ B.l (f j) := fun e => hd (e.symm ▸ l)
      have er : d ≠ B.r (f j) := fun e => hd (e.symm ▸ r)
      simp [vec,point,el,er]
    simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,old,mul_zero,
      Finset.sum_const_zero,add_zero,Pi.zero_apply] at e
    exact (mul_eq_zero.mp e).resolve_right nz
  rw [z,zero_smul,zero_add] at hc
  exact Fin.cases z (Fintype.linearIndependent_iff.mp hi (fun j => c j.succ) hc)

theorem subtree (h : B.Joined S) (n : ℕ) (hn : n = S.card - 1) :
    ∃ f : Fin n → ι, (∀ j, f j ∈ B.edges S) ∧ LinearIndependent ℝ (fun j => B.vec (f j)) := by
  induction n generalizing S with
  | zero => exact ⟨Fin.elim0,fun j => j.elim0,Fintype.linearIndependent_iff.mpr
      (fun _ _ j => j.elim0)⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    obtain ⟨U,d,hd,rfl,hu,ha'⟩ := B.drop h ha hb ne.symm
    obtain ⟨v,hv,y,hy,hy',e⟩ := B.boundary h (Finset.subset_insert d U) ha'
      (Finset.mem_insert_self _ _) hd
    have ed := (Finset.mem_insert.mp hy).resolve_right hy'
    subst y
    rw [Finset.card_insert_of_notMem hd] at hn
    obtain ⟨f,hf,hi⟩ := ih hu (by omega)
    exact B.tree_adjoin hd hv e f hf hi

end
omit [DecidableEq ι] in
theorem independent (h : B.Joined Finset.univ) :
    ∃ a : Fin (Fintype.card Ω - 1) → ι, LinearIndependent ℝ (fun j => B.vec (a j)) := by
  obtain ⟨f,_,hf⟩ := B.subtree h (Fintype.card Ω - 1) (by simp)
  exact ⟨f,hf⟩

assert_kernel_only tree_adjoin
assert_kernel_only subtree
assert_kernel_only independent
end TetraStereo.Engine.RingSaddle.Passage.Network
end
