import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessClique

/-! # Closing the graph induction for every connected simple graph -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

omit [Fintype Ω] [DecidableEq ι] in
theorem rare (hs : B.Joined S) (h : ¬B.Clique S) :
    ∃ T, ∃ d ∉ T, S = insert d T ∧ B.Joined T ∧ ∃ a ∈ T, ¬B.Adj d a := by
  unfold Clique at h
  push Not at h
  obtain ⟨x,hx,y,hy,ne,gap⟩ := h
  by_cases c : ∃ z ∈ S, ∀ b ∈ S, z ≠ b → B.Adj z b
  · obtain ⟨z,hz,center⟩ := c
    have nx : z ≠ x := by
      rintro rfl
      exact gap (center _ hy ne)
    exact ⟨S.erase x,x,Finset.notMem_erase _ _,(Finset.insert_erase hx).symm,
      B.center (Finset.mem_erase.mpr ⟨nx,hz⟩) (fun b hb => center b (Finset.mem_of_mem_erase hb)),
      y,Finset.mem_erase.mpr ⟨ne.symm,hy⟩,gap⟩
  push Not at c
  obtain ⟨U,d,hd,rfl,hu,_⟩ := B.drop hs hx hy ne.symm
  obtain ⟨a,ha,nd,na⟩ := c d (Finset.mem_insert_self _ _)
  exact ⟨U,d,hd,rfl,hu,a,(Finset.mem_insert.mp ha).resolve_left nd.symm,na⟩

theorem weighted_clique (cl : B.Clique S) (ha : a ∈ S) (hb : b ∈ S)
    (ne : B.mass a ≠ B.mass b)
    (ih : ∀ T ⊂ S, B.Joined T → Often fun w => B.Pairs T w) :
    Often fun w => B.Pairs S w := by
  have ab : a ≠ b := ne ∘ congrArg B.mass
  have step (d : Ω) (hd : d ∈ S)
      (s : Often fun w => B.Sites (S.erase d) w (fun _ => 1)) :
      Often fun w => B.Pairs S w := by
    have he : B.Clique (S.erase d) :=
      fun i hi j hj => cl i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    have hj := B.clique_join he
    have h := B.attach hj (Finset.notMem_erase d S) (r := fun _ => 1) (Or.inl fun _ => rfl)
      (ih _ (Finset.erase_ssubset hd) hj) s
    rwa [Finset.insert_erase hd] at h
  by_cases h : ∃ d ∈ S, d ≠ a ∧ d ≠ b
  · obtain ⟨d,hd,da,db⟩ := h
    apply step d hd
    exact B.unequal (fun i hi j hj => cl i (Finset.mem_of_mem_erase hi) j
      (Finset.mem_of_mem_erase hj)) (Finset.mem_erase.mpr ⟨da.symm,ha⟩)
      (Finset.mem_erase.mpr ⟨db.symm,hb⟩) ne
  push Not at h
  have e : S.erase a = {b} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_erase.mpr ⟨ab.symm,hb⟩,fun d hd =>
      h d (Finset.mem_of_mem_erase hd) (Finset.mem_erase.mp hd).1⟩
  apply step a ha
  rw [e]
  exact B.singleton_sites _

theorem all_pairs (hs : B.Joined S) : Often fun w => B.Pairs S w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases cl : B.Clique S
    · by_cases ne : ∃ a ∈ S, ∃ b ∈ S, B.mass a ≠ B.mass b
      · obtain ⟨a,ha,b,hb,h⟩ := ne
        exact B.weighted_clique cl ha hb h ih
      push Not at ne
      rcases S.eq_empty_or_nonempty with rfl | ⟨d,hd⟩
      · apply B.often_pairs (w := fun _ => 1)
        intro c _ j hj
        simp at hj
      have ht : B.same S (B.c d) := by
        intro j hj
        have e : B.c j ^ 2 = B.c d ^ 2 := inv_injective (ne j hj d hd)
        nlinarith [B.pos j,B.pos d]
      have eq := Finset.insert_erase hd
      rw [← eq] at cl ht ⊢
      exact B.equal_clique (Finset.notMem_erase _ _) cl ht
    obtain ⟨T,d,hd,rfl,hj,a,ha,gap⟩ := B.rare hs cl
    exact B.attach_proper hj hd ha gap (ih T (Finset.ssubset_insert hd) hj)

assert_kernel_only rare
assert_kernel_only weighted_clique
assert_kernel_only all_pairs
end TetraStereo.Engine.RingSaddle.Passage.Network
end
