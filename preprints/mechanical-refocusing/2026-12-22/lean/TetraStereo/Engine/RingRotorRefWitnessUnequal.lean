import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessGrowth

/-! # A full site matrix for every unequal clique -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

theorem singleton_sites (a : Ω) :
    Often fun w => B.Sites {a} w (fun _ => 1) := by
  apply B.often_sites (w := fun _ => 1)
  intro c hx _ i hi
  rw [Finset.mem_singleton] at hi
  subst i
  simpa using hx

theorem largest (hs : B.Clique S) (ha : a ∈ S) (hb : b ∈ S)
    (lt : B.mass b < B.mass a) (mx : ∀ j ∈ S, B.mass j ≤ B.mass a) :
    Often fun w => B.Sites S w (fun _ => 1) := by
  have ne : b ≠ a := fun e => lt.ne (congrArg B.mass e)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ d ∈ S, d ≠ a ∧ d ≠ b
    · obtain ⟨d,hd,da,db⟩ := h
      have hda : a ∈ S.erase d := Finset.mem_erase.mpr ⟨da.symm,ha⟩
      have hdb : b ∈ S.erase d := Finset.mem_erase.mpr ⟨db.symm,hb⟩
      have sub := Finset.erase_subset d S
      have he : B.Clique (S.erase d) := fun x hx y hy => hs x (sub hx) y (sub hy)
      obtain ⟨w,hw,s⟩ := (ih _ (Finset.erase_ssubset hd) he hda hdb
        (fun j hj => mx _ (sub hj))).pick
      have hlt : B.mass a < B.total (S.erase d) :=
        Finset.single_lt_sum ne hda hdb (B.mass_pos _) (fun k _ _ => (B.mass_pos k).le)
      rw [← Finset.insert_erase hd]
      exact B.often_sites (B.site_step (B.clique_join he) hw (Finset.notMem_erase _ _) s
        (Or.inr ⟨fun _ => rfl,(lt_of_le_of_lt (mx d hd) hlt).ne⟩) ⟨_,hda⟩)
    push Not at h
    have e : S = insert b {a} := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hi
        exact or_iff_not_imp_right.mpr (h i hi)
      rintro (rfl|rfl)
      · exact hb
      · exact ha
    obtain ⟨w,hw,s⟩ := (B.singleton_sites a).pick
    rw [e]
    exact B.often_sites (B.site_step (B.clique_join (by simp [Clique])) hw
      (by simpa using ne) s (Or.inr ⟨fun _ => rfl,by simpa [total] using lt.ne⟩)
        (Finset.singleton_nonempty _))

theorem unequal (hs : B.Clique S) (ha : a ∈ S) (hb : b ∈ S) (h : B.mass a ≠ B.mass b) :
    Often fun w => B.Sites S w (fun _ => 1) := by
  obtain ⟨d,hd,mx⟩ := S.exists_max_image B.mass ⟨a,ha⟩
  rcases (mx a ha).lt_or_eq with e|e
  · exact B.largest hs hd ha e mx
  exact B.largest hs hd hb ((mx b hb).lt_of_ne (fun eq => h (e.trans eq.symm))) mx

assert_kernel_only singleton_sites
assert_kernel_only largest
assert_kernel_only unequal
end TetraStereo.Engine.RingSaddle.Passage.Network
end
