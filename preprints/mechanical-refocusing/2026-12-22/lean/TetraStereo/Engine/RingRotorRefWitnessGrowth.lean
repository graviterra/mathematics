import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessOrder
import TetraStereo.Engine.RingRotorRefWitnessSite

/-! # Rooted and unrooted diagonal separation by a weak attachment -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

theorem site_step (hs : B.Joined S) (hw : ∀ i, 0 < w i) (hd : d ∉ S)
    {r : Ω → ℝ} (s : B.Sites S w r)
    (choice : r d = 0 ∨ ((∀ i, r i = 1) ∧ B.mass d ≠ B.total S))
    (ne : S.Nonempty) :
    B.Sites (insert d S) (B.part S w) r := by
  intro c hx eq
  rw [Finset.sum_insert hd] at hx
  have pre (n : Depth Ω) (hn : n.val ≠ 0) :
      ∑ i ∈ S, c i * B.reading S w n.val (B.point i) = 0 := by
    have h := eq n
    have z : B.reading S w n.val (B.point d) = 0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [reading,hj,pow_succ,← mulVec_mulVec,B.off hd,mulVec_zero,dotProduct_zero]
    have ee (i : Ω) : B.site (insert d S) (B.part S w) n i =
        B.reading S w n.val (B.point i) := by
      rw [site,if_neg hn,reading,B.block_reduce (Finset.subset_insert _ _),reading]
    simpa only [Finset.sum_insert hd,ee,z,mul_zero,zero_add] using h
  have h0 : c d * B.pin (insert d S) d +
      ∑ i ∈ S, c i * B.pin (insert d S) i = 0 := by
    simpa only [site,Finset.sum_insert hd,Fin.val_zero,if_true] using eq 0
  have cx : ∑ i ∈ S, c i * r i = 0 := by
    rcases choice with e|⟨hr,hn⟩
    · simpa only [e,mul_zero,zero_add] using hx
    simp only [hr,mul_one] at hx ⊢
    have e := B.zero_row hs hw pre
    simp only [pin,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at h0 e
    have hh : (∑ i ∈ S, c i) * (B.c d ^ 2 - (B.total S)⁻¹) = 0 := by
      rw [show c d = -(∑ i ∈ S, c i) from eq_neg_of_add_eq_zero_left hx] at h0
      linear_combination e - h0
    apply (mul_eq_zero.mp hh).resolve_right
    intro k
    apply hn
    rw [mass,sub_eq_zero.mp k,inv_inv]
  have sep := s.positive B hs hw cx pre
  rw [Finset.sum_eq_zero (fun i hi => by rw [sep i hi,zero_mul]),add_zero] at h0
  have pin : B.pin (insert d S) d ≠ 0 := by
    intro he
    have e : B.mass d = B.total (insert d S) := by
      rw [mass,sub_eq_zero.mp he,inv_inv]
    rw [total,Finset.sum_insert hd] at e
    exact (B.total_pos ne).ne (add_eq_left.mp e.symm).symm
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact (mul_eq_zero.mp h0).resolve_right pin
  exact sep i hi

theorem rooted (hs : B.Joined S) (ha : a ∈ S) :
    Often fun w => B.Sites S w (Pi.single a 1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ b ∈ S, b ≠ a
    · obtain ⟨b,hb,ne⟩ := h
      obtain ⟨U,y,hy,rfl,hu,hua⟩ := B.drop hs ha hb ne
      obtain ⟨w,hw,s⟩ := (ih U (Finset.ssubset_insert hy) hu hua).pick
      exact B.often_sites (B.site_step hu hw hy s
        (Or.inl (Pi.single_eq_of_ne (show y ≠ a from fun e => hy (e.symm ▸ hua)) _)) ⟨a,hua⟩)
    push Not at h
    have e : S = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,h⟩
    subst S
    apply B.often_sites (w := fun _ => 1)
    intro c hx _ i hi
    rw [Finset.mem_singleton] at hi
    subst i
    simpa using hx

assert_kernel_only site_step
assert_kernel_only rooted
end TetraStereo.Engine.RingSaddle.Passage.Network
end
