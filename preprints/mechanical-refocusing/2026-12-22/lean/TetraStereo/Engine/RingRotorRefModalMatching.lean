import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalCycle

/-! # A matching witnesses separation of a star of arbitrary size -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {κ : Type} {d : Fin n → ι → ℝ} {z x : Fin n → ι → ℝ} {μ : Fin n → ℝ}
    {c : ι → ℝ}
open Matrix
variable {R S : Type} [CommRing R] [CommRing S]
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {b : Fin n → σ → ℝ}
variable {a : Fin n → ι}

variable {k : ℕ} {p : Fin k → ι} {r q : Fin k → σ → ℝ}

omit [DecidableEq σ] in
theorem only_one (w : Fin k → ℝ) (i : Fin k) (x : σ → ℝ) (h : ∀ j, j ≠ i → r j ⬝ᵥ x = 0) :
    stiffness r w *ᵥ x = (w i * (r i ⬝ᵥ x)) • r i := by
  rw [stiffness_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hj
  rw [h j hj,mul_zero,zero_smul]

theorem matching_reading (w μ : Fin k → ℝ) (i : Fin k)
    (ho : ∀ j, j ≠ i → r j ⬝ᵥ r i = 0) (ht : ∀ j, j ≠ i → r j ⬝ᵥ q i = 0)
    (he : w i * (r i ⬝ᵥ r i) = μ i) (m : ℕ) :
    q i ⬝ᵥ stiffness r w ^ (m+1) *ᵥ q i =
      (w i * (r i ⬝ᵥ q i)^2) * μ i ^ m := by
  have hz (l : ℕ) : stiffness r w ^ l *ᵥ r i = μ i ^ l • r i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,only_one w i _ ho,he,smul_smul,pow_succ]
  rw [pow_succ,← mulVec_mulVec,only_one w i _ ht,mulVec_smul,hz,
    dotProduct_smul,dotProduct_smul,dotProduct_comm (q i),smul_eq_mul,smul_eq_mul]
  ring

variable [DecidableEq ι]

theorem matching_shifted (p : Fin k → ι)
    (ho : ∀ i j, j ≠ i → u (p j) ⬝ᵥ u (p i) = 0)
    (ht : ∀ i j, j ≠ i → u (p j) ⬝ᵥ q i = 0)
    (hp : ∀ i, u (p i) ⬝ᵥ q i ≠ 0) :
    ∃ z, ∀ c : Fin k → ℝ,
      (∀ l : Fin k, ∑ i, c i * (q i ⬝ᵥ stiffness u (insertWeights p z) ^
        (l.val+1) *ᵥ q i) = 0) → ∀ i, c i = 0 := by
  let μ := fun i : Fin k => (i.val:ℝ)+1
  let r := u ∘ p
  let z := fun i => μ i / (r i ⬝ᵥ r i)
  have hμ : Function.Injective μ := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val:ℝ)+1 = j.val+1 from h)
  have hr (i : Fin k) : r i ⬝ᵥ r i ≠ 0 := by
    intro hz
    have e : u (p i) = 0 := dotProduct_self_eq_zero.mp hz
    exact hp i (by rw [e,zero_dotProduct])
  have hζ (i : Fin k) : z i * (r i ⬝ᵥ r i) = μ i := div_mul_cancel₀ _ (hr i)
  refine ⟨z,?_⟩
  intro c hc
  have hh (l : Fin k) : ∑ i, (c i * (z i * (r i ⬝ᵥ q i)^2)) * μ i ^ (l : ℕ) = 0 := by
    have h := hc l
    simp only [stiffness_insert] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [mul_assoc,← matching_reading (r := r) (q := q) z μ i (ho i) (ht i) (hζ i)]
  have hn := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun i => c i * (z i * (r i ⬝ᵥ q i)^2)) hμ hh
  intro i
  have hμ₀ : μ i ≠ 0 := by unfold μ; positivity
  exact (mul_eq_zero.mp (congrFun hn i)).resolve_right
    (mul_ne_zero (div_ne_zero hμ₀ (hr i)) (pow_ne_zero _ (hp i)))

theorem matching_separates (hk : k ≤ n) (p : Fin k → ι)
    (ho : ∀ i j, j ≠ i → u (p j) ⬝ᵥ u (p i) = 0)
    (ht : ∀ i j, j ≠ i → u (p j) ⬝ᵥ q i = 0)
    (hp : ∀ i, u (p i) ⬝ᵥ q i ≠ 0) :
    ∃ w, Separates (n+1) u w q := by
  obtain ⟨z,hz⟩ := matching_shifted p ho ht hp
  exact ⟨insertWeights p z,fun c hc => hz c fun l => hc ⟨l.val+1,by omega⟩⟩

/-- Choose mutually disjoint old edges, one meeting each new edge
and none of the others. No eigenvectors of the full graph are used. -/
theorem Covers.matching (s : Covers u a) (old : certificate n u ≠ 0)
    (new : ∀ i c, basisMatrix u a *ᵥ c ≠ q i) (hk : k ≤ n) (p : Fin k → ι)
    (ho : ∀ i j, j ≠ i → u (p j) ⬝ᵥ u (p i) = 0)
    (ht : ∀ i j, j ≠ i → u (p j) ⬝ᵥ q i = 0)
    (hp : ∀ i, u (p i) ⬝ᵥ q i ≠ 0) :
    certificate (n+1) (Sum.elim u q) ≠ 0 := by
  obtain ⟨w,h⟩ := matching_separates hk p ho ht hp
  exact s.extend old new h


/-- The moment of order zero can accommodate one additional edge
disjoint from the whole matching. -/
theorem Covers.matching_extra {d : Fin (k+1) → σ → ℝ}
    (s : Covers u a) (old : certificate n u ≠ 0)
    (new : ∀ i c, basisMatrix u a *ᵥ c ≠ d i) (hk : k ≤ n) (p : Fin k → ι)
    (ho : ∀ i j, j ≠ i → u (p j) ⬝ᵥ u (p i) = 0)
    (ht : ∀ i j, j ≠ i → u (p j) ⬝ᵥ d i.succ = 0)
    (hp : ∀ i, u (p i) ⬝ᵥ d i.succ ≠ 0)
    (hx : ∀ i, u (p i) ⬝ᵥ d 0 = 0) :
    certificate (n+1) (Sum.elim u d) ≠ 0 := by
  obtain ⟨z,hz⟩ := matching_shifted (q := fun i => d i.succ) p ho ht hp
  apply s.extend (w := insertWeights p z) old new
  have h₀ : stiffness u (insertWeights p z) *ᵥ d 0 = 0 := by
    rw [stiffness_insert,stiffness_apply]
    simp [hx]
  intro c hc
  have he : ∀ i : Fin k, c i.succ = 0 := by
    apply hz (fun i => c i.succ)
    intro l
    have eq := hc ⟨l.val+1,by omega⟩
    rw [Fin.sum_univ_succ,readings,pow_succ,← mulVec_mulVec,h₀,mulVec_zero,
      dotProduct_zero,mul_zero,zero_add] at eq
    exact eq
  have eq := hc ⟨0,by omega⟩
  rw [Fin.sum_univ_succ] at eq
  simp only [he,zero_mul,Finset.sum_const_zero,add_zero,readings,pow_zero,one_mulVec] at eq
  exact Fin.cases ((mul_eq_zero.mp eq).resolve_right
    (mt dotProduct_self_eq_zero.mp (off_space (new 0)))) he

assert_kernel_only matching_reading
assert_kernel_only matching_shifted
assert_kernel_only Covers.matching_extra
assert_kernel_only matching_separates
assert_kernel_only Covers.matching
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
