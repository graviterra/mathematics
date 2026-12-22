import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilitySharp

/-! # The rooted transport rate at the two derivative orders of E7 -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Transport

variable {R B m ε : ℝ} {Q : Type} [Fintype Q] {q : Q → Row P} {d : ℕ}

def W (a b : Atoms R) (n : ℕ) := Wpow a b n ^ (1/(n:ℝ))

theorem nonneg (a b : Atoms R) (n : ℕ) : 0 ≤ Wpow a b n := by
  apply Real.sInf_nonneg
  rintro q ⟨z,hz,rfl⟩
  unfold Transport.cost Transport.tally
  apply List.sum_nonneg
  intro v hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (hz.legal p hp).1.le (pow_nonneg (abs_nonneg _) _)

theorem root {a b : Atoms R} {C : ℝ} (he : 0 ≤ ε) (hb : Wpow a b n ≤ C * ε) :
    W a b n ≤ (max 1 C)^(1/(n:ℝ)) * ε^(1/(n:ℝ)) := by
  rw [← Real.mul_rpow (by positivity : 0 ≤ max 1 C) he]
  exact Real.rpow_le_rpow (nonneg _ _ _)
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)) (by positivity)

theorem E7_two (f : FullRank q J (2*r)) (hr : 1 ≤ r) (ht : 0 < h) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed q a b h (2*r) ε → ∀ i, ∀ ha : 0 < (a.atoms i).mass,
      ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (a.nodes i).card ≤ r → (b.nodes i).card ≤ r →
      W ((a.atoms i).unit ha) ((b.atoms i).unit hb) (2*r-1) ≤
        C * ε^(1/((2*r-1:ℕ):ℝ)) := by
  let d := 2*r-2
  have e : d+2 = 2*r := by unfold d; omega
  have f' : FullRank q J (d+2) := by rwa [e]
  obtain ⟨A,bound⟩ := two_caps f' ht hR hB hm
  refine ⟨(max 1 A)^(1/((2*r-1:ℕ):ℝ)),by positivity,?_⟩
  intro a b ah bh ε he obs i ha hb hmb c₁ c₂
  apply root he
  rw [show 2*r-1 = d+1 by omega]
  exact bound a b ah bh ε he (by rwa [e]) i ha hb hmb (by omega)

theorem E7_one (f : FullRank q J (2*r)) (hr : 1 ≤ r) (ht : 0 < h) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hm : 0 < m) (i : ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed q a b h (2*r) ε →
      (∀ t, |b.report (q t).diag h (2*r) - a.report (q t).diag h (2*r)| ≤ ε) →
      ∀ ha : 0 < (a.atoms i).mass, ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (∀ j, (a.nodes j).card ≤ r) →
      W ((a.atoms i).unit ha) ((b.atoms i).unit hb) (2*r) ≤
        C * ε^(1/((2*r:ℕ):ℝ)) := by
  let d := 2*r-1
  have e : d+1 = 2*r := by unfold d; omega
  have f' : FullRank q J (d+1) := by rwa [e]
  obtain ⟨A,bound⟩ := one_cap_diagonal f' ht hR hB hm i
  refine ⟨(max 1 A)^(1/((2*r:ℕ):ℝ)),by positivity,?_⟩
  intro a b ah bh ε he obs extra ha hb hmb c
  apply root he
  rw [← e]
  exact bound a b ah bh ε he (by rwa [e]) (by rwa [e]) ha hb hmb
    (fun j => by rw [e]; exact Nat.mul_le_mul_left _ (c j))

theorem E7_sharp (f : FullRank q J (2*r)) (hr : 1 ≤ r) (hp : P.toLinearMap.IsSymmetric)
    (ht : 0 < h) (hR : 0 < R) (i : ι) :
    Sharpness P J q R h i (2*r-2) ∧ Sharpness P J (fun t => (q t).diag) R h i (2*r-1) :=
  ⟨sharp_full hp ht hR (by rwa [show 2*r-2+2 = 2*r by omega]) i,
   sharp_diagonal hp ht hR (by rwa [show 2*r-1+1 = 2*r by omega]) i⟩

assert_kernel_only nonneg
assert_kernel_only root
assert_kernel_only E7_two
assert_kernel_only E7_one
assert_kernel_only E7_sharp
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
