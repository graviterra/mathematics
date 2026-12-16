import TetraStereo.Combinatorics.ShortDescentResult
import TetraStereo.Combinatorics.GeoClassPosition

/-!
# Three planes of local readings in a single residual frame

Coordinate planes for three arbitrary pairs can be generated using
three axes and one extra vector. Rescale the axes once for all three
planes. The resulting local frames are prime linear combinations of
the same global frame, including when some planes coincide.
-/
namespace Zakharov.Transport.Trio
open Specialize.Triple Finset
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def test (u v : E K) : K := ∑ i, u i * v i

theorem combine (a b : K) (x y v : E K) :
    test (a • x + b • y) v = a * test x v + b * test y v := by
  simp [test,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem combine3 (a b c : K) (x y z v : E K) :
    test (a • x + b • y + c • z) v =
      a * test x v + b * test y v + c * test z v := by
  simp [test,add_mul,sum_add_distrib,mul_sum,mul_assoc]

def Supported (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (U : Fin 3 → E K) (x : E K) :=
  ∀ φ : K →ₗ[ZMod p] ZMod p, ∀ v : E K, (∀ j, φ (test (U j) v) = 0) → φ (test x v) = 0

def Adapted (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (U : Fin 3 → E K) (x y : E K) :=
  ∃ a b c, Frame a b c ∧ Pair x y a ∧ Pair x y b ∧
    Supported p U a ∧ Supported p U b ∧ Supported p U c

private theorem rescale {U : Fin 3 → E K} {x : E K}
    (h : ∃ a : K, a ≠ 0 ∧ ∃ b : Fin 3 → ZMod p, ∀ j, x j = a *
        ∑ i, algebraMap (ZMod p) K (b i) * U i j) :
    ∃ s : K, s ≠ 0 ∧ Supported p U (s • x) := by
  obtain ⟨a,na,b,hb⟩ := h
  refine ⟨a⁻¹,inv_ne_zero na,fun φ v zero => ?_⟩
  have eq : test (a⁻¹ • x) v = ∑ i, b i • test (U i) v := by
    simp only [test,Pi.smul_apply,smul_eq_mul,hb,inv_mul_cancel_left₀ na,
      sum_mul,Algebra.smul_def,mul_sum,mul_assoc]
    exact sum_comm
  simp [eq,map_smul,zero]

private theorem mul_pair {x y z : E K} (a : K) (h : Pair x y z) : Pair x y (a • z) := by
  obtain ⟨b,c,rfl⟩ := h
  exact ⟨a*b,a*c,by rw [smul_add,smul_smul,smul_smul]⟩

private theorem mul_frame {x y z : E K} (h : Frame x y z)
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Frame (a • x) (b • y) (c • z) := by
  intro v
  obtain ⟨r,s,t,e⟩ := h v
  exact ⟨r/a,s/b,t/c,by rw [smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ ha,
    div_mul_cancel₀ _ hb,div_mul_cancel₀ _ hc,e]⟩

theorem align [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (x y : Fin 3 → E K) (h : ∀ i, Indep (x i) (y i)) :
    ∃ U, ∀ i, Adapted p U (x i) (y i) := by
  classical
  letI := Fintype.ofFinite K
  obtain ⟨Y,c,P,Q,R,hY⟩ := coordinate_planes x y h
  let z := c 0 • Y 0 + c 1 • Y 1 + c 2 • Y 2
  let D := insert z (univ.image Y)
  have hd : D.card ≤ 3 + 1 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (by simp)) le_rfl)
  obtain ⟨U,hU⟩ := normalize_directions p D hd
  have aux (v : E K) (hv : Shape Y c v) : ∃ s : K, s ≠ 0 ∧ Supported p U (s • v) := by
    obtain ⟨w,hw,k,rfl⟩ : ∃ w ∈ D, ∃ k : K, v = k • w := by
      rcases hv with ⟨j,k,hj⟩|⟨k,hk⟩
      · exact ⟨Y j,mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)),k,hj⟩
      · exact ⟨z,mem_insert_self _ _,k,hk⟩
    by_cases hk : k = 0
    · exact ⟨1,one_ne_zero,fun φ v _ => by simp [test,hk]⟩
    obtain ⟨s,hs,good⟩ := rescale (hU w hw)
    exact ⟨s/k,div_ne_zero hs hk,by rw [smul_smul,div_mul_cancel₀ _ hk]; exact good⟩
  refine ⟨U,fun i => ?_⟩
  obtain ⟨a,b,d,f,e⟩ := hY i
  obtain ⟨_,h₁,g₁⟩ := aux _ a
  obtain ⟨_,h₂,g₂⟩ := aux _ b
  obtain ⟨_,h₃,g₃⟩ := aux _ d
  exact ⟨_,_,_,mul_frame f h₁ h₂ h₃,mul_pair _ ((e _).mpr ⟨1,0,by simp⟩),
    mul_pair _ ((e _).mpr ⟨0,1,by simp⟩),g₁,g₂,g₃⟩

assert_kernel_only align
#print axioms Zakharov.Transport.Trio.align
end Zakharov.Transport.Trio
