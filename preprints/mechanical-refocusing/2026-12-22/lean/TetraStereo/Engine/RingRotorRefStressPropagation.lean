import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStressCuts
import TetraStereo.Engine.RingRotorRefStressSurvey
import TetraStereo.Engine.RingRotorRefAssembly

/-! # Propagation from one active edge on a bipartite spring graph -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Filter Set Refocus
open scoped Topology InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
  {W : Submodule ℝ X} {g f : ι → Y → Y} {x : X}

/-- A bipartite dictionary. Gram entries are the sums of the inverse
masses of the endpoints shared by the edges. The interface uses only
their sign, support and action on one displacement. -/
structure Bipartite (V : Type) (J : ι → X →L[ℝ] Y) extends Incidence V J where
  L : ι → V
  R : ι → V
  apart : ∀ i j, L i ≠ R j
  inj : ∀ i j, L i = L j → R i = R j → i = j
  left : ∀ i, s (L i) i = 1
  right : ∀ i, s (R i) i = -1
  ends : ∀ v i, s v i ≠ 0 → v = L i ∨ v = R i
  gram : ι → ι → ℝ
  entry : ∀ i j z, J i ((J j).adjoint z) = gram i j • z
  nonneg : ∀ i j, 0 ≤ gram i j
  support : ∀ i j, gram i j ≠ 0 ↔ L j = L i ∨ R j = R i
  connected : ∀ a i, Relation.ReflTransGen (fun j k => gram j k ≠ 0) a i

namespace Bipartite

variable (G : Bipartite V J) (p : ι → Stretch)

def weight (a : ι) : ℕ → ι → ℝ
  | 0, i => G.gram a i
  | n+1, i => ∑ j, (p j).k * G.gram j i * weight a n j

theorem positive (a i : ι) : ∃ n, 0 < G.weight p a n i := by
  have nn (n : ℕ) (j : ι) : 0 ≤ G.weight p a n j := by
    induction n generalizing j with
    | zero => exact G.nonneg _ _
    | succ n ih =>
      rw [weight]
      exact Finset.sum_nonneg fun k _ => mul_nonneg
        (mul_nonneg (p k).hk.le (G.nonneg _ _)) (ih _)
  induction G.connected a i with
  | refl =>
    exact ⟨0,lt_of_le_of_ne (G.nonneg _ _) ((G.support a a).mpr (Or.inl rfl)).symm⟩
  | @tail j k _ h ih =>
    obtain ⟨n,hj⟩ := ih
    refine ⟨n+1,?_⟩
    rw [weight]
    apply Finset.sum_pos' (fun m _ => mul_nonneg
      (mul_nonneg (p m).hk.le (G.nonneg _ _)) (nn _ _))
    exact ⟨j,Finset.mem_univ _,mul_pos (mul_pos (p j).hk
      (lt_of_le_of_ne (G.nonneg _ _) h.symm)) hj⟩

def read (J : ι → X →L[ℝ] Y) (p : ι → Stretch) (a : ι) : ℕ → X →ₗ[ℝ] Y
  | 0 => (J a).toLinearMap
  | n+1 => (read J p a n).comp (-(Stretch.stiffness J p).toLinearMap)

theorem read_edge (a i : ι) (n : ℕ) (z : Y) :
    read J p a n ((J i).adjoint z) = G.weight p a n i • z := by
  induction n generalizing i with
  | zero => exact G.entry _ _ _
  | succ n ih =>
    rw [read,LinearMap.comp_apply,LinearMap.neg_apply,map_neg]
    change -read J p a n (linearBonds J (fun j => (p j).k) ((J i).adjoint z)) = _
    rw [linearBonds_apply,weight]
    simp only [assembled,map_sum,G.entry,map_smul,ih,Finset.sum_smul,
      ← Finset.sum_neg_distrib,mul_smul]
    simp only [neg_smul,neg_neg]

variable {T : Set ℝ} {t : ℝ}

def rows (ht : t ∈ T) (hn : t ≠ 0) :
    Rows ({a // 0 < (p a).rest} × ℕ) J (quiet (Stretch.stiffness J p) (Stretch.test J p) T) where
  read q := read J p q.1 q.2
  d q := G.weight p q.1 q.2
  edge q := fun i z => G.read_edge p q.1 i q.2 z
  kill := by
    rintro ⟨⟨a,ha⟩,n⟩ y hy
    change read J p a n y = 0
    induction n generalizing y with
    | zero => exact (Stretch.test_iff _ p y).mp (quiet_dark ht hn hy) a ha
    | succ n ih =>
      rw [read,LinearMap.comp_apply,LinearMap.neg_apply,map_neg]
      change -read J p a n (Stretch.stiffness J p y) = 0
      rw [ih _ (quiet_invariant y hy),neg_zero]

def stars (ht : t ∈ T) (hn : t ≠ 0) (ha : ∃ a, 0 < (p a).rest) :
    G.toIncidence.Stars (G.rows p ht hn) {i | 0 < (p i).rest} where
  L := G.L
  R := G.R
  apart := G.apart
  inj := G.inj
  left := G.left
  right := G.right
  ends := G.ends
  star a h := ⟨(⟨a,h⟩,0),G.support a⟩
  seen i := by
    obtain ⟨a,ha⟩ := ha
    obtain ⟨n,hp⟩ := G.positive p a i
    exact ⟨(⟨a,ha⟩,n),hp.ne'⟩

assert_kernel_only stars
end Bipartite
end TetraStereo.Engine.RingSaddle.Passage
end
