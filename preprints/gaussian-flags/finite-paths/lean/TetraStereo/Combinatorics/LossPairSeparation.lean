import TetraStereo.Combinatorics.LossPairMetric
import TetraStereo.Combinatorics.LossGridIntrinsic

/-! # Separation for any two comonotone paths

The codes used by the two readings may have been chosen independently.
A common decomposition is needed only to compute the distance. Even a
single unequal digit time in that decomposition gives positive distance.
-/
namespace Graviterra.LossGrid.Code
open Radix FrameRoute Fintype GridMetric SignedSelection
noncomputable section
variable {S : Rules} (h : Output S) {A : Type} [Fintype A] [Nonempty A]
    {P Q : ℝ → Setoid A} (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

theorem distance_in (B : Code P) (C : Code Q)
    {m : ℕ} {d : Fin m → ℕ} (pos : ∀ i, 1 < d i) {x y : Fin m → ℝ}
    (ax : Antitone x) (ay : Antitone y) {e : A ≃ (∀ i, Fin (d i))}
    (rx : ChainFactor.Reads P x e) (ry : ChainFactor.Reads Q y e) :
    sq (G) (B.value c h u) (C.value c h u) = ∑ i, rate (d i) * (x i - y i)^2 := by
  let X : Code P := ⟨m,d,pos,x,ax,e,rx⟩
  let Y : Code Q := ⟨m,d,pos,y,ay,e,ry⟩
  rw [B.intrinsic c h u X,C.intrinsic c h u Y]
  exact shared_metric h c u pos ax ay rx ry

theorem pairing_in (B : Code P) (C : Code Q)
    {m : ℕ} {d : Fin m → ℕ} (pos : ∀ i, 1 < d i) {x y : Fin m → ℝ}
    (ax : Antitone x) (ay : Antitone y) {e : A ≃ (∀ i, Fin (d i))}
    (rx : ChainFactor.Reads P x e) (ry : ChainFactor.Reads Q y e) :
    cross (G) (B.value c h u) (C.value c h u) = ∑ i, rate (d i) * x i * y i := by
  let X : Code P := ⟨m,d,pos,x,ax,e,rx⟩
  let Y : Code Q := ⟨m,d,pos,y,ay,e,ry⟩
  rw [B.intrinsic c h u X,C.intrinsic c h u Y]
  exact shared_pairing h c u pos ax ay rx ry

theorem separates (B : Code P) (C : Code Q)
    (ch : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    B.value c h u = C.value c h u ↔ P = Q := by
  constructor
  · intro eq
    obtain ⟨m,d,e,x,y,pos,ax,ay,rx,ry,_⟩ := ChainFactor.common B.reads.path C.reads.path ch
    have z := distance_in h c u B C pos ax ay rx ry
    rw [eq,sq_same] at z
    have rd (i) : 0 < rate (d i) := div_pos
      (Real.log_pos (by exact_mod_cast pos i)) (Real.log_pos (by norm_num))
    have ht : x = y := by
      funext i
      have zero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (rd j).le (sq_nonneg (x j - y j)))).mp z.symm i
        (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (rd i).ne'))
    subst y
    exact funext fun s => Setoid.ext fun a b => (rx s a b).trans (ry s a b).symm
  rintro rfl
  exact B.intrinsic c h u C

#print axioms distance_in
#print axioms pairing_in
#print axioms separates
end
end Graviterra.LossGrid.Code
