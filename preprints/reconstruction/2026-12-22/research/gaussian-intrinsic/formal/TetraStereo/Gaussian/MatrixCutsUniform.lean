import TetraStereo.Gaussian.MatrixCutsProduct
import TetraStereo.Gaussian.ShearTransport

/-!
# Graviterra — uniform finite control on every label of the Gaussian diagram

The matrix can be chosen anew at each depth after inspecting the
candidate label. Hence forward preservation by the whole product
is equivalent to a single uniform small-leakage estimate. The
estimate applies to every stage representative of each old label.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear Hat Filter
open scoped Topology

theorem independent_iff {X : ℕ → Type} [∀ n, Nonempty (X n)]
    (l : Filter ℕ) (q : ∀ n, X n → ℝ) :
    (∀ f : ∀ n, X n, Tendsto (fun n => q n (f n)) l (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ x, |q n x| < ε := by
  constructor
  · intro h ε he
    classical
    have choose_one (n) : ∃ x, |q n x| < ε → ∀ y, |q n y| < ε := by
      by_cases a : ∀ y, |q n y| < ε
      · exact ⟨Classical.arbitrary _, fun _ => a⟩
      obtain ⟨y,hy⟩ := not_forall.mp a
      exact ⟨y, fun b => (hy b).elim⟩
    choose f hf using choose_one
    filter_upwards [Metric.tendsto_nhds.mp (h f) ε he] with n hn
    exact hf n (by simpa [Real.dist_eq] using hn)
  intro h f
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h ε he] with n hn
  simpa [Real.dist_eq] using hn (f n)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) {J : Type}

def leak (P : Label (gaussian I u hu) J) (n : ℕ) (M : Square (depth n)) :=
  let Q := (P n).map (tupleMap J (repeatFrame I (stageAction (room n) M)))
  let common : AddSubgroup (J → Alphabet I n) := Q ⊓ P n
  size (Alphabet I n) Q - size (Alphabet I n) common

variable [Fintype J]

theorem uniform_iff (P : Label (gaussian I u hu) J) :
    (∀ M, ∀ v ∈ hat P, productAction I u hu M ∘ v ∈ hat P) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along (gaussian I u hu),
        ∀ M, |leak I u hu P n M| < ε := by
  rw [← independent_iff (along (gaussian I u hu)) (leak I u hu P)]
  exact forall_congr' fun M => keep_hat_iff _ (systemAction I u hu M) P

#print axioms independent_iff
#print axioms uniform_iff

end Graviterra.MatrixCuts
