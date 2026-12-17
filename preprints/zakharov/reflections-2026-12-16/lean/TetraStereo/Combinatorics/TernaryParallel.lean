import TetraStereo.Combinatorics.TernaryChoices

/-! # Every parallel two-point fiber can be collapsed over a prime field -/
namespace Zakharov.Lattice.Ternary
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} {p d : ℕ} [Fact p.Prime]

def Bundled {K : Type} [CommRing K] (X : ι × Bool → Fin (d+1) → K)
    (k : Fin (d+1)) (u : Fin (d+1) → K) (Y : ι → Fin d → K) : Prop :=
  ∀ i t l, Y i l = u k * X (i,t) (k.succAbove l) - u (k.succAbove l) * X (i,t) k

theorem collapse_prime {X : ι × Bool → Fin (d+1) → ZMod p} {k : Fin (d+1)}
    {u : Fin (d+1) → ZMod p} {Y : ι → Fin d → ZMod p} (hu : u k ≠ 0)
    (same : Bundled X k u Y) (hx : Hollow p X) : Hollow p Y := by
  have inj := hollow_injective (Fact.out : p.Prime).two_le (fun x : Fin (d+1) → ZMod p => by
    funext l
    rw [Pi.smul_apply,Pi.zero_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]) hx
  have ne (i : ι) : X (i,true) k ≠ X (i,false) k := by
    intro h
    have bad : X (i,true) = X (i,false) := by
      funext j
      by_cases e : j = k
      · rwa [e]
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
      have b := (same i true l).symm.trans (same i false l)
      rw [h] at b
      exact mul_left_cancel₀ hu (sub_left_inj.mp b)
    have := inj bad
    simp at this
  intro a ha i j
  obtain ⟨g,hg⟩ := endpoint_choices (p:=p) (fun i t => X (a i,t) k) (fun i => ne (a i))
  let z (i : Fin p) := (a i,g i)
  have total : ∑ i, X (z i) = 0 := by
    funext l
    rw [sum_apply,Pi.zero_apply]
    by_cases e : l = k
    · subst l;exact hg
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    have h : ∑ i, Y (a i) j = 0 := by
      simpa only [sum_apply,Pi.zero_apply] using congrFun ha j
    simp_rw [fun i => same (a i) (g i) j] at h
    rw [sum_sub_distrib,←mul_sum,←mul_sum,hg,mul_zero,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hu
  exact congrArg Prod.fst (hx z total i j)

assert_kernel_only collapse_prime
#print axioms Zakharov.Lattice.Ternary.collapse_prime
end Zakharov.Lattice.Ternary
