import TetraStereo.Combinatorics.LeapEventBlock

/-!
# An eventual exact increment

In each residue class modulo g = p+q−2 choose a distance at which the
nonnegative integer excess g·M(d)−pq·d is smallest. Appending any
sufficiently long multiple of the critical block preserves this minimum.
The finite maximum of the starting thresholds works for all distances.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual

open Finset Sparse

variable {n p q : ℕ}

def excessOf (a g : ℕ) (f : ℕ → ℕ) (d : ℕ) := f d * g - d * a

theorem champion (a g : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    ∃ b, b%g = r%g ∧ ∀ d, d%g = r%g → excessOf a g f b ≤ excessOf a g f d := by
  classical
  have e : ∃ t, ∃ b, b%g = r%g ∧ excessOf a g f b = t := ⟨_,r,rfl,rfl⟩
  obtain ⟨b,e₁,e₂⟩ := Nat.find_spec e
  exact ⟨b,e₁,fun d h => e₂.le.trans (Nat.find_min' e ⟨d,h,rfl⟩)⟩

theorem stable (a g K : ℕ) (f : ℕ → ℕ) (hg : 0 < g)
    (lo : ∀ d, d*a ≤ f d*g)
    (jump : ∀ d k, K ≤ k → f (d+k*g) ≤ f d + k*a) :
    ∃ N, ∀ d ≥ N, f (d+g) = f d + a := by
  choose b residue best using champion a g f
  have flat (r d : ℕ) (large : b r + K*g ≤ d) (same : d%g = r%g) :
      excessOf a g f d = excessOf a g f (b r) := by
    have sm : b r ≤ d := by omega
    have md : b r ≡ d [MOD g] := (residue r).trans same.symm
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' sm).mp md
    have eq : d = b r + k*g := by rw [Nat.mul_comm k,← hk,Nat.add_sub_of_le sm]
    have big : K ≤ k := Nat.le_of_mul_le_mul_right (by omega : K*g ≤ k*g) hg
    apply le_antisymm _ (best r d same)
    unfold excessOf
    have bound := Nat.mul_le_mul_right g (jump (b r) k big)
    rw [eq]
    rw [Nat.add_mul] at bound
    rw [Nat.add_mul,show k*g*a = k*a*g by ring]
    omega
  refine ⟨(range g).sup (fun r => b r + K*g),?_⟩
  intro d hd
  let r := d%g
  have lt : r < g := Nat.mod_lt _ hg
  have bd : b r + K*g ≤ d :=
    (le_sup (f := fun i => b i + K*g) (mem_range.mpr lt)).trans hd
  have same : d%g = r%g := (Nat.mod_eq_of_lt lt).symm
  have e := (flat r (d+g) (by omega) (by rw [Nat.add_mod_right]; exact same)).trans
    (flat r d bd same).symm
  have l := lo d
  have u := lo (d+g)
  unfold excessOf at e
  rw [Nat.add_mul,Nat.mul_comm g a] at e u
  apply Nat.eq_of_mul_eq_mul_right hg
  rw [Nat.add_mul]
  omega

theorem recurrence (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p) :
    ∃ N, ∀ d ≥ N, minimum n (d+(p+q-2)) = minimum n d + p*q :=
  stable (p*q) (p+q-2) (gap n p q*n) (minimum n) (by omega)
    (scale_lower hn top hp) (fun d _ h => long_step hn top hp d h)

/-- The constructive overhead bound is uniform, including small distances.
It does not require knowing the threshold for exact recurrence. -/
theorem overhead (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p) (d : ℕ) :
    minimum n d * (p+q-2) ≤ d*(p*q) + (gap n p q*n+1)*(p+q-2)*(p*q) := by
  let g := p+q-2
  let K := gap n p q*n
  let k := d/g + (K+1)
  have gp : 0 < g := by unfold g; omega
  have a : k*g ≤ d+(K+1)*g := by
    unfold k
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have b : d ≤ k*g := by
    have z := Nat.lt_mul_div_succ d gp
    rw [Nat.mul_comm g] at z
    exact z.le.trans (Nat.mul_le_mul_right _ (by unfold k; omega))
  have h := block hn top hp (show gap n p q*n ≤ k by change K ≤ k; exact (Nat.le_succ K).trans (Nat.le_add_left _ _))
  have bound : minimum n d ≤ k*(p*q) := by
    apply (least hn top hp d).2
    refine ⟨stepBy _ 1,?_⟩
    intro r s _ _ hr rn hs sn rs u v hu hv
    exact b.trans (h r s hr rn hs sn rs u v hu hv)
  exact (Nat.mul_le_mul_right g bound).trans (by
    rw [Nat.mul_right_comm k]
    simpa only [Nat.add_mul d] using Nat.mul_le_mul_right (p*q) a)

assert_kernel_only champion
assert_kernel_only stable
assert_kernel_only recurrence
assert_kernel_only overhead

end TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual
