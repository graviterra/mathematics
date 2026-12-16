import TetraStereo.Combinatorics.LeapEventRecurrence

/-!
# Realizing repeated residue patterns at distinct sites

Use a separate length-n interval for each reading. Every prime dividing n
sees the same residue as before. Powers of n supply arbitrarily large
rings with exactly the original prime candidates.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual

open Finset Sparse

variable {n p q d m N : ℕ}

def SamePrimes (n N : ℕ) := ∀ r : ℕ, r.Prime → (r ∣ n ↔ r ∣ N)

def OnRing (N d m : ℕ) :=
  ∃ L : Fin m → ℕ, Function.Injective L ∧ (∀ i, L i < N) ∧ Design N d L

def Expandable (n d m : ℕ) := ∃ N, SamePrimes n N ∧ OnRing N d m

theorem transport (same : SamePrimes n N) {L : Fin m → ℕ} :
    Design n d L ↔ Design N d L := by
  constructor
  · exact fun h r s _ _ hr rn hs sn rs =>
      h r s hr ((same r hr).mpr rn) hs ((same s hs).mpr sn) rs
  exact fun h r s _ _ hr rn hs sn rs =>
    h r s hr ((same r hr).mp rn) hs ((same s hs).mp sn) rs

theorem distinct_sites (hn : 0 < n) (same : SamePrimes n N) (room : m*n ≤ N)
    (h : Feasible n d m) : OnRing N d m := by
  obtain ⟨L,design⟩ := h
  let M := fun i : Fin m => L i % n + n * i.val
  have residue (r : ℕ) [NeZero r] (rn : r ∣ n) : project M r = project L r := by
    funext i
    apply Fin.ext
    change M i % r = L i % r
    rw [← Nat.mod_mod_of_dvd _ rn]
    unfold M
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_mod_of_dvd _ rn]
  have index (i : Fin m) : M i / n = i.val := by
    unfold M
    rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt (Nat.mod_lt _ hn),Nat.zero_add]
  refine ⟨M,?_,?_,(transport same).mp ?_⟩
  · intro i j e
    exact Fin.ext (by rw [← index i,← index j,e])
  · intro i
    have lt := Nat.mul_le_mul_left n (show i.val+1 ≤ m from i.isLt)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm n m] at lt
    have := Nat.mod_lt (L i) hn
    unfold M
    omega
  intro r s _ _ hr rn hs sn rs
  rw [residue r rn,residue s sn]
  exact design r s hr rn hs sn rs

theorem least_on_ring (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p)
    (same : SamePrimes n N) (room : minimum n d*n ≤ N) :
    IsLeast {m | OnRing N d m} (minimum n d) := by
  have opt := least hn top hp d
  refine ⟨distinct_sites hn same room opt.1,?_⟩
  rintro m ⟨L,_,_,h⟩
  exact opt.2 ⟨L,(transport same).mpr h⟩

theorem power_same (n k : ℕ) : SamePrimes n (n^(k+1)) := by
  intro r hr
  exact ⟨fun h => h.trans (dvd_pow_self _ (Nat.succ_ne_zero k)),hr.dvd_of_dvd_pow⟩

theorem plenty (hn : 2 ≤ n) (m : ℕ) : m*n ≤ n^(m+1) := by
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _))

theorem expandable_iff (hn : 2 ≤ n) :
    Expandable n d m ↔ Feasible n d m := by
  constructor
  · rintro ⟨N,same,L,_,_,design⟩
    exact ⟨L,(transport same).mpr design⟩
  intro h
  exact ⟨_,power_same n m,distinct_sites (by omega) (power_same n m) (plenty hn m) h⟩

theorem least_distinct (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p) (d : ℕ) :
    IsLeast {m | Expandable n d m} (minimum n d) := by
  have size := Nat.le_of_dvd hn top.ln
  simp only [expandable_iff (by omega : 2 ≤ n)]
  exact least hn top hp d

assert_kernel_only transport
assert_kernel_only distinct_sites
assert_kernel_only least_on_ring
assert_kernel_only power_same
assert_kernel_only plenty
assert_kernel_only expandable_iff
assert_kernel_only least_distinct

end TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual
