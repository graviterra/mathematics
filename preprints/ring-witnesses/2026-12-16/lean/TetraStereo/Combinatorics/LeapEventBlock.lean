import TetraStereo.Combinatorics.LeapEventSlope

/-!
# Long consecutive blocks attain the critical ratio

Take k complete periods of the top pair. For every other pair keep only
whole periods of n. Their strict advantage per period eventually pays for
all readings discarded at the end.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual

open Finset Sparse

variable {n p q m d r s k : ℕ}

theorem whole_cycles (hn : 0 < n) (top : TopPair n p q)
    (large : gap n p q * n ≤ k) :
    k*(p+q-2) ≤ (k*(p*q)/n)*(gap n p q+1) := by
  have dv := ((Nat.coprime_primes top.lp top.rp).mpr top.lt.ne).mul_dvd_of_dvd_of_dvd
    top.ln top.rn
  have pp := Nat.mul_pos top.lp.pos top.rp.pos
  let a := gap n p q
  let t := k*(p*q)/n
  have le : a ≤ t := (Nat.le_div_iff_mul_le hn).mpr
    (large.trans (Nat.le_mul_of_pos_right _ pp))
  have bound : k*(p*q) ≤ n*(t+1) := (Nat.lt_mul_div_succ _ hn).le
  refine Nat.le_of_mul_le_mul_left ?_ hn
  calc
    n*(k*(p+q-2)) = k*(n*(p+q-2)) := by ring
    _ = k*(p*q)*a := by rw [← gap_scale dv]; unfold a; ring
    _ ≤ n*(t+1)*a := Nat.mul_le_mul_right _ bound
    _ = n*(t*a + a) := by ring
    _ ≤ n*(t*a + t) := Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)
    _ = n*(t*(a+1)) := by ring

theorem block (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p)
    (large : gap n p q*n ≤ k) :
    Design n (k*(p+q-2)) (stepBy (k*(p*q)) 1) := by
  intro r s _ _ hr rn hs sn rs
  have cop := (Nat.coprime_primes hr hs).mpr rs.ne
  by_cases both : r = p ∧ s = q
  · obtain ⟨rfl,rfl⟩ := both
    apply crop (n := k*(r*s)) (Nat.coprime_one_right _) (Nat.coprime_one_right _) cop
      ((dvd_mul_right r s).trans (dvd_mul_left _ k))
      ((dvd_mul_left s r).trans (dvd_mul_left _ k))
    rw [Nat.sub_self,Nat.add_zero,gap,Nat.mul_div_cancel _ (Nat.mul_pos hr.pos hs.pos)]
  let t := k*(p*q)/n
  apply crop (n := t*n) (Nat.coprime_one_right _) (Nat.coprime_one_right _) cop
    (rn.trans (dvd_mul_left _ t)) (sn.trans (dvd_mul_left _ t))
  have eq : gap (t*n) r s = t*gap n r s := by
    rw [gap,gap,Nat.mul_div_assoc t (cop.mul_dvd_of_dvd_of_dvd rn sn),Nat.mul_assoc]
  have small : t*n ≤ k*(p*q) := Nat.div_mul_le_self _ _
  rw [Nat.sub_eq_zero_of_le small,Nat.add_zero,eq]
  exact (whole_cycles hn top large).trans
    (Nat.mul_le_mul_left _ (strict_gap hn top hp hr rn hs sn rs both))

def Feasible (n d m : ℕ) := ∃ L : Fin m → ℕ, Design n d L

open scoped Classical in
noncomputable def minimum (n d : ℕ) :=
  if h : ∃ m, Feasible n d m then Nat.find h else 0

theorem possible (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p) (d : ℕ) :
    ∃ m, Feasible n d m := by
  let k := gap n p q*n + d
  have b := block hn top hp (show gap n p q*n ≤ k by unfold k; omega)
  have g : 0 < p+q-2 := by omega
  have dsmall : d ≤ k := by unfold k; omega
  refine ⟨_,stepBy (k*(p*q)) 1,?_⟩
  intro r s _ _ hr rn hs sn rs u v hu hv
  exact (dsmall.trans (Nat.le_mul_of_pos_right k g)).trans (b r s hr rn hs sn rs u v hu hv)

theorem least (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p) (d : ℕ) :
    IsLeast {m | Feasible n d m} (minimum n d) := by
  classical
  have e := possible hn top hp d
  rw [minimum,dif_pos e]
  exact ⟨Nat.find_spec e,fun _ h => Nat.find_min' e h⟩

theorem scale_lower (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p) (d : ℕ) :
    d*(p*q) ≤ minimum n d * (p+q-2) := by
  obtain ⟨L,h⟩ := (least hn top hp d).1
  exact lower top h

theorem long_step (hn : 0 < n) (top : TopPair n p q) (hp : 3 ≤ p) (d : ℕ)
    (large : gap n p q*n ≤ k) :
    minimum n (d+k*(p+q-2)) ≤ minimum n d + k*(p*q) := by
  obtain ⟨L,h⟩ := (least hn top hp d).1
  exact (least hn top hp _).2 ⟨_,append h (block hn top hp large)⟩

assert_kernel_only whole_cycles
assert_kernel_only block
assert_kernel_only possible
assert_kernel_only least
assert_kernel_only scale_lower
assert_kernel_only long_step

end TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual
