import TetraStereo.Combinatorics.ShortLinkQuery

/-!
# Paired arithmetic of bounded depth

A chain relates values in two fields. Each arithmetic operation consumes
one step. Soundness only asks that paired values vanish simultaneously.
-/
namespace Zakharov.Transport
open Polynomial Finset

structure Chain (K L : Type) [Field K] [Field L] where
  rel : ℕ → K → L → Prop
  zero : ∀ s, rel s 0 0
  one : ∀ s, rel s 1 1
  mono : ∀ {s t a b}, s ≤ t → rel s a b → rel t a b
  add : ∀ {s a b c d}, rel s a b → rel s c d → rel (s+1) (a+c) (b+d)
  sub : ∀ {s a b c d}, rel s a b → rel s c d → rel (s+1) (a-c) (b-d)
  mul : ∀ {s a b c d}, rel s a b → rel s c d → rel (s+1) (a*c) (b*d)

namespace Chain
variable {K L : Type} [Field K] [Field L] (R : Chain K L)

def Sound (s : ℕ) : Prop := ∀ ⦃a b⦄, R.rel s a b → (a=0 ↔ b=0)
def Paired (s : ℕ) (P : K[X]) (Q : L[X]) : Prop := ∀ i, R.rel s (P.coeff i) (Q.coeff i)

variable {R} {s t D : ℕ} {P A : K[X]} {Q B : L[X]}

theorem Sound.down (h : R.Sound t) (le : s ≤ t) : R.Sound s :=
  fun _ _ e => h (R.mono le e)

theorem Paired.mono (hp : R.Paired s P Q) (le : s ≤ t) : R.Paired t P Q :=
  fun i => R.mono le (hp i)

theorem Paired.nz (hp : R.Paired s P Q) (ok : R.Sound s) : P ≠ 0 ↔ Q ≠ 0 := by
  apply not_congr
  rw [Polynomial.ext_iff,Polynomial.ext_iff]
  exact forall_congr' fun i => by simpa only [coeff_zero] using ok (hp i)

theorem Paired.degree (hp : R.Paired s P Q) (ok : R.Sound s) : P.natDegree = Q.natDegree := by
  by_cases h : P = 0
  · have h' := (not_iff_not.mp (hp.nz ok)).mp h
    simp [h,h']
  apply le_antisymm
  · exact le_natDegree_of_ne_zero ((not_congr (ok (hp P.natDegree))).mp
      (mt leadingCoeff_eq_zero.mp h))
  · exact le_natDegree_of_ne_zero ((not_congr (ok (hp Q.natDegree))).mpr
      (mt leadingCoeff_eq_zero.mp ((hp.nz ok).mp h)))

theorem sum {I : Type} (R : Chain K L) (S : Finset I) {a : I → K} {b : I → L}
    (h : ∀ i ∈ S, R.rel s (a i) (b i)) : R.rel (s+S.card) (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using R.zero s
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,← Nat.add_assoc]
    exact R.add (R.mono (Nat.le_add_right _ _) (h _ (mem_insert_self _ _)))
      (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem convolution {F : Type} [Field F] (f g : F[X]) (n : ℕ)
    (hf : f.natDegree ≤ D) :
    (f*g).coeff n = ∑ i ∈ range (D+1), f.coeff i * (if i ≤ n then g.coeff (n-i) else 0) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr_of_eq_on_inter
  · intro i hi hj
    dsimp only
    rw [mem_range] at hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),zero_mul]
  · intro i hi hj
    rw [mem_range] at hj
    rw [if_neg (by omega),mul_zero]
  · intro i hi _
    have b := mem_range.mp hi
    rw [if_pos (by omega)]

theorem Paired.mul (hp : R.Paired s P Q) (ha : R.Paired s A B)
    (hd : P.natDegree ≤ D) (he : Q.natDegree ≤ D) :
    R.Paired (s+(D+2)) (P*A) (Q*B) := by
  intro n
  rw [convolution _ _ _ hd,convolution _ _ _ he]
  have eq : s+(D+2) = (s+1)+(range (D+1)).card := by rw [card_range]; omega
  rw [eq]
  apply R.sum
  intro i _
  apply R.mul (hp i)
  split
  · exact ha _
  · exact R.zero _

assert_kernel_only Paired.mul
assert_kernel_only Paired.degree
end Chain
end Zakharov.Transport
