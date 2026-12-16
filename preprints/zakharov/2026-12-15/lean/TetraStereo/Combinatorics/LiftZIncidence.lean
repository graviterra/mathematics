import TetraStereo.Combinatorics.LiftZPlanes
namespace Zakharov.Family.LiftZ.Eight
open Ten Finset Face
variable {n : ℕ} {Y : Configuration (Fin n) 3} {a b c d : I}
set_option maxHeartbeats 3000000

theorem totalEq (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    V Y a + V Y b + V Y c + V Y d + O Y a + O Y b + O Y c + O Y d + X Y a b + X Y a c + X Y a d + X Y b a + X Y b c + X Y b d + X Y c a + X Y c b + X Y c d + X Y d a + X Y d b + X Y d c = n := by
  have cert : all fun a b c d p => decide (hit (ptV a) p + hit (ptV b) p + hit (ptV c) p + hit (ptV d) p + hit (ptO a) p + hit (ptO b) p + hit (ptO c) p + hit (ptO d) p + hit (ptX a b) p + hit (ptX a c) p + hit (ptX a d) p + hit (ptX b a) p + hit (ptX b c) p + hit (ptX b d) p + hit (ptX c a) p + hit (ptX c b) p + hit (ptX c d) p + hit (ptX d a) p + hit (ptX d b) p + hit (ptX d c) p = ((1:ℕ))) := by decide +kernel
  have eq : (∑ i : Fin n, (fun p : Point => hit (ptV a) p + hit (ptV b) p + hit (ptV c) p + hit (ptV d) p + hit (ptO a) p + hit (ptO b) p + hit (ptO c) p + hit (ptO d) p + hit (ptX a b) p + hit (ptX a c) p + hit (ptX a d) p + hit (ptX b a) p + hit (ptX b c) p + hit (ptX b d) p + hit (ptX c a) p + hit (ptX c b) p + hit (ptX c d) p + hit (ptX d a) p + hit (ptX d b) p + hit (ptX d c) p) (Y i)) = (∑ i : Fin n, (fun p : Point => (1:ℕ)) (Y i)) := by
    exact sum_congr rfl fun i _ => of_decide_eq_true (cert.atSite hd (mem i))
  simpa only [V,X,O,wt,score,count,sum_add_distrib,← mul_sum,← Nat.cast_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using eq

theorem bottomEq (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    V Y a + V Y b + V Y c + O Y d + X Y a b + X Y a c + X Y b a + X Y b c + X Y c a + X Y c b = count Y d 0 := by
  have cert : all fun a b c d p => decide (hit (ptV a) p + hit (ptV b) p + hit (ptV c) p + hit (ptO d) p + hit (ptX a b) p + hit (ptX a c) p + hit (ptX b a) p + hit (ptX b c) p + hit (ptX c a) p + hit (ptX c b) p = (if level d p = 0 then (1:ℕ) else 0)) := by decide +kernel
  have eq : (∑ i : Fin n, (fun p : Point => hit (ptV a) p + hit (ptV b) p + hit (ptV c) p + hit (ptO d) p + hit (ptX a b) p + hit (ptX a c) p + hit (ptX b a) p + hit (ptX b c) p + hit (ptX c a) p + hit (ptX c b) p) (Y i)) = (∑ i : Fin n, (fun p : Point => if level d p = 0 then (1:ℕ) else 0) (Y i)) := by
    exact sum_congr rfl fun i _ => of_decide_eq_true (cert.atSite hd (mem i))
  simpa only [V,X,O,wt,score,count,sum_add_distrib,← mul_sum,← Nat.cast_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using eq

theorem middleEq (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    O Y a + O Y b + O Y c + X Y a d + X Y b d + X Y c d = count Y d 1 := by
  have cert : all fun a b c d p => decide (hit (ptO a) p + hit (ptO b) p + hit (ptO c) p + hit (ptX a d) p + hit (ptX b d) p + hit (ptX c d) p = (if level d p = 1 then (1:ℕ) else 0)) := by decide +kernel
  have eq : (∑ i : Fin n, (fun p : Point => hit (ptO a) p + hit (ptO b) p + hit (ptO c) p + hit (ptX a d) p + hit (ptX b d) p + hit (ptX c d) p) (Y i)) = (∑ i : Fin n, (fun p : Point => if level d p = 1 then (1:ℕ) else 0) (Y i)) := by
    exact sum_congr rfl fun i _ => of_decide_eq_true (cert.atSite hd (mem i))
  simpa only [V,X,O,wt,score,count,sum_add_distrib,← mul_sum,← Nat.cast_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using eq

theorem zeroEq (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    ((3*V Y a + 2*X Y a b + 2*X Y a c + X Y b a + X Y c a + O Y d : ℕ) : ℤ) = score Y d 0 a := by
  have cert : all fun a b c d p => decide (((3*hit (ptV a) p + 2*hit (ptX a b) p + 2*hit (ptX a c) p + hit (ptX b a) p + hit (ptX c a) p + hit (ptO d) p : ℕ) : ℤ) = (if level d p = 0 then level a p else 0)) := by decide +kernel
  have eq : (∑ i : Fin n, (fun p : Point => ((3*hit (ptV a) p + 2*hit (ptX a b) p + 2*hit (ptX a c) p + hit (ptX b a) p + hit (ptX c a) p + hit (ptO d) p : ℕ) : ℤ)) (Y i)) = (∑ i : Fin n, (fun p : Point => if level d p = 0 then level a p else 0) (Y i)) := by
    exact sum_congr rfl fun i _ => of_decide_eq_true (cert.atSite hd (mem i))
  simpa only [V,X,O,wt,score,count,sum_add_distrib,← mul_sum,← Nat.cast_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using eq

theorem oneEq (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    ((2*X Y a d + O Y b + O Y c : ℕ) : ℤ) = score Y d 1 a := by
  have cert : all fun a b c d p => decide (((2*hit (ptX a d) p + hit (ptO b) p + hit (ptO c) p : ℕ) : ℤ) = (if level d p = 1 then level a p else 0)) := by decide +kernel
  have eq : (∑ i : Fin n, (fun p : Point => ((2*hit (ptX a d) p + hit (ptO b) p + hit (ptO c) p : ℕ) : ℤ)) (Y i)) = (∑ i : Fin n, (fun p : Point => if level d p = 1 then level a p else 0) (Y i)) := by
    exact sum_congr rfl fun i _ => of_decide_eq_true (cert.atSite hd (mem i))
  simpa only [V,X,O,wt,score,count,sum_add_distrib,← mul_sum,← Nat.cast_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using eq

assert_kernel_only totalEq
assert_kernel_only zeroEq
end Zakharov.Family.LiftZ.Eight
