import TetraStereo.Combinatorics.ShortExactEighteen

/-!
# Rational flat covers in dimension four at one prime

Specialize the ticket argument of SmallSpatialChart to one remaining
coordinate. Recheck the lists of GeoProjectLarge with a marked equality
case so the estimate also identifies the only surviving model.
-/
namespace Zakharov.Transport.Four
open Finset Cover Ten
open scoped Classical

variable {n : ℕ}

def Cuts (b : Fin 3 → Row (Fin n)) : Prop :=
  ∀ {r : ℕ}, r ≤ 2 → ∀ (S : Finset (Fin n)) (v : Fin r → Row (Fin n)),
    (∀ j, Generated (fun i k => v k i) (fun i => i ∈ S) (b j)) → S.card ≤ L (1+r)

namespace Cuts
variable {b : Fin 3 → Row (Fin n)} {Y : Configuration (Fin n) 3}
  {t : Ticket} (hg : Cuts b)
include hg

theorem flat (ht : t.good) (pull : ∀ j, Generated Y (fun _ => True) (b j)) :
    #(univ.filter fun i => t.hit (Y i) = true) ≤ L (1+t.d) := by
  let S := univ.filter fun i => t.hit (Y i) = true
  have hs (i : Fin n) : ∃ v : Fin t.d → ℤ, i ∈ S →
      ∀ j, t.den * Y i j = t.origin j + ∑ k, t.axis j k * v k := by
    by_cases hi : i ∈ S
    · obtain ⟨v,_,hv⟩ := List.any_eq_true.mp (mem_filter.mp hi).2
      exact ⟨v,fun _ => of_decide_eq_true hv⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose v hv using hs
  apply hg (of_decide_eq_true ht).2 S (fun k i => v i k)
  intro j
  obtain ⟨m,c,hm,a,ha⟩ := pull j
  have hd : t.den ≠ 0 := (of_decide_eq_true ht).1
  refine ⟨t.den*m,t.den*c+∑ l, a l*t.origin l,mul_ne_zero hd hm,
    fun k => ∑ l, a l*t.axis l k,fun i hi => ?_⟩
  simp only [mul_assoc,ha i trivial,mul_add,mul_sum,mul_left_comm t.den (a _) (Y i _),
    hv i hi, sum_add_distrib, sum_mul,add_assoc]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun l k => a l * (t.axis l k * v i k))]

theorem ticket (ht : t.good) (pull : ∀ j, Generated Y (fun _ => True) (b j)) :
    (∑ i, t.weight (Y i)) ≤ FourCover.price t := by
  have hw : (∑ i, t.weight (Y i)) =
      #(univ.filter fun i => t.hit (Y i) = true) * t.mul := by
    unfold Ticket.weight
    rw [← Finset.sum_filter]
    simp
  rw [hw,mul_comm,FourCover.price]
  apply Nat.mul_le_mul_left
  have r := hg.flat ht pull
  have h2 : t.d ≤ 2 := (of_decide_eq_true ht).2
  rcases (show t.d = 0 ∨ t.d = 1 ∨ t.d = 2 by omega) with hd|hd|hd
  · rw [hd] at r
    simpa [FourCover.cap,hd] using r.trans L_one.le
  · rw [hd] at r
    simpa [FourCover.cap,hd] using r.trans L_two.le
  · rw [hd] at r
    simpa [FourCover.cap,hd] using r.trans three_exact.le

theorem total (pull : ∀ j, Generated Y (fun _ => True) (b j))
    (ts : List Ticket) (ok : ts.all Ticket.good) :
    (∑ i, weight (Y i) ts) ≤ FourCover.prices ts := by
  induction ts with
  | nil => simp [weight,FourCover.prices]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨ht,hs⟩ := ok
    simp only [weight,FourCover.prices,List.map_cons,List.sum_cons,sum_add_distrib]
    exact Nat.add_le_add (hg.ticket ht pull) (ih hs)

theorem covered {sites : Sites} {ts : List Ticket} {m : ℕ} (ok : Cover.check sites ts m)
    (fit : Fits (fun i j => b j i) sites) : n*m ≤ FourCover.prices ts := by
  obtain ⟨Y,mem,gen⟩ := fit
  simp only [Cover.check,Bool.and_eq_true] at ok
  obtain ⟨good,hc⟩ := ok
  calc
    n*m = ∑ _i : Fin n, m := by simp
    _ ≤ ∑ i, weight (Y i) ts := Finset.sum_le_sum fun i _ =>
      of_decide_eq_true (List.all_eq_true.mp hc _ (mem i))
    _ ≤ FourCover.prices ts := hg.total (Y:=Y) gen ts good

assert_kernel_only flat
assert_kernel_only ticket
assert_kernel_only total
assert_kernel_only covered
end Cuts

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private def certs : List (ℕ × List Ticket) := [
  (1,[
  ⟨0,1,1,![1,0,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,3],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,-1,0],![![1],![1],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,0,0],![![0],![0],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,1,3],![![1],![0],![-1]],[![0],![1],![2],![3]]⟩]),
  (3,[
  ⟨0,1,1,![0,0,1],![![],![],![]],[![]]⟩,
  ⟨0,2,1,![1,0,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,2,1,![1,1,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![3,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,-1,0],![![0],![1],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,2,![0,0,0],![![2],![1],![1]],[![0],![2],![4]]⟩,
  ⟨1,1,1,![0,1,2],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,2,![0,2,4],![![2],![0],![-1]],[![0],![2],![4]]⟩,
  ⟨2,2,-1,![0,1,0],![![0,1],![1,1],![2,1]],[![0,0],![-1,0],![0,-1],![1,-2],![0,-2],![1,-3],![2,-4],![1,-4]]⟩]),
  (1,[
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,2],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![1],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,2],![![1],![-1],![0]],[![0],![1],![2]]⟩]),
  (1,[
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,2,1],![![],![],![]],[![]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,1],![0,0]],[![0,0],![1,0],![0,1],![-1,2],![2,0],![1,1],![0,2],![-1,3],![-2,4],![1,2],![0,3],![-1,4],![0,4]]⟩]),
  (1,[
  ⟨0,1,1,![0,0,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,2,0],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![1,0,0],![![1],![1],![2]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![2,0,0],![![0],![1],![1]],[![0],![1],![2]]⟩]),
  (1,[
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,2,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![1],![0]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![0],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![2,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩]),
  (1,[
  ⟨1,1,1,![0,0,0],![![1],![1],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,1],![![1],![0],![2]],[![0],![1],![2]]⟩,
  ⟨1,1,2,![4,2,4],![![0],![2],![-1]],[![0],![2],![4]]⟩]),
  (6,[
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,2],![![1],![0],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,0],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,1,2],![![1],![0],![-1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,0],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,2],![![0],![1],![-1]],[![0],![1],![2]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,0],![0,1],![1,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![0,0],![1,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩,
  ⟨2,2,-1,![0,0,-3],![![0,1],![1,0],![-1,-1]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![0,-3]]⟩]),
  (1,[
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,0],![0,1]],[![0,0],![1,0],![0,1],![2,0],![1,1],![0,2],![-1,3],![3,0]]⟩]),
  (2,[
  ⟨0,2,1,![0,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![-4,0],![0,-1],![-1,-1],![-2,-1],![-3,-1],![0,-2],![-1,-2],![-2,-2],![0,-3],![-1,-3],![0,-4]]⟩]),
  (1,[
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,1],![0,0]],[![0,0],![1,0],![0,1],![-1,2],![2,0],![1,1],![0,2],![-1,3],![-2,4],![3,0],![2,1],![1,2],![4,0]]⟩]),
  (1,[
  ⟨0,1,1,![0,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2],![3]]⟩,
  ⟨2,1,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![-2,-2],![0,-3],![-1,-3],![0,-4],![-1,-4],![0,-5],![0,-6]]⟩])]


private def valid (p : Sites × (ℕ × List Ticket)) : Bool :=
  check p.1 p.2.2 p.2.1 && decide (FourCover.prices p.2.2 < 22*p.2.1 ∧
      (FourCover.prices p.2.2 < 21*p.2.1 ∨ p.1 = model7))

private theorem verified : (models.zip certs).all valid = true := by decide +kernel

theorem cover {b : Fin 3 → Row (Fin n)} (hg : Cuts b) (big : 21 ≤ n)
    (hc : Covered (fun i j => b j i)) : n = 21 ∧ Fits (fun i j => b j i) model7 := by
  obtain ⟨sites,mem,fit⟩ := hc
  have eq : (models.zip certs).map Prod.fst = models := by rfl
  rw [← eq] at mem
  obtain ⟨⟨P,m,ts⟩,hp,rfl⟩ := List.mem_map.mp mem
  have ok := List.all_eq_true.mp verified _ hp
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have lim := hg.covered ok.1 fit
  have hi : n < 22 := by
    by_contra! bad
    exact (lt_of_le_of_lt lim ok.2.1).not_ge (Nat.mul_le_mul_right m bad)
  refine ⟨by omega,?_⟩
  rcases ok.2.2 with lt|rfl
  · exact ((lim.trans_lt lt).not_ge (Nat.mul_le_mul_right m big)).elim
  · exact fit

assert_kernel_only cover
end Zakharov.Transport.Four
