import TetraStereo.Combinatorics.GeoFlatCover
import TetraStereo.Combinatorics.FiveGrid

/-!
# Spatial covers for bounded projections at a single prime

Only the three flat estimates are needed to apply a weighted cover.
There is no assumption that the projected rows form the entire
space of global rows for a recurring family.
-/
namespace Zakharov.Last
open Finset Cover Ten
open scoped Classical

variable {n : ℕ}

def Flats (b : Fin 3 → Row (Fin n)) : Prop :=
  ∀ {r : ℕ}, r ≤ 2 → ∀ (S : Finset (Fin n)) (v : Fin r → Row (Fin n)),
    (∀ j, Generated (fun i k => v k i) (fun i => i ∈ S) (b j)) → S.card ≤ L (2+r)

namespace Flats
variable {b : Fin 3 → Row (Fin n)} {Y : Configuration (Fin n) 3}
  {t : Ticket} (hg : Flats b)
include hg

theorem flat (ht : t.good) (pull : ∀ j, Generated Y (fun _ => True) (b j)) :
    #(univ.filter fun i => t.hit (Y i) = true) ≤ L (2+t.d) := by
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
    (∑ i, t.weight (Y i)) ≤ t.cost (L 4) := by
  have hw : (∑ i, t.weight (Y i)) =
      #(univ.filter fun i => t.hit (Y i) = true) * t.mul := by
    unfold Ticket.weight
    rw [← Finset.sum_filter]
    simp
  rw [hw,mul_comm,Ticket.cost]
  apply Nat.mul_le_mul_left
  have r := hg.flat ht pull
  have h2 : t.d ≤ 2 := (of_decide_eq_true ht).2
  rcases (show t.d = 0 ∨ t.d = 1 ∨ t.d = 2 by omega) with hd|hd|hd
  · rw [hd] at r
    simpa [Ticket.cap,hd] using r.trans L_two.le
  · rw [hd] at r
    simpa [Ticket.cap,hd] using r.trans three_exact.le
  · rw [hd] at r
    simpa [Ticket.cap,hd] using r

theorem total (pull : ∀ j, Generated Y (fun _ => True) (b j))
    (ts : List Ticket) (ok : ts.all Ticket.good) :
    (∑ i, weight (Y i) ts) ≤ cost (L 4) ts := by
  induction ts with
  | nil => simp [weight,cost]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨ht,hs⟩ := ok
    simp only [weight,cost,List.map_cons,List.sum_cons,sum_add_distrib]
    exact Nat.add_le_add (hg.ticket ht pull) (ih hs)

theorem covered {sites : Sites} {ts : List Ticket} {m : ℕ} (ok : Cover.check sites ts m)
    (fit : Fits (fun i j => b j i) sites) : n*m ≤ cost (L 4) ts := by
  obtain ⟨Y,mem,gen⟩ := fit
  simp only [Cover.check,Bool.and_eq_true] at ok
  obtain ⟨good,hc⟩ := ok
  calc
    n*m = ∑ _i : Fin n, m := by simp
    _ ≤ ∑ i, weight (Y i) ts := Finset.sum_le_sum fun i _ =>
      of_decide_eq_true (List.all_eq_true.mp hc _ (mem i))
    _ ≤ cost (L 4) ts := hg.total (Y:=Y) gen ts good

assert_kernel_only flat
assert_kernel_only ticket
assert_kernel_only total
assert_kernel_only covered
end Flats
end Zakharov.Last
