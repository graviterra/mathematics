import TetraStereo.Combinatorics.GeoFlatCover

/-!
# Rational flat covers for the four-dimensional problem

We check the same incidences as in GeoCovers. A free rank-three base
leaves one complementary coordinate. Point, line and plane tickets now
cost two, four and nine labels.
-/
namespace Zakharov.FourCover
open Family Ten Finset Cover
open scoped Classical

def cap (t : Ticket) := if t.d = 0 then 2 else if t.d = 1 then 4 else 9
def price (t : Ticket) := t.mul * cap t
def prices (ts : List Ticket) := (ts.map price).sum

variable {n : ℕ} {f : Family 4 n} {B : Base f 3} {Y : Configuration (Fin n) 3}
  {t : Ticket} {h : ℕ}
def Pulls (B : Base f 3) (Y : Configuration (Fin n) 3) :=
  ∀ j, Generated Y (fun _ => True) (B.b j)

theorem flat (ht : t.good) (p : Pulls B Y) :
    Recurs (1+t.d) #(univ.filter fun i => t.hit (Y i) = true) := by
  let S := univ.filter fun i => t.hit (Y i) = true
  have hs (i : Fin n) : ∃ v : Fin t.d → ℤ, i ∈ S →
      ∀ j, t.den * Y i j = t.origin j + ∑ k, t.axis j k * v k := by
    by_cases hi : i ∈ S
    · obtain ⟨v,_,hv⟩ := List.any_eq_true.mp (mem_filter.mp hi).2
      exact ⟨v,fun _ => of_decide_eq_true hv⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose v hv using hs
  apply B.flat S (fun k i => v i k)
  intro j
  obtain ⟨m,c,hm,a,ha⟩ := p j
  have hd : t.den ≠ 0 := (of_decide_eq_true ht).1
  refine ⟨t.den*m,t.den*c+∑ l, a l*t.origin l,mul_ne_zero hd hm,
    fun k => ∑ l, a l*t.axis l k,fun i hi => ?_⟩
  simp only [mul_assoc,ha i trivial,mul_add,mul_sum,mul_left_comm t.den (a _) (Y i _),
    hv i hi, sum_add_distrib, sum_mul,add_assoc]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun l k => a l * (t.axis l k * v i k))]

theorem ticket_bound (ht : t.good) (p : Pulls B Y) (three : L 3 ≤ 9) :
    (∑ i, t.weight (Y i)) ≤ price t := by
  have hw : (∑ i, t.weight (Y i)) =
      #(univ.filter fun i => t.hit (Y i) = true) * t.mul := by
    unfold Ticket.weight
    rw [← Finset.sum_filter]
    simp
  rw [hw,mul_comm,price]
  apply Nat.mul_le_mul_left
  have r := flat ht p
  have h2 : t.d ≤ 2 := (of_decide_eq_true ht).2
  rcases (show t.d = 0 ∨ t.d = 1 ∨ t.d = 2 by omega) with hd|hd|hd
  · simpa [cap,hd,L_one] using recurs_le stable_one (by rwa [hd] at r)
  · simpa [cap,hd,L_two] using recurs_le stable_two (by rwa [hd] at r)
  · simpa [cap,hd] using (recurs_le stable_three (by rwa [hd] at r)).trans three

theorem total (p : Pulls B Y) (three : L 3 ≤ 9)
    (ts : List Ticket) (ok : ts.all Ticket.good) :
    (∑ i, weight (Y i) ts) ≤ prices ts := by
  induction ts with
  | nil => simp [weight,prices]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨ht,hs⟩ := ok
    simp only [weight,prices,List.map_cons,List.sum_cons,sum_add_distrib]
    exact Nat.add_le_add (ticket_bound ht p three) (ih hs)

theorem bound {sites : Sites} {ts : List Ticket} {m : ℕ} (ok : check sites ts m)
    (fit : Fits (fun i j => B.b j i) sites) (three : L 3 ≤ 9) :
    n*m ≤ prices ts := by
  obtain ⟨Y,mem,gen⟩ := fit
  simp only [Cover.check,Bool.and_eq_true] at ok
  obtain ⟨hg,hc⟩ := ok
  calc
    n*m = ∑ _i : Fin n, m := by simp
    _ ≤ ∑ i, weight (Y i) ts := Finset.sum_le_sum fun i _ =>
      of_decide_eq_true (List.all_eq_true.mp hc _ (mem i))
    _ ≤ prices ts := total (B:=B) (Y:=Y) gen three ts hg

assert_kernel_only flat
assert_kernel_only ticket_bound
assert_kernel_only total
assert_kernel_only bound

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private def rows0 : List Ticket := [
  ⟨0,1,1,![1,0,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,3],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,-1,0],![![1],![1],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,0,0],![![0],![0],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![0,1,3],![![1],![0],![-1]],[![0],![1],![2],![3]]⟩]

private theorem checked0 : check model0 rows0 1 = true := by
  decide +kernel

theorem small0 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model0) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked0 fit three
  simp [prices,rows0,price,cap] at q

assert_kernel_only small0

private def rows1 : List Ticket := [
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
  ⟨2,2,-1,![0,1,0],![![0,1],![1,1],![2,1]],[![0,0],![-1,0],![0,-1],![1,-2],![0,-2],![1,-3],![2,-4],![1,-4]]⟩]

private theorem checked1 : check model1 rows1 3 = true := by
  decide +kernel

theorem small1 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model1) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked1 fit three
  simp [prices,rows1,price,cap] at q

assert_kernel_only small1

private def rows2 : List Ticket := [
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,2],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![1],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![0],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,2],![![1],![-1],![0]],[![0],![1],![2]]⟩]

private theorem checked2 : check model2 rows2 1 = true := by
  decide +kernel

theorem small2 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model2) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked2 fit three
  simp [prices,rows2,price,cap] at q

assert_kernel_only small2

private def rows3 : List Ticket := [
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,2,1],![![],![],![]],[![]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,1],![0,0]],[![0,0],![1,0],![0,1],![-1,2],![2,0],![1,1],![0,2],![-1,3],![-2,4],![1,2],![0,3],![-1,4],![0,4]]⟩]

private theorem checked3 : check model3 rows3 1 = true := by
  decide +kernel

theorem small3 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model3) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked3 fit three
  simp [prices,rows3,price,cap] at q

assert_kernel_only small3

private def rows4 : List Ticket := [
  ⟨0,1,1,![0,0,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,2,0],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![1,0,0],![![1],![1],![2]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![2,0,0],![![0],![1],![1]],[![0],![1],![2]]⟩]

private theorem checked4 : check model4 rows4 1 = true := by
  decide +kernel

theorem small4 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model4) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked4 fit three
  simp [prices,rows4,price,cap] at q

assert_kernel_only small4

private def rows5 : List Ticket := [
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,2,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,0],![![1],![1],![0]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![0],![1]],[![0],![1],![2],![3]]⟩,
  ⟨1,1,1,![2,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩]

private theorem checked5 : check model5 rows5 1 = true := by
  decide +kernel

theorem small5 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model5) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked5 fit three
  simp [prices,rows5,price,cap] at q

assert_kernel_only small5

private def rows6 : List Ticket := [
  ⟨1,1,1,![0,0,0],![![1],![1],![1]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![1,0,1],![![1],![0],![2]],[![0],![1],![2]]⟩,
  ⟨1,1,2,![4,2,4],![![0],![2],![-1]],[![0],![2],![4]]⟩]

private theorem checked6 : check model6 rows6 1 = true := by
  decide +kernel

theorem small6 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model6) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked6 fit three
  simp [prices,rows6,price,cap] at q

assert_kernel_only small6

private def rows8 : List Ticket := [
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,0],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![1,0,0],![![0],![1],![0]],[![0],![1],![2],![3]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,0],![0,1]],[![0,0],![1,0],![0,1],![2,0],![1,1],![0,2],![-1,3],![3,0]]⟩]

private theorem checked8 : check model8 rows8 1 = true := by
  decide +kernel

theorem small8 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model8) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked8 fit three
  simp [prices,rows8,price,cap] at q

assert_kernel_only small8

private def rows9 : List Ticket := [
  ⟨0,2,1,![0,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![0],![1],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2]]⟩,
  ⟨1,1,1,![0,2,1],![![1],![-1],![0]],[![0],![1],![2]]⟩,
  ⟨2,2,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![-4,0],![0,-1],![-1,-1],![-2,-1],![-3,-1],![0,-2],![-1,-2],![-2,-2],![0,-3],![-1,-3],![0,-4]]⟩]

private theorem checked9 : check model9 rows9 2 = true := by
  decide +kernel

theorem small9 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model9) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked9 fit three
  simp [prices,rows9,price,cap] at q

assert_kernel_only small9

private def rows10 : List Ticket := [
  ⟨0,1,1,![1,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,0,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![2,1,1],![![],![],![]],[![]]⟩,
  ⟨2,1,1,![0,0,0],![![1,1],![0,1],![0,0]],[![0,0],![1,0],![0,1],![-1,2],![2,0],![1,1],![0,2],![-1,3],![-2,4],![3,0],![2,1],![1,2],![4,0]]⟩]

private theorem checked10 : check model10 rows10 1 = true := by
  decide +kernel

theorem small10 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model10) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked10 fit three
  simp [prices,rows10,price,cap] at q

assert_kernel_only small10

private def rows11 : List Ticket := [
  ⟨0,1,1,![0,0,2],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![0,1,1],![![],![],![]],[![]]⟩,
  ⟨0,1,1,![1,1,1],![![],![],![]],[![]]⟩,
  ⟨1,1,1,![0,0,1],![![1],![0],![0]],[![0],![1],![2],![3]]⟩,
  ⟨2,1,-1,![0,0,0],![![0,1],![1,0],![0,0]],[![0,0],![-1,0],![-2,0],![-3,0],![0,-1],![-1,-1],![-2,-1],![0,-2],![-1,-2],![-2,-2],![0,-3],![-1,-3],![0,-4],![-1,-4],![0,-5],![0,-6]]⟩]

private theorem checked11 : check model11 rows11 1 = true := by
  decide +kernel

theorem small11 {G : Family 4 21} (Q : Base G 3)
    (fit : Fits (fun i j => Q.b j i) model11) (three : L 3 ≤ 9) : False := by
  have q := bound (B:=Q) checked11 fit three
  simp [prices,rows11,price,cap] at q

assert_kernel_only small11

theorem tetra_only {G : Family 4 21} (Q : Base G 3) (three : L 3 ≤ 9)
    (hc : Covered (fun i j => Q.b j i)) : Fits (fun i j => Q.b j i) model7 := by
  obtain ⟨P,mem,fit⟩ := hc
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (small0 Q fit three)
  · exact False.elim (small1 Q fit three)
  · exact False.elim (small2 Q fit three)
  · exact False.elim (small3 Q fit three)
  · exact False.elim (small4 Q fit three)
  · exact False.elim (small5 Q fit three)
  · exact False.elim (small6 Q fit three)
  · exact fit
  · exact False.elim (small8 Q fit three)
  · exact False.elim (small9 Q fit three)
  · exact False.elim (small10 Q fit three)
  · exact False.elim (small11 Q fit three)

assert_kernel_only tetra_only
end Zakharov.FourCover
