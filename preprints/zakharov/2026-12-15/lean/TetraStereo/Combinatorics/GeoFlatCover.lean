import TetraStereo.Combinatorics.GeoSolid
import TetraStereo.Combinatorics.ThroughFour

/-!
# Weighted covers of finite charts in dimension five

Each ticket represents a point, line, or plane. Every hit supplies
integer parameters in an explicit rational parametrization. Counting
labels with multiplicity gives a bound even when the chart is not
injective. The weights are integers after clearing denominators.
-/
namespace Zakharov.Cover
open Family Ten Finset
open scoped Classical

structure Ticket where
  d : ℕ
  mul : ℕ
  den : ℤ
  origin : Point
  axis : Fin 3 → Fin d → ℤ
  samples : List (Fin d → ℤ)

def Ticket.hit (t : Ticket) (p : Point) : Bool :=
  t.samples.any fun v => decide (∀ j, t.den * p j = t.origin j + ∑ k, t.axis j k * v k)

def Ticket.cap (t : Ticket) (h : ℕ) :=
  if t.d = 0 then 4 else if t.d = 1 then 9 else h

def Ticket.good (t : Ticket) : Bool := decide (t.den ≠ 0 ∧ t.d ≤ 2)
def Ticket.cost (h : ℕ) (t : Ticket) := t.mul * t.cap h
def Ticket.weight (p : Point) (t : Ticket) := if t.hit p then t.mul else 0

def cost (h : ℕ) (ts : List Ticket) := (ts.map (Ticket.cost h)).sum
def weight (p : Point) (ts : List Ticket) := (ts.map (Ticket.weight p)).sum

def check (sites : Sites) (ts : List Ticket) (m : ℕ) : Bool :=
  ts.all Ticket.good && sites.all fun p => decide (m ≤ weight p ts)

variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {Y : Configuration (Fin n) 3}
  {t : Ticket} {h : ℕ}
def Pulls (B : Base f 3) (Y : Configuration (Fin n) 3) :=
  ∀ j, Generated Y (fun _ => True) (B.b j)

theorem flat (ht : t.good) (p : Pulls B Y) :
    Recurs (2+t.d) #(univ.filter fun i => t.hit (Y i) = true) := by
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

theorem ticket_bound (ht : t.good) (p : Pulls B Y) (three : L 3 ≤ 9) (four : L 4 ≤ h) :
    (∑ i, t.weight (Y i)) ≤ t.cost h := by
  have hw : (∑ i, t.weight (Y i)) =
      #(univ.filter fun i => t.hit (Y i) = true) * t.mul := by
    unfold Ticket.weight
    rw [← Finset.sum_filter]
    simp
  rw [hw,mul_comm,Ticket.cost]
  apply Nat.mul_le_mul_left
  have r := flat ht p
  have h2 : t.d ≤ 2 := (of_decide_eq_true ht).2
  rcases (show t.d = 0 ∨ t.d = 1 ∨ t.d = 2 by omega) with hd|hd|hd
  · simpa [Ticket.cap,hd,L_two] using recurs_le stable_two (by rwa [hd] at r)
  · simpa [Ticket.cap,hd] using (recurs_le stable_three (by rwa [hd] at r)).trans three
  · simpa [Ticket.cap,hd] using (recurs_le stable_four (by rwa [hd] at r)).trans four

theorem total (p : Pulls B Y) (three : L 3 ≤ 9) (four : L 4 ≤ h)
    (ts : List Ticket) (ok : ts.all Ticket.good) :
    (∑ i, weight (Y i) ts) ≤ cost h ts := by
  induction ts with
  | nil => simp [weight,cost]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨ht,hs⟩ := ok
    simp only [weight,cost,List.map_cons,List.sum_cons,sum_add_distrib]
    exact Nat.add_le_add (ticket_bound ht p three four) (ih hs)

theorem bound {sites : Sites} {ts : List Ticket} {m : ℕ} (ok : check sites ts m)
    (fit : Fits (fun i j => B.b j i) sites) (three : L 3 ≤ 9) (four : L 4 ≤ h) :
    n*m ≤ cost h ts := by
  obtain ⟨Y,mem,gen⟩ := fit
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨hg,hc⟩ := ok
  calc
    n*m = ∑ _i : Fin n, m := by simp
    _ ≤ ∑ i, weight (Y i) ts := Finset.sum_le_sum fun i _ =>
      of_decide_eq_true (List.all_eq_true.mp hc _ (mem i))
    _ ≤ cost h ts := total (B:=B) (Y:=Y) gen three four ts hg

assert_kernel_only flat
assert_kernel_only ticket_bound
assert_kernel_only total
assert_kernel_only bound
end Zakharov.Cover
