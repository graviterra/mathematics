import TetraStereo.Combinatorics.GeoActualFilterData

/-!
# Filtering the twelve lift models by rational covers

The model lists below use zero-based identifiers. In one-based
numbering the possible models at 19 are 2, 3, 8, 9, 10, 11 and 12.
At 20 the only possible choices are 3, 8 and 10.
-/
namespace Zakharov.Family
open Finset Face Ten

namespace ModelFilter
open Cover

def allowed (m : ℕ) : List Sites :=
  if m = 19 then [model1,model2,model7,model8,model9,model10,model11]
  else if m = 20 then [model2,model7,model9]
  else []

private def accepted (p : Sites × (ℕ × List Ticket)) :=
  let k := p.2.1
  let ts := p.2.2
  Cover.check p.1 ts k &&
    (decide (FourCover.prices ts < 19*k) || decide (p.1 ∈ allowed 19)) &&
    (decide (FourCover.prices ts < 20*k) || decide (p.1 ∈ allowed 20))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (models.zip certificates).all accepted = true := by
  decide +kernel

variable {m : ℕ} {Y : Configuration (Fin m) 3}

private theorem bound (h : CutRules Y) (ts : List Ticket) (ok : ts.all Ticket.good) :
    ∑ i, weight (Y i) ts ≤ FourCover.prices ts := by
  induction ts with
  | nil => simp [weight,FourCover.prices]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have ht : (∑ i, t.weight (Y i)) ≤ FourCover.price t := by
      have eq : (∑ i, t.weight (Y i)) =
          #(univ.filter fun i => t.hit (Y i) = true) * t.mul := by
        unfold Ticket.weight
        rw [← Finset.sum_filter]
        simp
      rw [eq,mul_comm,FourCover.price]
      exact Nat.mul_le_mul_left _ (h.1 t ok.1)
    simp only [weight,FourCover.prices,List.map_cons,List.sum_cons,sum_add_distrib]
    exact Nat.add_le_add ht (ih ok.2)

theorem possible {sites : Sites} (hs : sites ∈ models) (hy : ∀ i, Y i ∈ sites)
    (rules : CutRules Y) (lo : 19 ≤ m) (hi : m ≤ 20) :
    sites ∈ allowed m := by
  have eq : (models.zip certificates).map Prod.fst = models := by rfl
  rw [← eq] at hs
  obtain ⟨⟨s,k,ts⟩,mem,rfl⟩ := List.mem_map.mp hs
  have ok := List.all_eq_true.mp checked _ mem
  simp only [accepted,Cover.check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hg,hc⟩,a⟩,b⟩ := ok
  have cost : m*k ≤ FourCover.prices ts := by
    calc
      m*k = ∑ _i : Fin m, k := by simp
      _ ≤ ∑ i, weight (Y i) ts := Finset.sum_le_sum fun i _ =>
        of_decide_eq_true (List.all_eq_true.mp hc _ (hy i))
      _ ≤ FourCover.prices ts := bound rules ts hg
  rcases (show m = 19 ∨ m = 20 by omega) with rfl|rfl
  · exact a.resolve_left cost.not_gt
  · exact b.resolve_left cost.not_gt

assert_kernel_only possible
end ModelFilter

def Filtered (t : Face.Facet) :=
  t.Bounded ∧ ∃ m : ℕ, 19 ≤ m ∧ m ≤ 20 ∧ t.mass = m ∧
    ∃ sites ∈ ModelFilter.allowed m, ∃ Y : Configuration (Fin m) 3, (∀ i, Y i ∈ sites) ∧
    CutRules Y ∧ ∃ Z : Fin m → Site, ∃ a b c d, Distinct a b c d ∧
      (∀ i, ∑ j, (Z i j).val = 3) ∧ (∀ i, Z i d = 0) ∧
      (∀ j, Generated Y (fun _ => True) (fun i => tetraCoord Z i j)) ∧
      Full ![fun i => tetraCoord Z i a, fun i => tetraCoord Z i b] ∧ t = table Z a b c d

theorem Shadow.filtered {t : Face.Facet} (h : Shadow t) : Filtered t := by
  obtain ⟨ht,m,lo,hi,eq,s,hs,Y,mem,rules,proj⟩ := h
  exact ⟨ht,m,lo,hi,eq,s,ModelFilter.possible hs mem rules lo hi,Y,mem,rules,proj⟩

theorem Shadow.listed_of_filtered {t : Face.Facet} (h : Shadow t)
    (tables : ∀ r, Filtered r → r.Listed) : t.Listed :=
  tables t h.filtered

assert_kernel_only Shadow.filtered
assert_kernel_only Shadow.listed_of_filtered
end Zakharov.Family
