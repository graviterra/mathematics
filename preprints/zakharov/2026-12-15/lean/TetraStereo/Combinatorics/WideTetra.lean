import TetraStereo.Combinatorics.GeoFaceBound
import TetraStereo.Combinatorics.GeoPlaneSmallTwo

/-!
# From integral simplex coordinates to the checked chart

The twenty populations are calculated from the labels. Their sum and
the individual upper bounds are consequences, not chart hypotheses.
-/
namespace Zakharov.Family
open Finset Face
open scoped Classical
variable {n : ℕ} {f : Family 5 n}

abbrev Site := Fin 4 → Fin 4

def vertex (i : Fin 4) : Site := fun j => if j = i then 3 else 0
def center (i : Fin 4) : Site := fun j => if j = i then 0 else 1
def along (i j : Fin 4) : Site := fun k => if k = i then 2 else if k = j then 1 else 0

private theorem one_site (q : Site) (h : ∑ j, (q j).val = 3) :
    ∑ i, ((if q = vertex i then 1 else 0) + (if q = center i then 1 else 0) +
      ∑ j, if i = j then 0 else if q = along i j then 1 else 0) = (1:ℕ) := by
  have ex : ∀ a b c d : Fin 4, a.val + (b.val + (c.val + d.val)) = 3 →
      let q : Site := ![a,b,c,d]
      ∑ i, ((if q = vertex i then 1 else 0) + (if q = center i then 1 else 0) +
        ∑ j, if i = j then 0 else if q = along i j then 1 else 0) = (1:ℕ) := by
    set_option maxRecDepth 8000 in
    set_option maxHeartbeats 800000 in
      decide +kernel
  have eq : ![q 0,q 1,q 2,q 3] = q := by funext i; fin_cases i <;> rfl
  have hh := ex (q 0) (q 1) (q 2) (q 3) (by simpa [Fin.sum_univ_succ] using h)
  dsimp only at hh
  rwa [eq] at hh

structure Tetra (B : Base f 3) where
  c : Fin n → Site
  total : ∀ i, ∑ j, (c i j).val = 3
  forward : ∀ j, Generated (fun i l => B.b l i) (fun _ => True) (fun i => ((c i j).val:ℤ))
  back : ∀ i j, c i = c j → ∀ l, B.b l i = B.b l j

namespace Tetra
variable {B : Base f 3} (P : Tetra B)

def labels (q : Site) : Finset (Fin n) := univ.filter fun i => P.c i = q

theorem cap (q : Site) : #(P.labels q) ≤ 4 := by
  by_cases h : (P.labels q).Nonempty
  · obtain ⟨i,hi⟩ := h
    rw [← L_two]
    apply recurs_le stable_two
    exact B.fiber (P.labels q) (fun l => B.b l i)
      fun j hj => P.back j i ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
  · simp [not_nonempty_iff_eq_empty.mp h]

def weight (q : Site) : Fin 5 := ⟨_,Nat.lt_succ_of_le (P.cap q)⟩

def counts : Face.Chart where
  v i := P.weight (vertex i)
  x i j := P.weight (along i j)
  o i := P.weight (center i)

theorem reassemble : P.counts.size = n := by
  have w (q) : (P.weight q).val = ∑ t, if P.c t = q then 1 else (0:ℕ) := by
    simp [weight,labels,sum_boole]
  unfold Face.Chart.size
  simp only [counts,w]
  have edge (i) : (∑ j, if i = j then 0 else ∑ t, if P.c t = along i j then 1 else (0:ℕ)) =
      ∑ t, ∑ j, if i = j then 0 else if P.c t = along i j then 1 else (0:ℕ) := by
    rw [sum_comm (s:=univ) (t:=univ) (f := fun t j =>
      if i = j then 0 else if P.c t = along i j then 1 else (0:ℕ))]
    apply sum_congr rfl
    intro j _
    by_cases he : i = j <;> simp [he]
  simp only [edge,← sum_add_distrib]
  rw [sum_comm]
  simpa using sum_congr (s₁:=univ) rfl (fun t _ => one_site (P.c t) (P.total t))

theorem bound (ok : P.counts.Valid) : n ≤ 42 :=
  P.reassemble ▸ Face.Chart.bound ok

assert_kernel_only cap
assert_kernel_only reassemble
assert_kernel_only bound
end Tetra
end Zakharov.Family
