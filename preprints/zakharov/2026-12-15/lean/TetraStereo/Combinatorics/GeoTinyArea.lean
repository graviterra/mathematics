import TetraStereo.Combinatorics.GeoColumnDet

/-!
# Sharp horizontal determinant and site bounds

The four compact charts have at most sixteen integral sites and
absolute two-by-two minors at most eighteen. The same chart realizes
both maxima. The enumeration uses the existing compact bounding box.
-/
namespace Zakharov.Slice
open Family Finset

namespace TinyArea

def grid : List (ℤ × ℤ) := (List.range 7).flatMap fun (i : ℕ) =>
  (List.range 7).map fun (j : ℕ) => ((i:ℤ)-2,(j:ℤ)-2)

def sites (k : Kind) := grid.filter (fun p => decide (accept k p.1 p.2))

theorem mem {k : Kind} (ne : k ≠ .strip) {x y : ℤ} (h : accept k x y) :
    (x,y) ∈ sites k := by
  have box := compact_box k ne h
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨(x+2).toNat,List.mem_range.mpr (show (x+2).toNat < 7 by omega),
    List.mem_map.mpr ⟨(y+2).toNat,List.mem_range.mpr (show (y+2).toNat < 7 by omega),?_⟩⟩,decide_eq_true h⟩
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

def det (p q r : ℤ × ℤ) :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

def check (k : Kind) :=
  let l := sites k
  decide (l.length ≤ 16) &&
    l.all fun p => l.all fun q => l.all fun r =>
      decide (-18 ≤ det p q r ∧ det p q r ≤ 18)

set_option maxHeartbeats 4000000 in
theorem checked (k : Kind) (ne : k ≠ .strip) : check k = true := by
  cases k with
  | strip => contradiction
  | triangle => decide +kernel
  | compact t ht =>
    rcases ht with rfl|rfl|rfl <;> decide +kernel

end TinyArea

variable {n : ℕ} {b : Fin 3 → Row (Fin n)}

theorem tiny_minor (k : Kind) (ne : k ≠ .strip)
    (inside : ∀ i, accept k (b 0 i) (b 1 i)) (o i j : Fin n) :
    |minor b o i j| ≤ 18 := by
  have h := (Bool.and_eq_true _ _).mp (TinyArea.checked k ne)
  have a := List.all_eq_true.mp h.2 _ (TinyArea.mem ne (inside o))
  have c := List.all_eq_true.mp a _ (TinyArea.mem ne (inside i))
  exact abs_le.mpr (of_decide_eq_true (List.all_eq_true.mp c _ (TinyArea.mem ne (inside j))))

theorem tiny_card (k : Kind) (ne : k ≠ .strip)
    (inside : ∀ i, accept k (b 0 i) (b 1 i)) :
    #((univ : Finset (Fin n)).image (fun i => (b 0 i,b 1 i))) ≤ 16 := by
  have h := (Bool.and_eq_true _ _).mp (TinyArea.checked k ne)
  have size : (TinyArea.sites k).length ≤ 16 := of_decide_eq_true h.1
  refine le_trans (card_le_card ?_) ((List.toFinset_card_le (TinyArea.sites k)).trans size)
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact List.mem_toFinset.mpr (TinyArea.mem ne (inside i))

/-- The sharp diameter is attained by the two axial vertices of the triangle. -/
theorem tiny_diameter8 (k : Kind) (ne : k ≠ .strip)
    (inside : ∀ i, accept k (b 0 i) (b 1 i)) (i j : Fin n) :
    |b 0 i - b 0 j| + |b 1 i - b 1 j| ≤ 8 := by
  have p := inside i
  have q := inside j
  rw [abs_eq_max_neg,abs_eq_max_neg]
  cases k with
  | strip => contradiction
  | triangle => simp only [accept] at p q; omega
  | compact t ht =>
    rcases ht with rfl|rfl|rfl <;> norm_num [accept,shape] at p q <;> omega

theorem tiny_diameter (k : Kind) (ne : k ≠ .strip)
    (inside : ∀ i, accept k (b 0 i) (b 1 i)) (i j : Fin n) :
    |b 0 i - b 0 j| + |b 1 i - b 1 j| ≤ 9 :=
  (tiny_diameter8 k ne inside i j).trans (by decide)

assert_kernel_only tiny_diameter8
assert_kernel_only tiny_diameter
assert_kernel_only tiny_minor
assert_kernel_only tiny_card
end Zakharov.Slice
