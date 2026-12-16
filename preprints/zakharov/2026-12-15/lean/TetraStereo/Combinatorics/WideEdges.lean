import TetraStereo.Combinatorics.GeoPlaneFrame

/-!
# Which edges of the doubled triangle matter?

A mixed comparison on a side missing its midpoint must project to one
endpoint. With at least two midpoints occupied, another side catches it.
-/
namespace Zakharov.Family.Plane
open Finset
variable {n : ℕ} {x y : Row (Fin n)} {w : Comparison (Fin n)}

def Mid (x y : Row (Fin n)) (p q : ℤ) := ∃ i, x i = p ∧ y i = q
def Rich (x y : Row (Fin n)) :=
  (Mid x y 1 0 ∨ Mid x y 0 1) ∧ (Mid x y 1 0 ∨ Mid x y 1 1) ∧
    (Mid x y 0 1 ∨ Mid x y 1 1)

theorem Form.agrees {r : Row (Fin n)} (h : Form x y r) (hx : w.agrees x) (hy : w.agrees y) :
    w.agrees r := by
  obtain ⟨a,b,c,h⟩ := h
  exact (((hx.scale a).plus (hy.scale b)).plus (w.constant c)).congr fun i => (h _).symm

private theorem min_one (h : w.agrees x) (hp : ∀ i, 0 ≤ x i)
    (h0 : ¬∀ j, x (w.left j) = 0) : (w.len : ℤ) ≤ ∑ j, x (w.left j) := by
  push_neg at h0
  obtain ⟨j,hj⟩ := h0
  obtain ⟨z,hz⟩ := h.integral
  have pos : 0 < ∑ j, x (w.left j) := sum_pos' (fun _ _ => hp _)
    ⟨j,mem_univ _, lt_of_le_of_ne (hp _) hj.symm⟩
  rw [hz] at pos ⊢
  have h1 : 1 ≤ z := Int.add_one_le_of_lt
    (pos_of_mul_pos_right pos (Int.natCast_nonneg _))
  simpa using mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg w.len)

theorem edge (h : Triangle x y) (hx : w.agrees x) (hy : w.agrees y) :
    (∀ i, y (w.left i) = 0) ∨ (∀ i, x (w.left i) = 0) ∨
    (∀ i, x (w.left i) + y (w.left i) = 2) := by
  by_cases ha : ∀ i, y (w.left i) = 0
  · exact Or.inl ha
  by_cases hb : ∀ i, x (w.left i) = 0
  · exact Or.inr (Or.inl hb)
  right; right
  by_contra! hn
  obtain ⟨i,hi⟩ := hn
  have e : ∑ i, (x (w.left i) + y (w.left i)) < ∑ _ : Fin w.len, (2:ℤ) :=
    sum_lt_sum (fun i _ => (h.1 _).2.2)
      ⟨i,mem_univ _,lt_of_le_of_ne (h.1 _).2.2 hi⟩
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have := min_one hx (fun i => (h.1 i).1) hb
  have := min_one hy (fun i => (h.1 i).2.1) ha
  omega

private theorem endpoints (h : w.agrees x)
    (hm : ∀ i, x (w.left i) = 0 ∨ x (w.left i) = 2) :
    (∀ i, x (w.left i) = 0) ∨ (∀ i, x (w.left i) = 2) := by
  obtain ⟨j,_,_⟩ := w.mixed
  have he := Edel.two h _ _ hm
  rcases hm j with hj|hj
  · exact Or.inl fun i => (he i j).trans hj
  · exact Or.inr fun i => (he i j).trans hj

theorem full_edge (h : Triangle x y) (hm : Rich x y) (hx : w.agrees x) (hy : w.agrees y) :
    (Mid x y 1 0 ∧ ∀ i, y (w.left i) = 0) ∨
    (Mid x y 0 1 ∧ ∀ i, x (w.left i) = 0) ∨
    (Mid x y 1 1 ∧ ∀ i, x (w.left i) + y (w.left i) = 2) := by
  rcases edge h hx hy with a|b|c
  · by_cases ha : Mid x y 1 0
    · exact Or.inl ⟨ha,a⟩
    have miss (i) : x (w.left i) ≠ 1 := fun e => ha ⟨_,e,a i⟩
    rcases endpoints hx (fun i => by have := h.1 (w.left i); have := miss i; omega) with he|he
    · exact Or.inr (Or.inl ⟨hm.1.resolve_left ha,he⟩)
    · exact Or.inr (Or.inr ⟨hm.2.1.resolve_left ha,fun i => by rw [a i,he i]; decide⟩)
  · by_cases hb : Mid x y 0 1
    · exact Or.inr (Or.inl ⟨hb,b⟩)
    have miss (i) : y (w.left i) ≠ 1 := fun e => hb ⟨_,b i,e⟩
    rcases endpoints hy (fun i => by have := h.1 (w.left i); have := miss i; omega) with he|he
    · exact Or.inl ⟨hm.1.resolve_right hb,he⟩
    · exact Or.inr (Or.inr ⟨hm.2.2.resolve_left hb,fun i => by rw [b i,he i]; decide⟩)
  · by_cases hc : Mid x y 1 1
    · exact Or.inr (Or.inr ⟨hc,c⟩)
    have miss (i) : x (w.left i) ≠ 1 := fun e => hc ⟨_,e,by have := c i; omega⟩
    rcases endpoints hx (fun i => by have := h.1 (w.left i); have := miss i; omega) with he|he
    · exact Or.inr (Or.inl ⟨hm.2.2.resolve_right hc,he⟩)
    · exact Or.inl ⟨hm.2.1.resolve_right hc,fun i => by have := c i; have := he i; omega⟩

assert_kernel_only Form.agrees
assert_kernel_only edge
assert_kernel_only full_edge
end Zakharov.Family.Plane
