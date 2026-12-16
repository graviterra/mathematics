import TetraStereo.Combinatorics.ShortTransportChartTriangle

/-!
# Retaining the large side as a four-dimensional section

Keep both of the triangle coordinates, then restrict to a zero
level of the first one. The second coordinate varies on this side.
-/
namespace Zakharov.Transport.Side
open Last Family EmptySimplexPacking Finset

variable {p n d e : ℕ} [Fact p.Prime]

theorem finish (X : Fin n → Fin (d+e) → ZMod p) (b : Fin d → Fin n → ZMod p)
    (h : ∀ k, ∃ c : ZMod p, ∃ a : Fin (d+e) → ZMod p, ∀ i, b k i = c + ∑ j, a j * X i j)
    (hi : ∀ c : ZMod p, ∀ a : Fin d → ZMod p,
      (∀ i, c + ∑ k, a k * b k i = 0) → c = 0 ∧ ∀ k, a k = 0) :
    ∃ y : Fin e → Fin n → ZMod p, ∀ g : Fin p → Fin n,
      (∀ j, ∑ q, b j (g q) = 0) → (∀ j, ∑ q, y j (g q) = 0) → ∑ q, X (g q) = 0 := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨y,hy⟩ := many_fields X b h hi
  refine ⟨y,fun g hb hY => ?_⟩
  funext l
  obtain ⟨u,c,w,eq⟩ := hy (fun i => X i l)
    ⟨0,fun j => if j = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,eq,sum_add_distrib]
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun q j => w j * b j (g q))]
  simp [← mul_sum,hb,hY,nsmul_eq_mul]

theorem nonzero_two (hp : 2^1048576 < p) : (2 : ZMod p) ≠ 0 := by
  have h : 2 < p := lt_of_le_of_lt (by decide : 2 ≤ (2:ℕ)^2)
    ((small_cost_prime_bound (by decide : 2 ≤ 1048576)).trans_lt hp)
  intro he
  have e : ((2:ℕ) : ZMod p) = 0 := by simpa using he
  exact (Nat.not_dvd_of_pos_of_lt (by decide) h) ((ZMod.natCast_eq_zero_iff _ _).mp e)

theorem split (hp : 2^1048576 < p) {X : Fin n → Fin 5 → ZMod p} (hx : Hollow p X)
    {r s : Row (Fin n)} (hr : Short.affine X r) (hs : Short.affine X s)
    (ht : Plane.Triangle r s) :
    ∃ Y : Fin n → Fin 4 → ZMod p, (∀ i, Y i 0 = s i) ∧
      Hollow p (fun i => Fin.cons (α:=fun _ : Fin 5 => ZMod p) (r i : ZMod p) (Y i)) := by
  obtain ⟨i,ix,iy⟩ := ht.2.1
  obtain ⟨j,jx,jy⟩ := ht.2.2.1
  obtain ⟨k,kx,ky⟩ := ht.2.2.2
  let b : Fin 2 → Fin n → ZMod p := ![fun l => (r l : ZMod p),fun l => (s l : ZMod p)]
  have aff (t) : ∃ c : ZMod p, ∃ a : Fin (2+3) → ZMod p,
      ∀ l, b t l = c + ∑ v, a v * X l v := by
    fin_cases t
    · exact hr
    · exact hs
  have ind (c : ZMod p) (a : Fin 2 → ZMod p)
      (h : ∀ l, c + ∑ t, a t * b t l = 0) : c = 0 ∧ ∀ l, a l = 0 := by
    have hc : c = 0 := by simpa [b,Fin.sum_univ_two,ix,iy] using h i
    refine ⟨hc,fun l => ?_⟩
    fin_cases l
    · exact (mul_eq_zero.mp (show a 0 * 2 = 0 by
        simpa [b,Fin.sum_univ_two,jx,jy,hc] using h j)).resolve_right (nonzero_two hp)
    · exact (mul_eq_zero.mp (show a 1 * 2 = 0 by
        simpa [b,Fin.sum_univ_two,kx,ky,hc] using h k)).resolve_right (nonzero_two hp)
  obtain ⟨Z,back⟩ := finish (d:=2) (e:=3) X b aff ind
  refine ⟨fun i => Fin.cons (s i : ZMod p) (fun l => Z l i),fun _ => rfl,?_⟩
  intro g hz
  apply hx g
  apply back
  · intro l
    fin_cases l
    · simpa [sum_apply,b] using congrFun hz (0 : Fin 5)
    · simpa [sum_apply,b] using congrFun hz (0 : Fin 4).succ
  · intro l
    simpa [sum_apply] using congrFun hz l.succ.succ

theorem cut_face {r : Fin n → ℤ} {Y : Fin n → Fin 4 → ZMod p}
    (hx : Hollow p (fun i => Fin.cons (α:=fun _ : Fin 5 => ZMod p) (r i : ZMod p) (Y i)))
    (S : Finset (Fin n)) (e : Fin S.card ≃ ↥S) (hs : ∀ i ∈ S, r i = 0) :
    Hollow p (fun i => Y (e i).val) := by
  intro g hg i j
  apply e.injective
  apply Subtype.ext
  apply hx (fun q => (e (g q)).val) _ i j
  funext l
  cases l using Fin.cases with
  | zero => simp [sum_apply,hs _ (e _).property]
  | succ l => simpa [sum_apply] using congrFun hg l

assert_kernel_only finish
assert_kernel_only split
assert_kernel_only cut_face
end Zakharov.Transport.Side
