import TetraStereo.Combinatorics.GeoThreeNinePlaneSide
import TetraStereo.Combinatorics.GeoThreeNinePlaneCounts

/-!
# Site sums for the doubled triangle

For every generated row, the sum of the two midpoint lifts on any
side equals the sum at its two endpoints.
-/
namespace Zakharov.Family.NinePlane
open Finset Plane
open scoped Classical
variable {n : ℕ} {x y z r : Row (Fin n)} {p : Fin 2 → Row (Fin n)}

noncomputable def siteSum (x y r : Row (Fin n)) (a b : ℤ) :=
  ∑ i ∈ univ.filter (fun i => x i = a ∧ y i = b), r i

theorem total (h : Triangle x y) (r : Row (Fin n)) :
    siteSum x y r 0 0 + siteSum x y r 2 0 + siteSum x y r 0 2 +
    siteSum x y r 1 1 + siteSum x y r 0 1 + siteSum x y r 1 0 = ∑ i, r i := by
  simp only [siteSum,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ht := h.1 i
  have he : (x i = 0 ∧ y i = 0) ∨ (x i = 2 ∧ y i = 0) ∨ (x i = 0 ∧ y i = 2) ∨
      (x i = 1 ∧ y i = 1) ∨ (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0) := by omega
  rcases he with h|h|h|h|h|h <;> norm_num [h.1,h.2]

private theorem corner {a b : ℤ} (hp : pop x y a b = 1) (r : Row (Fin n)) :
    ∃ i, x i = a ∧ y i = b ∧ siteSum x y r a b = r i := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hp
  obtain ⟨hx,hy⟩ := (mem_filter.mp (hi.symm ▸ mem_singleton_self i :
    i ∈ univ.filter (fun i => x i = a ∧ y i = b))).2
  exact ⟨i,hx,hy,by unfold siteSum; rw [hi,sum_singleton]⟩

private theorem middle {a b : ℤ} (hp : pop x y a b = 2) (r : Row (Fin n)) :
    ∃ i j, i ≠ j ∧ x i = a ∧ y i = b ∧ x j = a ∧ y j = b ∧
      siteSum x y r a b = r i + r j := by
  obtain ⟨i,j,hne,h⟩ := card_eq_two.mp hp
  have mem (k) (hk : k ∈ ({i,j} : Finset (Fin n))) : x k = a ∧ y k = b :=
    (mem_filter.mp (show k ∈ univ.filter (fun i => x i = a ∧ y i = b) by rw [h]; exact hk)).2
  obtain ⟨ix,iy⟩ := mem i (by simp)
  obtain ⟨jx,jy⟩ := mem j (by simp)
  exact ⟨i,j,hne,ix,iy,jx,jy,by unfold siteSum; rw [h]; simp [hne]⟩

private theorem generated_sum {i j a b : Fin n} {X : Configuration (Fin n) 3}
    (hr : Generated X (fun _ => True) r)
    (eq : ∀ l, X i l + X j l = X a l + X b l) : r i + r j = r a + r b := by
  obtain ⟨m,_,hm,v,hv⟩ := hr
  have h (l) := congrArg (fun t => v l * t) (eq l)
  have he := sum_congr (s₁:=univ) rfl (fun l _ => h l)
  simp only [mul_add,sum_add_distrib] at he
  apply mul_left_cancel₀ hm
  rw [mul_add,mul_add,hv i trivial,hv j trivial,hv a trivial,hv b trivial]
  linear_combination he

theorem edge_sum (fr : Frame (p 0) (p 1) x y)
    (h : UnitConfig (extend p z)) (hr : Generated (extend p z) (fun _ => True) r)
    {a b c d e f : ℤ} (ha : pop x y a b = 1) (hc : pop x y c d = 1) (he : pop x y e f = 2)
    (diff : a ≠ c ∨ b ≠ d) (hx : a+c=2*e) (hy : b+d=2*f) :
    siteSum x y r a b + siteSum x y r c d = siteSum x y r e f := by
  obtain ⟨i,ix,iy,si⟩ := corner ha r
  obtain ⟨j,jx,jy,sj⟩ := corner hc r
  obtain ⟨m,k,mk,mx,my,kx,ky,sm⟩ := middle he r
  have ne : i ≠ j := by
    intro h
    subst j
    omega
  have form (l : Fin 2) : Form x y (p l) := by
    fin_cases l
    · exact fr.xform
    · exact fr.yform
  rw [si,sj,sm]
  apply generated_sum hr
  apply side_height h ne mk
  · intro l
    obtain ⟨u,v,w,hw⟩ := form l
    rw [hw,hw,mx,my,kx,ky]
  · intro l
    obtain ⟨u,v,w,hw⟩ := form l
    rw [hw,hw,hw,ix,iy,jx,jy,mx,my]
    linear_combination u*hx + v*hy

theorem paired (fr : Frame (p 0) (p 1) x y)
    (h : UnitConfig (extend p z)) (hr : Generated (extend p z) (fun _ => True) r)
    (ht : Triangle x y) (hc : Counts x y) :
    ∑ i, r i = 3*(siteSum x y r 0 0 + siteSum x y r 2 0 + siteSum x y r 0 2) := by
  have AB := edge_sum fr h hr hc.A hc.B hc.AB (by decide) (by decide) (by decide)
  have AC := edge_sum fr h hr hc.A hc.C hc.AC (by decide) (by decide) (by decide)
  have BC := edge_sum fr h hr hc.B hc.C hc.BC (by decide) (by decide) (by decide)
  rw [← total ht r,← AB,← AC,← BC]
  ring

assert_kernel_only total
assert_kernel_only edge_sum
assert_kernel_only paired
end Zakharov.Family.NinePlane
