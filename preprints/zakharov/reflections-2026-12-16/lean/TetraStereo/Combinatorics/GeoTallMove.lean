import TetraStereo.Combinatorics.GeoTall
import TetraStereo.Combinatorics.GeoSliceMove

/-! # Unimodular alignment of a long segment in three dimensions -/
namespace Zakharov.Slice
open Family Finset Ten
open scoped Classical
variable {n : ℕ} {b : Fin 3 → Row (Fin n)}

theorem parity_pair (b : Fin 3 → Row (Fin n))
    (count : 8 < (univ.image (fun i l => b l i)).card) :
    ∃ i j : Fin n, (∃ l, b l j - b l i ≠ 0) ∧ ∀ l, 2 ∣ b l j - b l i := by
  have hc : (univ : Finset (Fin 3 → Fin 2)).card <
      (univ.image (fun i l => b l i)).card := by simpa [Fintype.card_fun] using count
  obtain ⟨s,hs,t,ht,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=@parity 3) hc
    (fun z _ => by simp)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  refine ⟨i,j,?_,fun l => ?_⟩
  · by_contra! h
    exact hne (funext fun l => (sub_eq_zero.mp (h l)).symm)
  · have h := congrArg Fin.val (congrFun he l)
    simp only [parity] at h
    omega

private theorem prim_zero {x y : ℤ} (hx : 2 ∣ x) (hy : 2 ∣ y) :
    ∃ a b c d m : ℤ, a*c+b*d = 1 ∧ x = m*c ∧ y = m*d ∧ 2 ∣ m := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · obtain ⟨a,b,c,d,m,hab,ex,ey,_⟩ := Plane.prim h hx hy
    have eq : a*x + b*y = m := by rw [ex,ey];linear_combination m * hab
    refine ⟨a,b,c,d,m,hab,ex,ey,?_⟩
    rw [← eq]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  · push_neg at h
    exact ⟨1,0,1,0,0,by decide,by simp [h.1],by simp [h.2],by decide⟩

private theorem axes_ok {a b c d A B C D : ℤ} (h : a*c+b*d = 1) (k : A*C+B*D = 1)
    (t : Point) :
    (Move.mk ![![-d,c,0],![-D*a,-D*b,C],![A*a,A*b,B]] t
      ![![-b,-c*B,c*C],![a,-d*B,d*C],![0,A,D]]).ok = true := by
  simp only [Move.ok,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;>
      first | ring1 | linear_combination h | linear_combination D*B*h + k | linear_combination -D*C*h | linear_combination -A*B*h | linear_combination A*C*h+k
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ] <;>
      first | ring1 | linear_combination h+c*a*k | linear_combination c*b*k | linear_combination d*a*k | linear_combination h+d*b*k | linear_combination k

theorem align {i j : Fin n} (ne : ∃ l, b l j - b l i ≠ 0)
    (even : ∀ l, 2 ∣ b l j - b l i) :
    ∃ M : Move, M.ok ∧ (∀ l, M.rows b l i = 0) ∧
    M.rows b 0 j = 0 ∧ M.rows b 1 j = 0 ∧ 2 ≤ M.rows b 2 j := by
  obtain ⟨a,b',c,d,m,ab,x,y,hm⟩ := prim_zero (even 0) (even 1)
  have nd : m ≠ 0 ∨ b 2 j - b 2 i ≠ 0 := by
    by_contra! h
    obtain ⟨l,hl⟩ := ne
    apply hl
    fin_cases l
    · exact x.trans (by simp [h.1])
    · exact y.trans (by simp [h.1])
    · exact h.2
  obtain ⟨A,B,C,D,r,AB,u,v,hr⟩ := Plane.prim nd hm (even 2)
  let mat : Fin 3 → Point := ![![-d,c,0],![-D*a,-D*b',C],![A*a,A*b',B]]
  let offset (l : Fin 3) := -(∑ k, mat l k * b k i)
  let M : Move := ⟨mat,offset,![![-b',-c*B,c*C],![a,-d*B,d*C],![0,A,D]]⟩
  refine ⟨M,axes_ok ab AB _,fun l => by simp [M,Move.rows,Move.apply,offset],?_⟩
  have diff (l : Fin 3) : M.rows b l j = ∑ k, mat l k * (b k j - b k i) := by
    simp only [M,Move.rows,Move.apply,offset,mul_sub,sum_sub_distrib]
    ring
  have h : a*(b 0 j - b 0 i) + b'*(b 1 j - b 1 i) = r*C := by
    rw [x,y,← u]
    linear_combination m * ab
  rw [diff,diff,diff]
  simp [mat,Fin.sum_univ_succ]
  refine ⟨?_,?_,?_⟩
  · linear_combination -d*x+c*y
  · linear_combination -D*h+C*v
  · apply le_of_le_of_eq hr
    linear_combination -A*h-B*v-r*AB

theorem tall_move (b : Fin 3 → Row (Fin n))
    (count : 8 < (univ.image (fun i l => b l i)).card) :
    ∃ M : Move, M.ok ∧ ∃ o t, (∀ l, M.rows b l o = 0) ∧
    M.rows b 0 t = 0 ∧ M.rows b 1 t = 0 ∧ 2 ≤ M.rows b 2 t := by
  obtain ⟨o,t,ne,even⟩ := parity_pair b count
  obtain ⟨M,ok,eq⟩ := align ne even
  exact ⟨M,ok,o,t,eq⟩

theorem Move.hollow (M : Move) (ok : M.ok) (h : HollowImage b) :
    HollowImage (M.rows b) := by
  intro θ pos tot s avg
  let c (l : Fin 3) := -(∑ k, M.v l k * M.t k)
  have eq (l i) : b l i = c l + ∑ k, M.v l k * M.rows b k i :=
    M.back ok l (fun k => b k i)
  apply h θ pos tot (fun l => c l + ∑ k, M.v l k * s k)
  intro l
  simp only [eq,Int.cast_add,Int.cast_sum,Int.cast_mul,mul_add,sum_add_distrib,← sum_mul,
    tot,one_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (θ _) (M.v l _ : ℝ),← mul_sum,avg]

theorem horizontal_full (h : Full b) : Full ![b 0,b 1] := by
  intro c w eq
  obtain ⟨hc,hw⟩ := h c ![w 0,w 1,0] (fun i => by
    simpa [Fin.sum_univ_succ] using eq i)
  exact ⟨hc,fun l => by fin_cases l; exact hw 0; exact hw 1⟩

theorem tall_section (h : Full b) (ho : HollowImage b)
    (count : 8 < (univ.image (fun i l => b l i)).card) :
    ∃ M : Move, M.ok ∧ Full ![M.rows b 0,M.rows b 1] ∧ HalfHollow ![M.rows b 0,M.rows b 1] ∧
    ∃ o t, (∀ l, M.rows b l o = 0) ∧
      M.rows b 0 t = 0 ∧ M.rows b 1 t = 0 ∧ 2 ≤ M.rows b 2 t := by
  obtain ⟨M,ok,o,t,orig,x,y,tall⟩ := tall_move b count
  exact ⟨M,ok,horizontal_full (M.full ok h),
    tall_hollow (M.hollow ok ho) (orig 0) (orig 1) x y (by rw [orig,zero_add]; exact tall),
    o,t,orig,x,y,tall⟩

assert_kernel_only Move.hollow
assert_kernel_only horizontal_full
assert_kernel_only tall_section

assert_kernel_only parity_pair
assert_kernel_only align
assert_kernel_only tall_move
end Zakharov.Slice
