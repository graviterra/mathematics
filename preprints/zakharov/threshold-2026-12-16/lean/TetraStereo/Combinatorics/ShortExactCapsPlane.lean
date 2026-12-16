import TetraStereo.Combinatorics.ShortExactCapsTriangle

/-!
# Getting the common triangle from either kind of planar terminal image

The normalized triangle may come from the whole saturated row space
or from an integral two-dimensional quotient of its spatial image.
The original, bounded root controls reduction in both cases.
-/
namespace Zakharov.Transport
open Short Last Finset Family Family.Plane
open scoped Classical
variable {n p t m d : ℕ} [Fact p.Prime]

theorem chart_wide_prime {X : Fin n → Fin (d+1) → ZMod p}
    (hX : EmptySimplexPacking.Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A) (hp : Short.cost m t < p)
    (hf : ∀ i, Short.affine X (A.row i)) (many : 2 * weak p d < n)
    {b : Fin 2 → Row (Fin n)} (h : Full b)
    (hm : ∀ l, (fun i => (b l i : ℚ)) ∈ integralRows A) : Wide (b 0) (b 1) := by
  intro a c nz s u hv
  let r (i) := a*b 0 i + c*b 1 i
  let i : Fin n := ⟨0,by omega⟩
  have ex : ∃ j, r i ≠ r j := by
    by_contra! he
    have lo := (h (-(r i)) ![a,c] fun j => by
      rw [he j]
      simp only [r,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_cancel]).2
    exact nz.elim (fun hn => hn (lo 0)) (fun hn => hn (lo 1))
  obtain ⟨j,hj⟩ := ex
  have hr : (fun i => (r i : ℚ)) ∈ integralRows A := by
    simpa [r, Pi.smul_def, Pi.add_def] using (integralRows A).add_mem
      ((integralRows A).smul_mem (a:ℚ) (hm 0)) ((integralRows A).smul_mem (c:ℚ) (hm 1))
  refine many.not_ge (two_levels_prime hX ha hp hf hr hj ?_)
  intro l
  change ∀ l, r l = s ∨ r l = u at hv
  have := hv i
  have := hv j
  have := hv l
  omega

omit [Fact p.Prime] in
theorem chart_form_mem {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A)
    {x y z : Row (Fin n)} (hx : (fun i => (x i : ℚ)) ∈ integralRows A)
    (hy : (fun i => (y i : ℚ)) ∈ integralRows A) (f : Form x y z) :
    (fun i => (z i : ℚ)) ∈ integralRows A := by
  obtain ⟨a,c,r,e⟩ := f
  have one : (fun _ : Fin n => (1 : ℚ)) ∈ integralRows A := by
    apply Submodule.subset_span
    exact ⟨0,by funext l; simp [Matrix.row,ha.one]⟩
  simpa [e,Pi.smul_def,Pi.add_def] using (integralRows A).add_mem
    ((integralRows A).add_mem ((integralRows A).smul_mem (a:ℚ) hx)
      ((integralRows A).smul_mem (c:ℚ) hy)) ((integralRows A).smul_mem (r:ℚ) one)


section
variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    {X : Fin m → Fin 5 → K} {Y : Fin m → Fin 5 → ZMod q}

theorem joint_plane (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (lo : 42 < m) (large : 2 * L 4 < m)
    (hx : Readout p X) (hy : EmptySimplexPacking.Hollow q Y) (tr : RowsTransfer X Y)
    {A : Matrix (Fin (t+1)) (Fin m) ℤ} (hr : Root X A) (ht : t ≤ 5)
    {z : Fin 2 → Row (Fin m)} (full : Full z) (ho : HollowImage z)
    (hm : ∀ l, (fun i => (z l i : ℚ)) ∈ integralRows A)
    (fiber : ∀ S : Finset (Fin m), ∀ u : Fin 2 → ℤ,
      (∀ i ∈ S, ∀ j, z j i = u j) → S.card ≤ 9) : JointPlane p q m K := by
  have hr' := transfer_root tr hr ht
  have lim := small_cost_prime hq (ht.trans (by decide))
  have count : 4 < #(univ.image fun i l => z l i) := by
    have le := card_le_mul_card_image (f:=fun i l => z l i) univ 9 fun u _ =>
      fiber _ u fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    clear hp hq
    omega
  have many : 2 * weak q 4 < m := by rwa [Last.four hq]
  obtain ⟨x,y,fr,tri,_⟩ := classify z ho count
    (chart_wide_prime (d:=4) hy hr.1 lim hr'.2.2 many full hm)
  refine plane_of_triangle (B:=fun i => ![x i,y i]) hp hq hx hy tr tri (fun j => ?_)
  apply saturated_extension hr.1 (small_cost_prime hp (ht.trans (by decide))) hr.2.2
  fin_cases j
  · exact chart_form_mem hr.1 (hm 0) (hm 1) fr.uform
  · exact chart_form_mem hr.1 (hm 0) (hm 1) fr.vform

theorem joint_plane_two (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (lo : 42 < m) (large : 2 * L 4 < m)
    (hx : Readout p X) (hy : EmptySimplexPacking.Hollow q Y) (tr : RowsTransfer X Y)
    {A : Matrix (Fin (2+1)) (Fin m) ℤ} (hr : Root X A) : JointPlane p q m K := by
  let o : Fin m := ⟨0,by clear hp hq; omega⟩
  obtain ⟨k,hk,z,full,ho,hm,gen⟩ := saturated_projection o hr.1 hr.2.1
  have hr' := transfer_root tr hr (by decide)
  have lim := small_cost_prime hq (show 2 ≤ 6 by decide)
  have he : k = 2 := by
    by_contra hn
    obtain ⟨l,i,j,ne,vals⟩ := hollow_line o (by clear hp hq; omega) ho
    rw [← Last.four hq] at large
    exact large.not_ge (two_levels_prime (d:=4) hy hr.1 lim hr'.2.2 (hm l) ne vals)
  subst k
  refine joint_plane hp hq lo large hx hy tr hr (by decide) full ho hm (fun S u h => ?_)
  rw [← Last.three hq]
  exact count_fiber (d:=3) hy hr.1 lim hr'.2.2 gen S u h
end

private theorem cut {v : Fin (d+1) → Row (Fin n)} {S : Finset (Fin n)}
    {a : Fin (d+1) → ℤ} {q : ℤ} (e : ∀ i ∈ S, ∑ j, a j * v j i = q)
    {k : Fin (d+1)} (ne : a k ≠ 0) {r : Row (Fin n)}
    (h : Generated (fun i j => v j i) (fun i => i ∈ S) r) :
    Generated (fun i j => v (k.succAbove j) i) (fun i => i ∈ S) r := by
  obtain ⟨m,c,hm,u,hu⟩ := h
  refine ⟨a k * m,a k * c + u k * q,mul_ne_zero ne hm,
    fun j => a k * u (k.succAbove j) - u k * a (k.succAbove j),?_⟩
  intro i hi
  rw [mul_assoc,hu i hi,← e i hi,Fin.sum_univ_succAbove _ k,Fin.sum_univ_succAbove
    (fun j => a j * v j i) k]
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  ring

variable {b : Fin 3 → Row (Fin n)} {z : Fin 2 → Row (Fin n)}

private theorem raw (j : Fin 3) (S : Finset (Fin n)) :
    Generated (fun i l => b l i) (fun i => i ∈ S) (b j) :=
  ⟨1,0,one_ne_zero,fun l => if l = j then 1 else 0,fun i _ => by simp⟩

private theorem point_rows (hg : Flats b) (hf : Full z)
    (e : ∀ j, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, z j i = c + ∑ l, a l * b l i)
    (S : Finset (Fin n)) (q : Fin 2 → ℤ)
    (hz : ∀ i ∈ S, ∀ j, z j i = q j) : S.card ≤ 9 := by
  obtain ⟨c,a,ha⟩ := e 0
  obtain ⟨s,w,hw⟩ := e 1
  obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h
    have bad := (hf (-c) ![1,0] (by intro i; simp [Fin.sum_univ_two,ha,h])).2 0
    exact one_ne_zero bad
  let D := fun l => a k * w l - w k * a l
  have coeff (i) : a k * (z 1 i - s) - w k * (z 0 i - c) = ∑ l, D l * b l i := by
    rw [ha,hw]
    simp only [D,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    ring
  obtain ⟨m,hm⟩ : ∃ m, D (k.succAbove m) ≠ 0 := by
    by_contra! h
    apply hk
    apply (hf (w k * c - a k * s) ![-w k,a k] _).2 1
    intro i
    have hc := coeff i
    rw [Fin.sum_univ_succAbove _ k] at hc
    have h0 : D k = 0 := by simp [D,mul_comm]
    simp only [h,h0,zero_mul,sum_const_zero,add_zero] at hc
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination hc
  have eq (i) (hi : i ∈ S) : ∑ l, a l * b l i = q 0 - c := by
    have := ha i
    rw [hz i hi] at this
    omega
  have eq' (i) (hi : i ∈ S) : ∑ l, D (k.succAbove l) * b (k.succAbove l) i =
      a k * (q 1 - s) - w k * (q 0 - c) := by
    have hc := coeff i
    rw [Fin.sum_univ_succAbove _ k,hz i hi,hz i hi] at hc
    have h0 : D k = 0 := by simp [D,mul_comm]
    simpa only [h0,zero_mul,zero_add] using hc.symm
  rw [← three_exact]
  exact hg (r:=1) (by decide) S (fun j => b (k.succAbove (m.succAbove j)))
    (fun j => cut (v:=fun l => b (k.succAbove l)) (a:=fun l => D (k.succAbove l))
      eq' hm (cut eq hk (raw j S)))


variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    {X : Fin m → Fin 5 → K} {Y : Fin m → Fin 5 → ZMod q}

theorem joint_plane_three (hp : 2^1048576 < p) (hq : 2^1048576 < q)
    (lo : 42 < m) (large : 2 * L 4 < m)
    (hx : Readout p X) (hy : EmptySimplexPacking.Hollow q Y) (tr : RowsTransfer X Y)
    {A : Matrix (Fin (3+1)) (Fin m) ℤ} (hr : Root X A)
    {b : Fin 3 → Row (Fin m)} (hg : Flats b)
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    (hc : Projects b) : JointPlane p q m K := by
  obtain ⟨z,full,ho,e⟩ := hc
  refine joint_plane hp hq lo large hx hy tr hr (by decide) full ho ?_ (point_rows hg full e)
  intro j
  have pull (k) : Generated (fun i l => b l i) (fun _ => True) (b k) :=
    ⟨1,0,one_ne_zero,fun l => if l = k then 1 else 0,fun i _ => by simp⟩
  rw [chart_span hr.1 gen pull]
  obtain ⟨c,u,h⟩ := e j
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨Fin.cons (c:ℚ) (fun l => (u l:ℚ)),?_⟩
  funext i
  simp [sum_apply,Fin.sum_univ_succ,Matrix.row,chartRows,h]

assert_kernel_only chart_wide_prime
assert_kernel_only chart_form_mem
assert_kernel_only joint_plane
assert_kernel_only joint_plane_two
assert_kernel_only joint_plane_three
#print axioms Zakharov.Transport.joint_plane_three
end Zakharov.Transport
