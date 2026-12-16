import TetraStereo.Combinatorics.SmallPlaneLine

/-! # A sharp population test for planar terminal roots at one prime -/
namespace Zakharov.Last
open Finset Family Family.Plane
open scoped Classical

variable {n p d t k m : ℕ} [Fact p.Prime]

theorem bounded_fiber {X : Fin n → Fin (t+d) → ZMod p}
    (hX : EmptySimplexPacking.Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A) (hp : Short.cost m t < p)
    (hf : ∀ i, Short.affine X (A.row i))
    (S : Finset (Fin n)) (z : Fin t → ℤ) (hs : ∀ i ∈ S, ∀ j : Fin t, A j.succ i = z j) :
    S.card ≤ weak p d := by
  have hi := ShortMinors.independent_mod A (Short.bounds m t) ha.bound ha.independent
    ((Short.product m t).trans_lt hp)
  refine fiber_prime (k:=t) (d:=d) hX (fun j => A.row j.succ) (fun j => hf j.succ)
    ?_ S z hs
  intro c a he
  have hz := Fintype.linearIndependent_iff.mp hi (Fin.cons c a) (by
    funext i
    simpa [Fin.sum_univ_succ,sum_apply,Matrix.row,ha.one] using he i)
  exact ⟨hz 0,fun l => hz l.succ⟩

theorem count_fiber {X : Fin n → Fin (t+d) → ZMod p}
    (hX : EmptySimplexPacking.Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A) (hp : Short.cost m t < p)
    (hf : ∀ i, Short.affine X (A.row i)) {b : Fin k → Row (Fin n)}
    (gen : ∀ r : Row (Fin n), (fun i => (r i : ℚ)) ∈ integralRows A →
      ∃ c : ℤ, ∃ a : Fin k → ℤ, ∀ i, r i = c + ∑ l, a l * b l i)
    (S : Finset (Fin n)) (z : Fin k → ℤ) (hz : ∀ i ∈ S, ∀ l, b l i = z l) :
    S.card ≤ weak p d := by
  choose c a he using fun j : Fin t => gen (A.row j.succ)
    (Submodule.subset_span ⟨j.succ,rfl⟩)
  refine bounded_fiber (d:=d) hX ha hp hf S (fun j => c j + ∑ l, a j l * z l) ?_
  intro i hi j
  simpa only [Matrix.row,hz i hi] using he j i

private theorem wide_prime {X : Fin n → Fin (d+1) → ZMod p}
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
private theorem form_mem {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows m A)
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

/-- At most four sites, a two-level projection, or a double triangle.
In the last case count each corner twice in the three boundary sides. -/
theorem plane_count_prime (hp : 2^1048576 < p)
    {X : Fin n → Fin (d+2) → ZMod p} (hX : EmptySimplexPacking.Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows 126 A) (ht : Short.terminal A)
    (hf : ∀ i, Short.affine X (A.row i)) (h : t ≤ 2)
    (many : 2 * weak p (d+1) < n) (large : 4 * weak p d < n) :
    2*n ≤ 3 * weak p (d+1) + 3 * weak p d := by
  have lim := small_cost_prime hp (show t ≤ 6 by omega)
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨k,hk,b,full,ho,hm,gen⟩ := saturated_projection o ha ht
  have hi : 2 ≤ k := by
    by_contra! low
    obtain ⟨l,i,j,ne,vals⟩ := hollow_line o (by omega) ho
    exact many.not_ge (two_levels_prime hX ha lim hf (hm l) ne vals)
  obtain rfl : t = 2 := by omega
  obtain rfl : k = 2 := by omega
  have fiber (S : Finset (Fin n)) (z : Fin 2 → ℤ)
      (hz : ∀ i ∈ S, ∀ l, b l i = z l) : S.card ≤ weak p d := by
    have drop (q : ℕ) (e : q = 2+d) {Y : Fin n → Fin q → ZMod p}
        (hY : EmptySimplexPacking.Hollow p Y) (hy : ∀ i, Short.affine Y (A.row i)) :
        S.card ≤ weak p d := by
      subst q
      exact count_fiber (d:=d) hY ha lim hy gen S z hz
    exact drop _ (Nat.add_comm _ _) hX hf
  have count : 4 < #(univ.image fun i l => b l i) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ (weak p d) fun z _ =>
      fiber _ z fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    by_contra! bad
    rw [Nat.mul_comm] at le
    exact large.not_ge (le.trans (Nat.mul_le_mul_right _ bad))
  obtain ⟨x,y,fr,tri,_⟩ := classify b ho count (wide_prime hX ha lim hf many full hm)
  have pop_le (u v : ℤ) : pop x y u v ≤ weak p d := by
    obtain ⟨a,c,r,hr⟩ := fr.xform
    obtain ⟨w,g,s,hs⟩ := fr.yform
    apply fiber _ ![a*u+c*v+r,w*u+g*v+s]
    intro i hi l
    obtain ⟨hx,hy⟩ := (mem_filter.mp hi).2
    fin_cases l
    · change b 0 i = a*u+c*v+r
      rw [hr,hx,hy]
    · change b 1 i = w*u+g*v+s
      rw [hs,hx,hy]
  have hx := form_mem ha (hm 0) (hm 1) fr.uform
  have hy := form_mem ha (hm 0) (hm 1) fr.vform
  have hxy := form_mem (z:=fun i => x i+y i) ha hx hy ⟨1,1,0,by simp⟩
  obtain ⟨i,ix,iy⟩ := tri.2.1
  obtain ⟨j,jx,jy⟩ := tri.2.2.1
  obtain ⟨l,lx,ly⟩ := tri.2.2.2
  have nz : (0:ZMod p) ≠ 2 := by
    have hlarge : 2 < p := lt_of_le_of_lt (by decide : 2 ≤ (2:ℕ)^2)
      ((small_cost_prime_bound (by decide : 2 ≤ 1048576)).trans_lt hp)
    intro he
    have e : ((2:ℕ) : ZMod p) = 0 := by simpa using he.symm
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hlarge) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have side (r : Row (Fin n)) (hr : (fun i => (r i : ℚ)) ∈ integralRows A)
      (a c : Fin n) (ea : r a = 0) (ec : r c = 2) (u : ℤ) :
      #(univ.filter fun i => r i = u) ≤ weak p (d+1) := by
    exact level_prime hX (saturated_affine_prime ha lim hf hr) (i:=a) (j:=c)
      (by simpa [ea,ec] using nz) _ u (fun _ hv => (mem_filter.mp hv).2)
  have ma : pop x y 0 2 + pop x y 2 0 + pop x y 1 1 =
      (univ.filter fun i => x i+y i=2).card :=
    side_total (fun i => by have := tri.1 i; omega) (by decide)
  have mb : pop x y 0 0 + pop x y 0 2 + pop x y 0 1 =
      (univ.filter fun i => x i=0).card :=
    side_total (fun i => by have := tri.1 i; omega) (by decide)
  have mc : pop x y 0 0 + pop x y 2 0 + pop x y 1 0 =
      (univ.filter fun i => y i=0).card :=
    side_total (fun i => by have := tri.1 i; omega) (by decide)
  have := ma.trans_le (side _ hxy i j (by omega) (by omega) 2)
  have := mb.trans_le (side _ hx i j ix jx 0)
  have := mc.trans_le (side _ hy i l iy ly 0)
  have := pop_le 1 0
  have := pop_le 0 1
  have := pop_le 1 1
  have := tri.total
  omega

theorem small_root_prime (hp : 2^1048576 < p) (h3 : weak p 3 ≤ 9) (h2 : weak p 2 ≤ 4)
    (hn : 20 ≤ n) {X : Fin n → Fin 4 → ZMod p} (hX : EmptySimplexPacking.Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows 126 A) (ht : Short.terminal A)
    (hf : ∀ i, Short.affine X (A.row i)) : 3 ≤ t := by
  by_contra! h
  have a : 2 * weak p 3 < n := by clear hp; omega
  have c : 4 * weak p 2 < n := by clear hp; omega
  have e : 2*n ≤ 3 * weak p 3 + 3 * weak p 2 :=
    plane_count_prime (d:=2) hp hX ha ht hf (by clear hp; omega) a c
  clear hp
  omega

assert_kernel_only bounded_fiber
assert_kernel_only count_fiber
assert_kernel_only plane_count_prime
assert_kernel_only small_root_prime
#print axioms Zakharov.Last.small_root_prime
end Zakharov.Last
