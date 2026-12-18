import TetraStereo.Combinatorics.GeoColumnGap
import TetraStereo.Combinatorics.GeoColumnDet

/-!
# Integer tests on four-point mixtures over interior sites

The horizontal center can be anywhere in the relative interior, including
intersections of diagonals where no three vertices surround the center.
-/
namespace Zakharov.Slice.Spatial
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)} {u v : ℤ}

def Interior (b : Fin 3 → Row (Fin m)) (u v : ℤ) :=
  ∃ θ, (∀ i, 0 < θ i) ∧ Column b u v θ

def Band (b : Fin 3 → Row (Fin m)) (u v k : ℤ) :=
  ∀ i j l r : Fin m, ∀ a c d e : ℤ, 0 ≤ a → 0 ≤ c → 0 ≤ d → 0 ≤ e →
    a*b 0 i + c*b 0 j + d*b 0 l + e*b 0 r = (a+c+d+e)*u →
    a*b 1 i + c*b 1 j + d*b 1 l + e*b 1 r = (a+c+d+e)*v →
    (a+c+d+e)*k ≤ a*b 2 i + c*b 2 j + d*b 2 l + e*b 2 r ∧
    a*b 2 i + c*b 2 j + d*b 2 l + e*b 2 r ≤ (a+c+d+e)*(k+1)

private theorem mix (i j l r : Fin m) (a c d e : ℤ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (tot : 0 < a+c+d+e)
    (x : a*b 0 i + c*b 0 j + d*b 0 l + e*b 0 r = (a+c+d+e)*u)
    (y : a*b 1 i + c*b 1 j + d*b 1 l + e*b 1 r = (a+c+d+e)*v) :
    ∃ μ, Column b u v μ ∧
      ((a+c+d+e:ℤ):ℝ)*μ r ≥ e ∧
      ((a+c+d+e:ℤ):ℝ)*(∑ t, μ t*(b 2 t:ℝ)) =
        ((a*b 2 i + c*b 2 j + d*b 2 l + e*b 2 r : ℤ):ℝ) := by
  let N := ((a+c+d+e:ℤ):ℝ)
  have pos : 0 < N := by unfold N; exact_mod_cast tot
  let w (t) := (if t = i then (a:ℝ) else 0) + (if t = j then (c:ℝ) else 0) +
    (if t = l then (d:ℝ) else 0) + (if t = r then (e:ℝ) else 0)
  let μ (t) := w t / N
  have nn (t) : 0 ≤ (if t = i then (a:ℝ) else 0) + (if t = j then (c:ℝ) else 0)
      + (if t = l then (d:ℝ) else 0) := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
      split <;> first | exact le_rfl | exact_mod_cast ha | exact_mod_cast hc | exact_mod_cast hd
  have wt : ∑ t, w t = N := by simp [w,sum_add_distrib,N]
  have avg (s : Fin 3) : N * (∑ t, μ t * (b s t : ℝ)) =
      ((a*b s i + c*b s j + d*b s l + e*b s r:ℤ):ℝ) := by
    simp only [μ,div_mul_eq_mul_div,column_sum_div,mul_div_cancel₀ _ pos.ne']
    simp [w,add_mul,ite_mul,sum_add_distrib]
  refine ⟨μ,⟨fun t => div_nonneg (add_nonneg (nn t) ?_) pos.le,?_,?_,?_⟩,?_,avg 2⟩
  · split
    · exact_mod_cast he
    · exact le_rfl
  · unfold μ
    rw [column_sum_div,wt,div_self pos.ne']
  · apply mul_left_cancel₀ pos.ne'
    rw [avg,x,Int.cast_mul]
  · apply mul_left_cancel₀ pos.ne'
    rw [avg,y,Int.cast_mul]
  · change N * (w r / N) ≥ (e:ℝ)
    rw [mul_div_cancel₀ _ pos.ne']
    unfold w
    rw [if_pos rfl]
    exact le_add_of_nonneg_left (nn r)

theorem interior_of_mixes (ne : 0 < m)
    (mixes : ∀ r : Fin m, ∃ i j l : Fin m, ∃ a c d e : ℤ,
      0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 < e ∧ a+c+d+e ≤ 216*e ∧
      a*b 0 i + c*b 0 j + d*b 0 l + e*b 0 r = (a+c+d+e)*u ∧
      a*b 1 i + c*b 1 j + d*b 1 l + e*b 1 r = (a+c+d+e)*v) :
    Interior b u v := by
  apply positive_column _ ne
  intro r
  obtain ⟨i,j,l,a,c,d,e,ha,hc,hd,he,cap,x,y⟩ := mixes r
  have tot : 0 < a+c+d+e := by omega
  obtain ⟨μ,col,large,_⟩ := mix i j l r a c d e ha hc hd he.le tot x y
  refine ⟨μ,col,?_⟩
  have pos : (0:ℝ) < ((a+c+d+e:ℤ):ℝ) := by exact_mod_cast tot
  have bound : ((a+c+d+e:ℤ):ℝ) ≤ 216*(e:ℝ) := by exact_mod_cast cap
  apply le_of_mul_le_mul_left _ pos
  linarith only [large,bound]

theorem exists_band (ho : HollowImage b) (inside : Interior b u v) :
    ∃ k, Band b u v k := by
  obtain ⟨θ,pos,col⟩ := inside
  obtain ⟨k,hk⟩ := column_band ho pos col
  refine ⟨k,fun i j l r a c d e ha hc hd he x y => ?_⟩
  by_cases z : a+c+d+e = 0
  · obtain ⟨rfl,rfl,rfl,rfl⟩ : a=0 ∧ c=0 ∧ d=0 ∧ e=0 := by omega
    simp
  have tot : 0 < a+c+d+e := by omega
  obtain ⟨μ,hμ,_,avg⟩ := mix i j l r a c d e ha hc hd he tot x y
  have p : (0:ℝ) ≤ ((a+c+d+e:ℤ):ℝ) := by exact_mod_cast tot.le
  have lo := mul_le_mul_of_nonneg_left (hk μ hμ).1 p
  have hi := mul_le_mul_of_nonneg_left (hk μ hμ).2 p
  rw [avg] at lo hi
  exact_mod_cast And.intro lo hi

theorem adjust_band {k : ℤ} (orig : Band b u v k) (x y c : ℤ) :
    Band ((adjust x y c).rows b) u v (k+c-x*u-y*v) := by
  intro i j l r a f d e ha hf hd he X Y
  simp [Move.rows,Move.apply,adjust,Fin.sum_univ_succ] at X Y ⊢
  obtain ⟨lo,hi⟩ := orig i j l r a f d e ha hf hd he X Y
  constructor
  · linear_combination lo + x * X + y * Y
  · linear_combination hi - x * X - y * Y

assert_kernel_only interior_of_mixes
assert_kernel_only exists_band
assert_kernel_only adjust_band
end Zakharov.Slice.Spatial
