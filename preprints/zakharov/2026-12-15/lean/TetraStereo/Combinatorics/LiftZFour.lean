import TetraStereo.Combinatorics.LiftZSectors

/-! The arithmetic constraints suffice for the four displayed profiles.
No identification of model sites is assumed in the finite computation. -/
namespace Zakharov.Family.LiftZ.Columns

private theorem maximum {a b c x : ℕ} (hx : x ∈ options a b c) :
    S x ≤ top a b c := by
  have aux (l : List ℕ) (n : ℕ) (h : n ∈ l) : n ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at h
    | cons m l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl|h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  exact aux _ _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

private theorem opt {a b c x : ℕ} (hx : x < 27) (ok : col a b c x) : x ∈ options a b c :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hx,ok⟩

set_option maxHeartbeats 1200000 in
theorem four {a b c d x y z w : ℕ}
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (hd : d < 9)
    (hx : x < 27) (hy : y < 27) (hz : z < 27) (hw : w < 27)
    (cx : col b c d x) (cy : col a c d y) (cz : col a b d z) (cw : col a b c w)
    (size : roots a b c d + S x + S y + S z + S w = 20)
    (inc : v a + v b + v c + v d + 4 ≤ o a + o b + o c + o d)
    (e1 : edge a b (A y) (A x)) (e2 : edge a c (A z) (B x))
    (e3 : edge b c (B z) (B y)) (e4 : edge a d (A w) (C x))
    (e5 : edge b d (B w) (C y)) (e6 : edge c d (C w) (C z))
    (u : face a b c d (A y) (A z) (A x) (B z) (B x) (B y))
    (p : face a b d c (A y) (A w) (A x) (B w) (C x) (C y))
    (q : face a c d b (A z) (A w) (B x) (C w) (C x) (C z))
    (r : face b c d a (B z) (B w) (B y) (C w) (C y) (C z)) :
    forms a b c d x y z w := by
  have start := all_sectors a (by omega)
  unfold sector at start
  have s1 := List.all_eq_true.mp start b (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr ha,false_or] at s1
  have s2 := List.all_eq_true.mp s1 c (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr hb,false_or] at s2
  have s3 := List.all_eq_true.mp s2 d (List.mem_range.mpr hd)
  have a1 := maximum (opt hx cx)
  have b1 := maximum (opt hy cy)
  have c1 := maximum (opt hz cz)
  have d1 := maximum (opt hw cw)
  have f : ¬ roots a b c d + top b c d + top a c d + top a b d + top a b c < 20 := by omega
  have g : ¬ roots a b c d + S x + top a c d + top a b d + top a b c < 20 := by omega
  have h : ¬ roots a b c d + S x + S y + top a b d + top a b c < 20 := by omega
  have i : ¬ roots a b c d + S x + S y + S z + top a b c < 20 := by omega
  simp only [branch,Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr hc,gt_iff_lt,not_lt.mpr inc,
    f,false_or] at s3
  have s4 := List.all_eq_true.mp s3 x (opt hx cx)
  simp only [Bool.or_eq_true,decide_eq_true_eq,g,false_or] at s4
  have s5 := List.all_eq_true.mp s4 y (opt hy cy)
  simp only [e1,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,h,false_or] at s5
  have s6 := List.all_eq_true.mp s5 z (opt hz cz)
  simp only [e2,e3,u,Bool.not_true,Bool.false_or,Bool.or_false,Bool.or_eq_true,decide_eq_true_eq,
    i,false_or] at s6
  have s7 := List.all_eq_true.mp s6 w (opt hw cw)
  simpa only [finals,size,bne_self_eq_false,e4,e5,e6,p,q,r,Bool.not_true,Bool.false_or] using s7

assert_kernel_only four
end Zakharov.Family.LiftZ.Columns
