import TetraStereo.Combinatorics.LiftZNKeys
import TetraStereo.Combinatorics.LiftZSorted

namespace Zakharov.Family.LiftZ.Nineteen
open Columns Eight Ten Finset Face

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

private theorem opt {a b c x : ℕ} (hx : x < 27) (ok : Columns.col a b c x) : x ∈ options a b c :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hx,ok⟩

set_option maxHeartbeats 1200000 in
theorem four19 (bc : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → d < 9 → branch19 a b c d)
    {a b c d x y z w : ℕ}
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) (hd : d < 9)
    (hx : x < 27) (hy : y < 27) (hz : z < 27) (hw : w < 27)
    (cx : Columns.col b c d x) (cy : Columns.col a c d y) (cz : Columns.col a b d z) (cw : Columns.col a b c w)
    (size : roots a b c d + S x + S y + S z + S w = 19)
    (inc : v a + v b + v c + v d + 2 ≤ o a + o b + o c + o d)
    (e1 : edge a b (A y) (A x)) (e2 : edge a c (A z) (B x))
    (e3 : edge b c (B z) (B y)) (e4 : edge a d (A w) (C x))
    (e5 : edge b d (B w) (C y)) (e6 : edge c d (C w) (C z))
    (u : face a b c d (A y) (A z) (A x) (B z) (B x) (B y))
    (p : face a b d c (A y) (A w) (A x) (B w) (C x) (C y))
    (q : face a c d b (A z) (A w) (B x) (C w) (C x) (C z))
    (r : face b c d a (B z) (B w) (B y) (C w) (C y) (C z)) :
    forms19 a b c d x y z w := by
  have s3 := bc ha hb hc hd
  have a1 := maximum (opt hx cx)
  have b1 := maximum (opt hy cy)
  have c1 := maximum (opt hz cz)
  have d1 := maximum (opt hw cw)
  have f : ¬ roots a b c d + top b c d + top a c d + top a b d + top a b c < 19 := by omega
  simp only [branch19,Bool.or_eq_true,decide_eq_true_eq,gt_iff_lt,not_lt.mpr inc,f,false_or] at s3
  have s4 := List.all_eq_true.mp s3 x
    (List.mem_filter.mpr ⟨opt hx cx,decide_eq_true (by omega)⟩)
  have s5 := List.all_eq_true.mp s4 y
    (List.mem_filter.mpr ⟨opt hy cy,decide_eq_true (by omega)⟩)
  simp only [e1,Bool.not_true,Bool.false_or] at s5
  have s6 := List.all_eq_true.mp s5 z
    (List.mem_filter.mpr ⟨opt hz cz,decide_eq_true (by omega)⟩)
  simp only [e2,e3,u,Bool.not_true,Bool.false_or,Bool.or_false] at s6
  have s7 := List.all_eq_true.mp s6 w
    (List.mem_filter.mpr ⟨opt hw cw,beq_iff_eq.mpr (by omega)⟩)
  simpa only [finals19,size,bne_self_eq_false,e4,e5,e6,p,q,r,Bool.not_true,Bool.false_or] using s7

assert_kernel_only four19

abbrev Record := Configuration (Fin 19) 3
variable {Y : Record} {a b c d : I}

def accepted (Y : Record) (a b c d : I) :=
  forms19 (root Y a) (root Y b) (root Y c) (root Y d)
    (pack Y b c d a) (pack Y a c d b) (pack Y a b d c) (pack Y a b c d)

set_option maxHeartbeats 2500000 in
theorem sorted19 (bc : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → d < 9 → branch19 a b c d)
    (h : CutRules Y) (mem : ∀ i, Y i ∈ model7) :
    ∃ a b c d, Distinct a b c d ∧ accepted Y a b c d := by
  letI : Fact ((19:ℕ) ≠ 9) := ⟨by decide⟩
  obtain ⟨a,b,c,d,hd,s,t,u⟩ := order Y
  have ea : Distinct b c d a := by unfold Distinct at hd ⊢; grind
  have eb : Distinct a c d b := by unfold Distinct at hd ⊢; grind
  have ec : Distinct a b d c := by unfold Distinct at hd ⊢; grind
  refine ⟨a,b,c,d,hd,four19 bc s t u (rdecode h d).1 (pdecode h b c d a).1 (pdecode h a c d b).1
    (pdecode h a b d c).1 (pdecode h a b c d).1 (col_ok h mem ea) (col_ok h mem eb)
    (col_ok h mem ec) (col_ok h mem hd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    simp only [roots,S,m,Columns.edge,decide_eq_true_eq,fun j => (rdecode h j).2.1,
      fun j => (rdecode h j).2.2,fun i j k l => (pdecode h i j k l).2.1,
      fun i j k l => (pdecode h i j k l).2.2.1,fun i j k l => (pdecode h i j k l).2.2.2]
  · have := totalEq mem hd
    omega
  · have la := (Eight.layers h mem a (Or.inl rfl)).1
    have lb := (Eight.layers h mem b (Or.inl rfl)).1
    have lc := (Eight.layers h mem c (Or.inl rfl)).1
    have ld := (Eight.layers h mem d (Or.inl rfl)).1
    rw [← bottomEq mem ea] at la
    rw [← bottomEq mem eb] at lb
    rw [← bottomEq mem ec] at lc
    rw [← bottomEq mem hd] at ld
    have := totalEq mem hd
    omega
  · exact Eight.edge h mem hd
  · exact Eight.edge h mem eb
  · exact Eight.edge h mem ea
  · exact Eight.edge (a:=a) (b:=d) (c:=b) (d:=c) h mem (by unfold Distinct at hd ⊢;grind)
  · exact Eight.edge (a:=b) (b:=d) (c:=a) (d:=c) h mem (by unfold Distinct at hd ⊢;grind)
  · exact Eight.edge (a:=c) (b:=d) (c:=a) (d:=b) h mem (by unfold Distinct at hd ⊢;grind)
  · exact face_ok h mem hd
  · exact face_ok h mem ec
  · exact face_ok h mem eb
  · exact face_ok h mem ea

assert_kernel_only sorted19

end Zakharov.Family.LiftZ.Nineteen
