import TetraStereo.Combinatorics.LiftZProject
namespace Zakharov.Family.LiftZ.Eight
open Ten Face Finset
variable {n : ℕ} {Y : Configuration (Fin n) 3} {a b c d : I}

def Matches (Y : Configuration (Fin n) 3) (us : List (Point × Q)) (q : Q) (r : Row (Fin n)) :=
  ∀ p ∈ us, ∀ i, Y i = p.1 → r i = dot p.2 q

theorem center_present (pos : O Y a = 2) : ∃ i, Y i = ptO a := by
  by_contra! h
  simp [O,wt,hit,h] at pos

def fourQ (r : Row (Fin n)) (e f g l : Fin n) : Q := (r e,r f,r g,r l)

set_option maxHeartbeats 1100000 in
theorem fit {e f g l : Fin n} (hd : Distinct a b c d)
    (he : Y e = ptO a) (hf : Y f = ptO b) (hg : Y g = ptO c) (hl : Y l = ptO d)
    {r : Row (Fin n)} (gen : Generated Y (fun _ => True) r) :
    Matches Y (atoms a b c d) (fourQ r e f g l) r := by
  obtain ⟨m,w,hm,v,hv⟩ := gen
  intro p hp i hi
  have cert := coordinates hd hp
  unfold correct at cert
  obtain ⟨h0,h1⟩ := of_decide_eq_true cert
  have t := hv i trivial
  have t0 := hv e trivial
  have t1 := hv f trivial
  have t2 := hv g trivial
  have t3 := hv l trivial
  simp only [hi,he,hf,hg,hl,Fin.sum_univ_three] at t t0 t1 t2 t3
  apply mul_left_cancel₀ hm
  have z := h1 0
  have y := h1 1
  have x := h1 2
  simp only [dot,fourQ,mul_one] at h0 z y x ⊢
  linear_combination t - p.2.1 * t0 - p.2.2.1 * t1 - p.2.2.2.1 * t2 - p.2.2.2.2 * t3
    - w * h0 - v 0 * z - v 1 * y - v 2 * x

theorem witness {p : Point} (hd : Distinct a b c d) (mem : p ∈ model7) :
    ∃ u ∈ atoms a b c d, p = u.1 := by
  by_contra! bad
  have h := one hd mem
  have z : ∀ us : List (Point × Q), (∀ u ∈ us, p ≠ u.1) →
      (us.map fun u => hit u.1 p).sum = 0 := by
    intro us
    induction us with
    | nil => simp
    | cons v vs ih =>
      intro b
      simp only [List.map_cons,List.sum_cons,hit,if_neg (b _ List.mem_cons_self),zero_add]
      exact ih fun u hu => b u (List.mem_cons_of_mem _ hu)
  rw [z _ bad] at h
  contradiction

theorem projected_row {Y : Array} {q : Q} {r : Row (Fin 20)} (hd : Distinct a b c d)
    (mem : ∀ i, Y i ∈ model7) (hu : freq Y a b c d ∈ outcomes)
    (matchr : Matches Y (atoms a b c d) q r)
    (nonconst : ¬ ∀ i, r i = r 0) (rg : ∀ i, 0 ≤ r i ∧ r i ≤ 3)
    {e f g l : Fin 20} (eq : q = fourQ r e f g l) : q ∈ rows := by
  have ne : ¬ (q.1=q.2.1 ∧ q.1=q.2.2.1 ∧ q.1=q.2.2.2) := by
    rintro ⟨h1,h2,h3⟩
    have same (i) : r i = q.1 := by
      obtain ⟨u,us,ui⟩ := witness hd (mem i)
      rw [matchr u us i ui]
      have c := coordinates hd us
      unfold correct at c
      have s := (of_decide_eq_true c).1
      simp only [dot,mul_one,← h1,← h2,← h3] at s ⊢
      linear_combination q.1 * s
    exact nonconst fun i => (same i).trans (same 0).symm
  have ok : small (freq Y a b c d) q := by
    unfold small
    rw [Bool.and_eq_true]
    constructor
    · simpa only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,and_imp,beq_iff_eq,
        beq_eq_false_iff_ne] using
        (show q.1=q.2.1 → q.1=q.2.2.1 → q.1≠q.2.2.2 from fun x y z => ne ⟨x,y,z⟩)
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp ht
    by_cases yes : ∃ i, Y i = u.1
    · obtain ⟨i,hi⟩ := yes
      rw [Bool.or_eq_true]
      right
      exact decide_eq_true (by simpa only [← matchr u h i hi] using rg i)
    · push Not at yes
      simp [wt,hit,yes]
  let val (n) : Fin 4 := ⟨(r n).toNat,by have := rg n; omega⟩
  have vr (n) : ((val n).val : ℤ) = r n := Int.toNat_of_nonneg (rg n).1
  have t := validRows hu (val e) (val f) (val g) (val l)
  simp only [vr] at t
  rw [eq] at ok ⊢
  exact t ok

assert_kernel_only fit
assert_kernel_only projected_row
end Zakharov.Family.LiftZ.Eight
