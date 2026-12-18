import TetraStereo.Combinatorics.LiftZRest

/-!
# A missing bottom edge reduces model 10 to model 8

Exchange the vacant barycentric coordinate with the last coordinate
of the base triangle. On the observed sites this puts the pyramid
inside the smaller simplex. The involution transports arbitrary
rational tickets, plane moments and affine rows.
-/
namespace Zakharov.Family.Pit
open Ten LiftZ Finset
open scoped Classical

private def flip (k : Fin 3) (m : ℤ) (p : Point) : Point :=
  let s := 4*m-p 0-p 1-2*p 2
  ![![s,p 1,p 2],![p 0,s,p 2],p] k

private theorem twice (k : Fin 3) (p : Point) : flip k 1 (flip k 1 p) = p := by
  funext j
  fin_cases k <;> fin_cases j <;> simp [flip] <;> ring

private def pull (k : Fin 3) (t : Cover.Ticket) : Cover.Ticket :=
  ⟨t.d,t.mul,t.den,flip k t.den t.origin,
    fun j a => flip k 0 (fun l => t.axis l a) j,t.samples⟩

private theorem ticket_formula {d : ℕ} (k : Fin 3) (p q : Point) (m : ℤ)
    (a : Fin 3 → Fin d → ℤ) (v : Fin d → ℤ)
    (eq : ∀ j, m*flip k 1 p j = q j + ∑ l, a j l*v l) (j : Fin 3) :
    m*p j = flip k m q j + ∑ l, flip k 0 (fun i => a i l) j * v l := by
  have x := eq 0
  have y := eq 1
  have z := eq 2
  fin_cases k <;> fin_cases j <;>
    simp [flip,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,mul_sub] at x y z ⊢ <;>
    first | exact x | exact y | exact z | linear_combination -x - y - 2*z

private theorem transport (k : Fin 3) (p : Point) (t : Cover.Ticket)
    (h : t.hit (flip k 1 p)) : (pull k t).hit p := by
  obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨v,hv,decide_eq_true ?_⟩
  exact ticket_formula k p t.origin t.den t.axis v (of_decide_eq_true eq)

private def covector (k : Fin 3) (v : Point) : Point :=
  ![![-v 0,v 1-v 0,v 2-2*v 0],![v 0-v 1,-v 1,v 2-2*v 1],v] k

private def offset (k : Fin 3) (v : Point) : ℤ := ![4*v 0,4*v 1,0] k

private theorem linear (k : Fin 3) (v p : Point) :
    ∑ j, v j * flip k 1 p j = offset k v + ∑ j, covector k v j * p j := by
  fin_cases k <;> simp [Fin.sum_univ_three,flip,offset,covector] <;> ring

variable {n : ℕ} {Y : Configuration (Fin n) 3}

private theorem moved (h : CutRules Y) (k : Fin 3) :
    CutRules (fun i => flip k 1 (Y i)) := by
  constructor
  · intro t ht
    apply le_trans _ (h.1 (pull k t) ht)
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,transport k (Y i) t (mem_filter.mp hi).2⟩
  intro v c S away
  let T := univ.filter fun i => (∑ j, covector k v j * Y i j) = c-offset k v
  have same (i : Fin n) :
      (∑ j, v j*flip k 1 (Y i) j) = c ↔ (∑ j, covector k v j * Y i j) = c-offset k v := by
    rw [linear];omega
  have st : S = T := by
    ext i
    simp only [S,T,mem_filter,same]
  have away' : ∃ i, (∑ j, covector k v j * Y i j) ≠ c-offset k v := by
    obtain ⟨i,hi⟩ := away
    exact ⟨i,fun eq => hi ((same i).mpr eq)⟩
  obtain ⟨b,mod⟩ := h.2 (covector k v) (c-offset k v) away'
  rw [st]
  refine ⟨b,fun size j => ?_⟩
  have hv : ∀ j, (3:ℤ) ∣ ∑ i ∈ T, Y i j := mod size
  have d : (3:ℤ) ∣ ∑ i ∈ T, (4:ℤ) := by simp [size]
  fin_cases k <;> fin_cases j <;> simp [flip,sum_sub_distrib,← mul_sum] <;>
    first | exact hv _ | exact dvd_sub (dvd_sub (dvd_sub (by simpa using d) (hv 0)) (hv 1)) (dvd_mul_of_dvd_right (hv 2) _)

private theorem generated (k : Fin 3) {r : Row (Fin n)}
    (h : Generated Y (fun _ => True) r) :
    Generated (fun i => flip k 1 (Y i)) (fun _ => True) r := by
  obtain ⟨m,c,hm,v,hv⟩ := h
  refine ⟨m,c+offset k v,hm,covector k v,fun i _ => ?_⟩
  rw [hv i trivial,add_assoc,← linear,twice]

set_option maxHeartbeats 3000000 in
theorem escape {Y : Configuration (Fin 19) 3}
    (mem : ∀ i, Y i ∈ model9) (h : CutRules Y) (k : Fin 3)
    (vacant : ∀ i, Y i 2 = 0 → LiftZ.axis k (Y i) ≠ 0) :
    ∃ Y' : Configuration (Fin 19) 3, (∀ i, Y' i ∈ model7) ∧ CutRules Y' ∧
      ∀ r, Generated Y (fun _ => True) r → Generated Y' (fun _ => True) r := by
  have check : ∀ k : Fin 3, model9.all (fun p =>
      decide ((p 2 = 0 → LiftZ.axis k p ≠ 0) → flip k 1 p ∈ model7)) = true := by
    decide +kernel
  refine ⟨fun i => flip k 1 (Y i),fun i => ?_,moved h k,fun _ => generated k⟩
  exact (of_decide_eq_true (List.all_eq_true.mp (check k) _ (mem i))) (vacant i)

assert_kernel_only escape
end Zakharov.Family.Pit
