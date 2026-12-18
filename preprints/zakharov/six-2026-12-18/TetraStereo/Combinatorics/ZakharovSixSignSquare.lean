import TetraStereo.Combinatorics.ZakharovSixSignRatios

/-!
# The square of sign orbits by four explicit comparisons

Order the orbits A, high, low, high', low'. Normalize the four ordinary
axes separately, using A as unit. At z the two pairs can have different
primitive scales. No estimate for the size of a further orbit is needed.
-/
namespace Zakharov.Six.Signs.Square
open Finset

/-- Positive weights have denominator eight. -/
structure Test where
  w : Fin 5 → ℕ
  s : Fin 5 → ℤ

def Test.Valid (t : Test) : Prop :=
  (∀ i, 0 < t.w i) ∧ ∑ i, t.w i = 8 ∧ ∑ i, t.s i = 1

abbrev Row := Fin 5 → ℕ

def unsigned (t : Test) (a : Row) :=
  t.w 0 * a 0 + t.w 1 * a 1 + t.w 2 * a 2 + t.w 3 * a 3 + t.w 4 * a 4

def signed (t : Test) (a : Row) :=
  t.s 0 * a 0 + t.s 1 * a 1 + t.s 2 * a 2 + t.s 3 * a 3 + t.s 4 * a 4

/-- The primitive unit permits arbitrary even corrections. A deterministic
positive sign can only be used when there is no correction. -/
def Fits (t : Test) (a : Row) : Prop :=
  ∃ (p : ℚ) (k : ℤ), 0 < p ∧ p ≤ 1 ∧ (p = 1 → k = 0) ∧
    (2*p-1) * unsigned t a = 8 * ((signed t a + 2*k : ℤ) : ℚ)

def Check (t : Test) (a : Row) : Prop :=
  (0 < unsigned t a ∧ signed t a % 2 = 0) ∨ 8 < unsigned t a ∨
    (unsigned t a = 8 ∧ signed t a = 1)

instance (t : Test) (a : Row) : Decidable (Check t a) := by unfold Check; infer_instance

theorem Check.fits {t : Test} {a : Row} (h : Check t a) : Fits t a := by
  let S := signed t a
  let M := unsigned t a
  by_cases eq : M = 8 ∧ S = 1
  · exact ⟨1,0,by norm_num,le_rfl,fun _ => rfl,by
      rw [show unsigned t a = 8 from eq.1,show signed t a = 1 from eq.2]; norm_num⟩
  let q := S % 2
  let k := (q - S) / 2
  have q0 : 0 ≤ q := by unfold q; omega
  have e : signed t a + 2*k = q := by
    change S + 2*k = q
    unfold k q
    omega
  have lt : 8*q < (M : ℤ) := by
    change (0 < M ∧ S % 2 = 0) ∨ 8 < M ∨ (M = 8 ∧ S = 1) at h
    unfold q
    omega
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast q0
  have hm : 8*(q : ℚ) < M := by exact_mod_cast lt
  have mp : (0 : ℚ) < M := by linarith
  have sm : (8*(q : ℚ) + M)/(2*M) < 1 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℚ) < 2*M)]
    linarith
  refine ⟨(8*(q : ℚ) + M)/(2*M),k,div_pos (by linarith) (by linarith),
    sm.le,fun f => (sm.ne f).elim,?_⟩
  rw [e]
  change (2*((8*(q : ℚ) + M)/(2*M))-1) * M = 8*(q : ℚ)
  field_simp
  ring

def test : Fin 4 → Test :=
  ![⟨![1,1,1,1,4],![0,0,1,0,0]⟩,
    ⟨![3,1,1,1,2],![0,1,0,0,0]⟩,
    ⟨![2,2,1,1,2],![-1,0,0,1,1]⟩,
    ⟨![1,1,1,1,4],![-1,0,1,0,1]⟩]

theorem test_valid (j : Fin 4) : (test j).Valid := by
  fin_cases j <;> simp [Test.Valid,test,Fin.sum_univ_succ] <;> decide

/-- The fifth coordinate can have arbitrary positive primitive units
on the two opposite pairs. If it is invisible it imposes no condition. -/
def fifth (a b : ℕ) : Row := ![0,2*a,a,2*b,b]

theorem fifth_fits (j : Fin 4) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Fits (test j) (fifth a b) := by
  apply Check.fits
  fin_cases j <;> simp [Check,test,unsigned,signed,fifth] <;> omega

abbrev Axis := Fin 4

/-- x,u belong to the second high edge, y,v to the second low edge.
Each meets both of the first edges {0,2} and {1,3}. -/
def Cross (x y u v : Axis) : Prop :=
  x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v ∧ x.val % 2 ≠ u.val % 2

instance (x y u v : Axis) : Decidable (Cross x y u v) := by unfold Cross; infer_instance

def high (x u t : Axis) := if t = x then 1 else if t = u then 2 else 0
def low (y v t : Axis) := if t = y then 4 else if t = v then 2 else 0

/-- Half a unit of A suffices exactly at the high arrow coordinates. -/
def row (x y u v t : Axis) : Row :=
  let g := if t = 0 ∨ t = x then 1 else 2
  ![2/g, high 0 2 t / g, low 1 3 t / g, high x u t / g, low y v t / g]

private theorem census :
    ∀ x y u v : Axis, Cross x y u v →
      ∃ j, ∀ t, Check (test j) (row x y u v t) := by
  set_option maxHeartbeats 2000000 in
    decide +kernel

/-- A single comparison works at every visible coordinate. The choice of
weights is independent of the two units used on the fifth coordinate. -/
theorem simultaneous {x y u v : Axis} (h : Cross x y u v) :
    ∃ t : Test, t.Valid ∧ (∀ i, Fits t (row x y u v i)) ∧
      ∀ a b, 0 < a → 0 < b → Fits t (fifth a b) := by
  obtain ⟨j,hj⟩ := census x y u v h
  exact ⟨test j,test_valid j,fun i => (hj i).fits,fun _ _ => fifth_fits j⟩

variable {α : Type} [DecidableEq α] {V : Finset α} {F : Finset (Finset α)}

/-- Geometric input for a square of orbits. The two disjoint pairs
have been put into their three-orbit tables. The visible fifth axis,
if any, has two positive scales. The local witnesses must not combine
into a comparison on the five orbits. -/
def SquareData (V : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ z, {z} ∈ F → ∀ A B : Finset α, A.card = 2 → B.card = 2 →
    Disjoint A B → A ∪ B = V.erase z →
    (∀ a ∈ A, ∀ b ∈ B, ({a,b} : Finset α) ∈ F) →
    ∃ x y u v, Cross x y u v ∧ ∃ (visible : Prop) (a b : ℕ),
      (visible → 0 < a ∧ 0 < b) ∧
      ∀ t : Test, t.Valid → (∀ i, Fits t (row x y u v i)) →
        (visible → Fits t (fifth a b)) → False

theorem no_square (h : Rules V F) (hd : V.card = 5) (data : SquareData V F) :
    NoSquare F := by
  apply noSquare_of_exclusion h hd
  intro z hz A B ca cb d e all
  obtain ⟨x,y,u,v,c,_,_,_,pos,block⟩ := data z hz A B ca cb d e all
  obtain ⟨t,ht,rows,zfit⟩ := simultaneous c
  exact block t ht rows fun vis => zfit _ _ (pos vis).1 (pos vis).2

theorem six_from_local {K : Type*} [Field K] [CharZero K]
    (h : Rules V F) (hd : V.card = 6)
    (squares : ∀ v ∈ V, SquareData (V.erase v) (cut F v))
    (hc : ∀ z, {z} ∈ F → ∃ u : Finset α → K, PairComparisons (F.erase {z}) z u) :
    mass 6 F ≤ 96 := by
  apply six_bound_of_comparisons (K := K) h hd _ hc
  intro v hv
  exact no_square (cut_rules h v) (by rw [card_erase_of_mem hv,hd]) (squares v hv)


/-- Integer transfers between opposite signs on each orbit realize
the parity correction. The sign probability is shared by all five. -/
def Transfers (t : Test) (a : Row) : Prop :=
  ∃ (p : ℚ) (d : Fin 5 → ℤ), 0 < p ∧ p ≤ 1 ∧ (p = 1 → d = 0) ∧
    (2*p-1) * unsigned t a =
      8 * ((signed t a + 2*(∑ i, d i * a i) : ℤ) : ℚ)

theorem Fits.transfers {t : Test} {a : Row} (h : Fits t a)
    (unit : ∃ d : Fin 5 → ℤ, ∑ i, d i * a i = 1) : Transfers t a := by
  obtain ⟨p,k,hp,le,fixed,e⟩ := h
  obtain ⟨d,hd⟩ := unit
  refine ⟨p,fun i => k*d i,hp,le,fun eq => ?_,?_⟩
  · funext i; simp [fixed eq]
  · simp only [mul_assoc k, ← mul_sum, hd, mul_one]
    exact e

private theorem has_unit :
    ∀ x y u v : Axis, Cross x y u v → ∀ i, ∃ j, row x y u v i j = 1 := by
  set_option maxHeartbeats 2000000 in
    decide +kernel

theorem transfer_certificate {x y u v : Axis} (h : Cross x y u v) :
    ∃ t : Test, t.Valid ∧ (∀ i, Transfers t (row x y u v i)) ∧
      ∀ a b, 0 < a → 0 < b → Nat.Coprime a b → Transfers t (fifth a b) := by
  obtain ⟨t,ht,ordinary,z⟩ := simultaneous h
  refine ⟨t,ht,fun i => (ordinary i).transfers ?_,fun a b ha hb co =>
    (z a b ha hb).transfers ?_⟩
  · obtain ⟨j,hj⟩ := has_unit x y u v h i
    exact ⟨fun l => if j = l then 1 else 0,by simp [ite_mul,hj]⟩
  · refine ⟨![0,0,a.gcdA b,0,a.gcdB b],?_⟩
    have bez := Nat.gcd_eq_gcd_ab a b
    rw [co.gcd_eq_one, Nat.cast_one] at bez
    simp [Fin.sum_univ_succ, fifth]
    linarith

end Zakharov.Six.Signs.Square
