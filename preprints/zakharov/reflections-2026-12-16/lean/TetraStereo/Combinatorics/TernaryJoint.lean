import TetraStereo.Combinatorics.TernaryFrontier

/-! # Simultaneous reflection about any finite collection of private sites -/
namespace Zakharov.Lattice.Ternary.Joint
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B : Finset (Fin n)}
  {x y q : Pt} {S T : Finset (Space 3 5)} {Q : Finset Pt}

/-- No uniqueness hypothesis on q. -/
theorem forced_face (hq : Site b F q)
    (ha : Represents b A x) (hb : Represents b B y)
    (he : turn3 q (point 3 x) = point 3 y) : A ⊆ F ∧ B ⊆ F := by
  let z (l : Fin 5) := (q l + x l + y l) / 3
  have eq (l) : q l + x l + y l = 3 * z l := by
    have cast : ((q l + x l + y l : ℤ) : ZMod 3) = 0 := by
      simp only [Int.cast_add]
      have h : -(q l : ZMod 3) - x l = y l := congrFun he l
      rw [←h]
      ring
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cast
    exact (Int.mul_ediv_cancel' d).symm
  obtain ⟨I,hI,_,only⟩ := hq.private_support
  have rep := triple_rep hI ha hb eq
  obtain ⟨G,hG,sub⟩ := (show Viable b (I ∪ A ∪ B) from ⟨z,rep⟩).extend
  have i : I ⊆ I ∪ A ∪ B := subset_union_left.trans subset_union_left
  rw [only G (mem_peaks.mp hG) (i.trans sub)] at sub
  exact ⟨(union_subset_iff.mp (union_subset_iff.mp sub).1).2,(union_subset_iff.mp sub).2⟩

noncomputable def denied (Q : Finset Pt) (T : Finset (Space 3 5)) :=
  Q.biUnion fun q => T.image (turn3 q)

def Occupied (b : Fin 5 → Row (Fin n)) (S : Finset (Space 3 5)) :=
  ∀ r ∈ S, ∃ y B, Represents b B y ∧ point 3 y = r

def Exterior (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n)) (T : Finset (Space 3 5)) :=
  ∀ r ∈ T, ∃ x A, Represents b A x ∧ ¬ A ⊆ F ∧ point 3 x = r

theorem joint_disjoint (hq : ∀ q ∈ Q, Site b F q)
    (ht : Exterior b F T) (hs : Occupied b S) :
    Disjoint S (denied Q T) := by
  refine disjoint_left.mpr ?_
  intro r hr hd
  obtain ⟨q,mem,h⟩ := mem_biUnion.mp hd
  obtain ⟨t,mt,et⟩ := mem_image.mp h
  obtain ⟨x,A,ha,no,ex⟩ := ht t mt
  obtain ⟨y,B,hb,ey⟩ := hs r hr
  exact no (forced_face (hq q mem) ha hb (by rw [ex,ey,et])).1

theorem joint_bound (hq : ∀ q ∈ Q, Site b F q)
    (ht : Exterior b F T) (hs : Occupied b S) :
    S.card + (denied Q T).card ≤ 243 := by
  rw [←card_union_of_disjoint (joint_disjoint hq ht hs)]
  simpa only [Space,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    using card_le_univ (S ∪ denied Q T)

variable {α β : Type} {I : Finset α} {J : Finset β}
  {c t h w v g e b' : α → ℤ} {s p : β → ℤ} {N U : ℤ}

structure Counts (I : Finset α) (J : Finset β)
    (c t h w v g e b' : α → ℤ) (s p : β → ℤ) (N U : ℤ) : Prop where
  outside : 90 ≤ N
  colors : (J.card : ℤ) + ∑ i ∈ I, c i ≤ 27
  total : (∑ j ∈ J, s j) + ∑ i ∈ I, t i = N
  perColor : ∀ j ∈ J, s j * (s j-1) ≤ 2*p j
  incidence : 2*N-2*J.card-(∑ i ∈ I, t i)+(∑ i ∈ I, g i)-(∑ i ∈ I, e i) ≤ 31*I.card
  correction : ∀ i ∈ I, 0 ≤ 2*c i - t i + g i - e i
  price : ∀ i ∈ I, 26 ≤ 36*c i-11*t i+2*b' i-2*h i+6*(w i+v i)
  /-- The squared deviations may be spent once on exact-pair conflicts. -/
  paid : 12*N+2*(∑ j ∈ J, p j)+2*(∑ i ∈ I, b' i)-2*(∑ i ∈ I, h i)+
    6*((∑ i ∈ I, w i)+(∑ i ∈ I, v i)) ≤ 12*U + ∑ j ∈ J, (s j-6)^2

theorem exterior_lower (L : Counts I J c t h w v g e b' s p N U) :
    5 ≤ (I.card : ℤ) ∧ 23*N-36*(27:ℤ)+26*I.card ≤ 12*U := by
  have inc := sum_le_sum (s:=I) L.correction
  have price := sum_le_sum (s:=I) L.price
  have tangent (j) (hj : j ∈ J) : 11*s j-36+(s j-6)^2 ≤ 2*p j := by
    nlinarith [L.perColor j hj, sq_nonneg (s j-6)]
  have pairs := sum_le_sum (s:=J) tangent
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    at inc price pairs
  have a := L.colors
  have b := L.total
  have u := L.outside
  have i := L.incidence
  have y := L.paid
  constructor <;> omega

/-- If a dense layer exists either it has high total incidence or a parallel
carrier leaves too few residues for the old points outside both faces. -/
theorem full_rank_exclusion (L : Counts I J c t h w v g e b' s p N U)
    (cap : U ≤ 105)
    (dense : 103 ≤ U → ∃ a : ℤ, 79 ≤ a ∧
        (3*a ≤ 27*I.card ∨ N-31-5*((I.card:ℤ)-1) ≤ 24+81-a)) : False := by
  obtain ⟨m,cost⟩ := exterior_lower L
  have hN := L.outside
  obtain ⟨a,la,inc⟩ := dense (by omega)
  omega

/-- Even a single reflection reserves the entire set of private residues. -/
theorem private_budget (hq : ∀ q ∈ Q, Site b F q) (ne : Q.Nonempty)
    (ht : Exterior b F T) : 2*T.card + (Q.image (point 3)).card ≤ 243 := by
  have hs : Occupied b (T ∪ Q.image (point 3)) := by
    intro r hr
    rcases mem_union.mp hr with t|i
    · obtain ⟨x,A,ha,_,he⟩ := ht r t
      exact ⟨x,A,ha,he⟩
    · obtain ⟨q,h,rfl⟩ := mem_image.mp i
      obtain ⟨I,hI,_⟩ := (hq q h).private_support
      exact ⟨q,I,hI,rfl⟩
  have dis : Disjoint T (Q.image (point 3)) := by
    refine disjoint_left.mpr ?_
    intro r hr hi
    obtain ⟨q,h,rfl⟩ := mem_image.mp hi
    apply disjoint_left.mp (joint_disjoint hq ht hs) (mem_union_left _ hr)
    exact mem_biUnion.mpr ⟨q,h,mem_image.mpr ⟨_,hr,turn3_self q⟩⟩
  have z := joint_bound hq ht hs
  rw [card_union_of_disjoint dis] at z
  obtain ⟨q,h⟩ := ne
  have sub : T.image (turn3 q) ⊆ denied Q T :=
    fun _ hi => mem_biUnion.mpr ⟨q,h,hi⟩
  have lower := card_le_card sub
  rw [card_image_of_injective _ (turn3_twice q).injective] at lower
  omega

/-- Dimension three in real space, when the selected face has at most twenty
old vertices. Four private binary colors suffice in this estimate. -/
theorem small_carrier_exclusion (hq : ∀ q ∈ Q, Site b F q) (ne : Q.Nonempty)
    (ht : Exterior b F T) (two : 2 ≤ (Q.image (point 3)).card)
    (m : ℤ) (hn : 101 ≤ N) (inc : 2*N - 56 ≤ 31*m)
    (price : 23*N - 36*28 + 26*m ≤ 12*(T.card : ℤ)) : False := by
  have z := private_budget hq ne ht
  omega

/-- A price and the admissible payment on the same row. -/
theorem credit_floor (p v : ℤ)
    (row : (v = -5 ∧ 56 ≤ p) ∨ (v = -4 ∧ 50 ≤ p) ∨ (v = -3 ∧ 30 ≤ p) ∨
      (v = -2 ∧ 32 ≤ p) ∨ (v = -1 ∧ 27 ≤ p) ∨ (v = 0 ∧ 39 ≤ p) ∨
      (1 ≤ v ∧ 26 ≤ p)) : -6 ≤ p+12*v := by omega

/-- For a carrier on the dense layer, combine the other prices with their
weak payments before dropping any terms. The omitted carrier costs 26. -/
theorem remaining_credit (R : Finset α) (P V : α → ℤ)
    (budget : 1098 + 26 + ∑ i ∈ R, P i ≤ 12*U)
    (floor : ∀ i ∈ R, -6 ≤ P i + 12*V i) :
    1124-6*(R.card : ℤ)-12*U ≤ 12*∑ i ∈ R, V i := by
  have f := sum_le_sum (s:=R) floor
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at f
  omega

/-- Numerical contradiction for rank loss. The geometry supplying the
incidence estimate, split-layer expansion and the alternatives is separate. -/
theorem rank_drop_exclusion (L : Counts I J c t h w v g e b' s p N U)
    (sharp : 3*(3*N-5*27)+14*I.card ≤ 93*I.card)
    (cap : U ≤ 112)
    (dense : 105 ≤ U → ∃ a : ℤ, U-34 ≤ a ∧ (107 ≤ U → U-32 ≤ a) ∧
      ((3*a ≤ 27*I.card ∧ (73 ≤ a → 4*a ≤ 27*I.card)) ∨
       (∃ V : ℤ, 1124-6*((I.card:ℤ)-1)-12*U ≤ 12*V ∧
         N-31+V ≤ U-(2*a-81)))) : False := by
  obtain ⟨_,cost⟩ := exterior_lower L
  have hN := L.outside
  obtain ⟨a,la,lb,inc⟩ := dense (by omega)
  rcases inc with i|⟨V,cost',upper⟩ <;> omega

assert_kernel_only private_budget
assert_kernel_only small_carrier_exclusion
assert_kernel_only credit_floor
assert_kernel_only remaining_credit
assert_kernel_only rank_drop_exclusion
#print axioms rank_drop_exclusion
assert_kernel_only forced_face
assert_kernel_only joint_disjoint
assert_kernel_only joint_bound
assert_kernel_only exterior_lower
assert_kernel_only full_rank_exclusion
#print axioms joint_bound
#print axioms full_rank_exclusion
end Zakharov.Lattice.Ternary.Joint
