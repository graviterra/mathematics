import TetraStereo.Combinatorics.FaceCarrier

/-! Intrinsic lattice membership is tested only on the smallest face.
The labels of a hollow configuration must be distinct vertices. -/
namespace Zakharov.Geometric
open Finset
open scoped Classical
variable {n d : ℕ} {X : Points n d} {A : Configuration (Fin n) d}

structure LatticePoint (X : Points n d) (q : Fin d → ℚ) where
  terms : Type
  [finite : Fintype terms]
  site : terms → Fin n
  localSite : ∀ t, OnFace X q (site t)
  coeff : terms → ℤ
  one : ∑ t, coeff t = 1
  value : ∀ j, ∑ t, (coeff t : ℚ) * X (site t) j = q j

attribute [instance] LatticePoint.finite

def Hollow (X : Points n d) : Prop :=
  ∀ q, LatticePoint X q → ∀ i k, OnFace X q i → OnFace X q k → i = k

noncomputable def vertexMax (d : ℕ) : ℕ :=
  sSup {n | ∃ X : Points n d, Hollow X}

theorem clear (X : Points n d) :
    ∃ (D : ℚ) (A : Configuration (Fin n) d), 0 < D ∧ ∀ i j, (A i j : ℚ) = D * X i j := by
  let den (p : Fin n × Fin d) := (X p.1 p.2).den
  let D := ∏ p, den p
  have pos : 0 < D := prod_pos fun _ _ => Rat.den_pos _
  have dvd (i j) : (X i j).den ∣ D := dvd_prod_of_mem den (mem_univ (i,j))
  choose f hf using dvd
  refine ⟨D,fun i j => (X i j).num * (f i j : ℤ),by exact_mod_cast pos,fun i j => ?_⟩
  have hd : ((X i j).den : ℚ) ≠ 0 := by exact_mod_cast (X i j).den_ne_zero
  have he := (div_eq_iff hd).mp (X i j).num_div_den
  rw [Int.cast_mul,Int.cast_natCast,hf i j,Nat.cast_mul,he]
  ring

variable {D : ℚ}

theorem of_unit (scale : ∀ i j, (A i j : ℚ) = D * X i j) (unit : UnitConfig A) :
    Hollow X := by
  intro q P i k hi hk
  by_contra neq
  let I := Subtype (OnFace X q)
  have every (t : I) := onFace_iff.mp t.property
  choose m u bal has using every
  let J := Σ t : I, Fin (m t)
  let left (t : J) := u t.1 t.2
  have onto (a) (ha : OnFace X q a) : ∃ j, left j = a := by
    obtain ⟨j,hj⟩ := has ⟨a,ha⟩
    exact ⟨⟨⟨a,ha⟩,j⟩,hj⟩
  have mix : ∃ b c, left b ≠ left c := by
    obtain ⟨a,ea⟩ := onto i hi
    obtain ⟨b,eb⟩ := onto k hk
    exact ⟨a,b,by rwa [ea,eb]⟩
  let y (j : Fin d) := ∑ t, P.coeff t * A (P.site t) j
  have ey (j) : (y j : ℚ) = D * q j := by
    unfold y
    rw [Int.cast_sum,← P.value j,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [Int.cast_mul,scale]
    ring
  have balance (j) : ∑ t, (A (left t) j - y j) = 0 := by
    have eq : ∑ t, ((A (left t) j : ℚ) - y j) = 0 := by
      simp only [scale,ey,← mul_sub,← mul_sum]
      have zero : ∑ t, (X (left t) j - q j) = 0 := by
        unfold left
        rw [Fintype.sum_sigma]
        exact sum_eq_zero fun t _ => bal t j
      rw [zero,mul_zero]
    exact_mod_cast eq
  obtain ⟨w,hw,_⟩ := Family.balanced_comparison left mix balance P.site
    (fun t => onto _ (P.localSite t)) P.coeff P.one (fun _ => rfl)
  exact unit w hw.1

theorem to_unit (pos : 0 < D) (scale : ∀ i j, (A i j : ℚ) = D * X i j)
    (h : Hollow X) : UnitConfig A := by
  intro w agree
  let q (j : Fin d) := ∑ t, (w.coeff t : ℚ) * X (w.right t) j
  have bal (j) : ∑ t, (X (w.left t) j - q j) = 0 := by
    have e : ∑ t, (A (w.left t) j : ℚ) =
        (w.len : ℚ) * ∑ t, (w.coeff t : ℚ) * A (w.right t) j := by
      have hj := agree j
      unfold Comparison.agrees at hj
      exact_mod_cast hj
    have eq : ∑ t, (w.coeff t : ℚ) * A (w.right t) j = D * q j := by
      unfold q
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [scale]
      ring
    rw [eq] at e
    simp only [scale,← mul_sum] at e
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_eq_zero]
    apply mul_left_cancel₀ pos.ne'
    exact e.trans (by ring)
  have face (t) : OnFace X q (w.left t) :=
    onFace_iff.mpr ⟨w.len,w.left,bal,t,rfl⟩
  let P : LatticePoint X q :=
    ⟨w.terms,w.right,fun t => by obtain ⟨j,hj⟩ := w.support t; rw [← hj];exact face j,
      w.coeff,w.mass,fun _ => rfl⟩
  obtain ⟨i,k,mixed⟩ := w.mixed
  exact mixed (h q P _ _ (face i) (face k))

theorem vertex_sizes (d : ℕ) :
    {n | ∃ X : Points n d, Hollow X} = lSizes d := by
  ext n
  constructor
  · rintro ⟨X,h⟩
    obtain ⟨D,A,pos,scale⟩ := clear X
    exact ⟨A,to_unit pos scale h⟩
  · rintro ⟨A,h⟩
    exact ⟨fun i j => (A i j : ℚ),of_unit (D:=1) (fun _ _ => (one_mul _).symm) h⟩

theorem vertexMax_eq (d : ℕ) : vertexMax d = L d := by
  unfold vertexMax L
  rw [vertex_sizes]

assert_kernel_only clear
assert_kernel_only of_unit
assert_kernel_only to_unit
assert_kernel_only vertex_sizes
assert_kernel_only vertexMax_eq
end Zakharov.Geometric
