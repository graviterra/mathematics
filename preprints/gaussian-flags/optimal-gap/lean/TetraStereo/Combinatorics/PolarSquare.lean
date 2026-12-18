import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
The polar square rank certificate. The two columns of X have common image,
the two rows of Y have common kernel, and the matching in the last cell reverses.
All ranks are ordinary dimensions, before normalization.
-/

namespace Graviterra.PolarSquare

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

local notation "E" => Module.End ℚ V

noncomputable def rk (A : E) : ℕ := finrank ℚ (LinearMap.range A)

noncomputable def loss (A P : E) : ℕ := rk (A * P) + rk ((1 - P) * A)

def bracket (T A : E) : E := T*A - A*T

theorem rk_add (A B : E) : rk (A+B) ≤ rk A + rk B :=
  (Submodule.finrank_mono <| LinearMap.range_add_le A B).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [FiniteDimensional ℚ V] in
theorem rk_neg (B : E) : rk (-B) = rk B :=
  congrArg (fun S : Submodule ℚ V => finrank ℚ S) (LinearMap.range_neg B)

theorem rk_sub (A B : E) : rk (A-B) ≤ rk A + rk B := by
  have h := rk_add A (-B)
  rw [rk_neg] at h
  rw [sub_eq_add_neg]
  exact h


theorem rk_left (A B : E) : rk (A*B) ≤ rk A :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range B A)

theorem rk_right (A B : E) : rk (A*B) ≤ rk B := by
  change finrank ℚ (LinearMap.range (A.comp B)) ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

omit [FiniteDimensional ℚ V] in
theorem rk_four (A : E) : rk (4*A) = rk A := by
  have h : 4*A = (4:ℚ) • A := by
    rw [show (4:ℚ) = (↑(4:ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul,
        nsmul_eq_mul, Nat.cast_ofNat]
  rw [h, rk, LinearMap.range_smul _ _ (by norm_num)]
  rfl

theorem rank_bracket (A P T C : E) (ha : P*T=T) (hb : T*P=C*P) :
    rk (bracket T A - C*A) ≤ loss A P := by
  have hd : bracket T A - C*A =
      ((T-C)*((1-P)*A)) - (A*P)*T := by
    rw [← mul_assoc (T-C), mul_sub, mul_one, sub_mul T C P, hb, sub_self,
      sub_zero, mul_assoc A P, ha, bracket, sub_mul]
    abel
  rw [hd, loss, Nat.add_comm]
  exact (rk_sub _ _).trans <| Nat.add_le_add (rk_right _ _) (rk_left _ _)

theorem rank_zero (A P T : E) (ha : P*T=T) (hb : T*P=0) :
    rk (bracket T A) ≤ loss A P := by
  simpa using rank_bracket A P T 0 ha (by simpa using hb)

omit [FiniteDimensional ℚ V] in
theorem cell (X X' Y Y' : E) (h₀ : X*Y=Y*X) (h₁ : X'*Y'=Y'*X') :
    bracket (X+X') (Y-Y') = bracket (Y+Y') (X-X') := by
  simp only [bracket, add_mul, sub_mul, mul_add, mul_sub, h₀, h₁]
  abel

omit [FiniteDimensional ℚ V] in
theorem reverseCell (X X' Y Y' : E) (h₀ : X'*Y=Y*X') (h₁ : X*Y'=Y'*X) :
    bracket (X+X') (Y-Y') = -bracket (Y+Y') (X-X') := by
  simp only [bracket, add_mul, sub_mul, mul_add, mul_sub, h₀, h₁]
  abel

theorem square (A D B F P Q X Z Y W : E)
    (h₀₀ : bracket X A = bracket Y B)
    (h₀₁ : bracket Z A = bracket Y F)
    (h₁₀ : bracket X D = bracket W B)
    (h₁₁ : bracket Z D = -bracket W F)
    (ha : P*X=X) (hb : P*Z=Z) (hc : X*P=2*P) (hd : Z*P=2*P)
    (he : Q*(Y-W)=Y-W) (hf : (Y-W)*Q=0) :
    rk A ≤ loss A P + loss D P + (loss B Q + loss F Q) := by
  have hg : bracket (X+Z) A + bracket (Z-X) D =
      bracket (Y-W) B + bracket (Y-W) F := by
    calc
      _ = bracket X A + bracket Z A - bracket X D + bracket Z D := by
        simp only [bracket, add_mul, sub_mul, mul_add, mul_sub]
        abel
      _ = _ := by
        rw [h₀₀, h₀₁, h₁₀, h₁₁]
        simp only [bracket, sub_mul, mul_sub]
        abel
  have h₀ := rank_bracket A P (X+Z) 4 (by rw [mul_add, ha, hb])
    (by rw [add_mul, hc, hd]; noncomm_ring)
  have h₁ := rank_zero D P (Z-X) (by rw [mul_sub, hb, ha])
    (by rw [sub_mul, hd, hc, sub_self])
  have h₂ := rank_zero B Q (Y-W) he hf
  have h₃ := rank_zero F Q (Y-W) he hf
  have hid : 4*A = (bracket (Y-W) B + bracket (Y-W) F) -
      ((bracket (X+Z) A - 4*A) + bracket (Z-X) D) := by
    rw [← hg]; abel
  rw [← rk_four, hid, Nat.add_comm (loss A P + loss D P)]
  exact (rk_sub _ _).trans <| Nat.add_le_add
    ((rk_add _ _).trans (Nat.add_le_add h₂ h₃))
    ((rk_add _ _).trans (Nat.add_le_add h₀ h₁))

/-- The only inputs are common image/kernel and eight commutations. -/
theorem polarSquare (X Z X' Z' Y W Y' W' P Q : E)
    (h₀₀ : X*Y=Y*X) (h₀₀' : X'*Y'=Y'*X')
    (h₀₁ : Z*Y=Y*Z) (h₀₁' : Z'*Y'=Y'*Z')
    (h₁₀ : X*W=W*X) (h₁₀' : X'*W'=W'*X')
    (h₁₁ : Z'*W=W*Z') (h₁₁' : Z*W'=W'*Z)
    (hx : P*X=X ∧ X*P=P) (hx' : P*X'=X' ∧ X'*P=P)
    (hz : P*Z=Z ∧ Z*P=P) (hz' : P*Z'=Z' ∧ Z'*P=P)
    (hk : Q*(Y+Y'-(W+W'))=Y+Y'-(W+W'))
    (hn : (Y+Y'-(W+W'))*Q=0) :
    rk (Y-Y') ≤ loss (Y-Y') P + loss (W-W') P + (loss (X-X') Q + loss (Z-Z') Q) := by
  exact square _ _ _ _ _ _ _ _ _ _ (cell _ _ _ _ h₀₀ h₀₀') (cell _ _ _ _ h₀₁ h₀₁')
    (cell _ _ _ _ h₁₀ h₁₀') (reverseCell _ _ _ _ h₁₁ h₁₁')
    (by rw [mul_add, hx.1, hx'.1]) (by rw [mul_add, hz.1, hz'.1])
    (by rw [add_mul, hx.2, hx'.2, two_mul]) (by rw [add_mul, hz.2, hz'.2, two_mul])
    hk hn

#print axioms polarSquare

local notation "im" => LinearMap.range

omit [FiniteDimensional ℚ V] in
theorem supPrune (A B : E) : im A ⊔ im B = im A ⊔ im (A-B) := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, rfl⟩
    have h := Submodule.sub_mem (im A ⊔ im (A-B))
      (Submodule.mem_sup_left (show A x ∈ im A from ⟨x, rfl⟩))
      (Submodule.mem_sup_right (show (A-B) x ∈ im (A-B) from ⟨x, rfl⟩))
    simpa only [LinearMap.sub_apply, sub_sub_cancel] using h
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.sub_mem (im A ⊔ im B)
      (Submodule.mem_sup_left (show A x ∈ im A from ⟨x, rfl⟩))
      (Submodule.mem_sup_right (show B x ∈ im B from ⟨x, rfl⟩))

omit [FiniteDimensional ℚ V] in
theorem fixes {A : E} (h : A*A=A) {x : V} (hx : x ∈ im A) : A x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact DFunLike.congr_fun h y

theorem splitDim (P : E) (S : Submodule ℚ V) (hp : P*P=P)
    (hs : ∀ x ∈ S, P x = 0) : finrank ℚ (im P ⊔ S : Submodule ℚ V) =
      rk P + finrank ℚ S := by
  have hd : im P ⊓ S = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (fixes hp hx.1).symm.trans (hs x hx.2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (im P) S
  rw [hd, finrank_bot, add_zero] at h
  exact h

theorem pairDim (A B : E) (ha : A*A=A) (hab : A*B=A) :
    finrank ℚ (im A ⊔ im B : Submodule ℚ V) = rk A + rk (A-B) := by
  rw [supPrune]
  apply splitDim _ _ ha
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun (show A*(A-B)=0 by rw [mul_sub, ha, hab, sub_self]) x

theorem pairInf (A B : E) (hb : B*B=B) (hba : B*A=B) :
    rk (A-B) + finrank ℚ (im A ⊓ im B : Submodule ℚ V) = rk A := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (im A) (im B)
  have d := pairDim B A hb hba
  rw [sup_comm, ← neg_sub A B, rk_neg] at d
  rw [d] at h
  unfold rk at *
  omega

omit [FiniteDimensional ℚ V] in
theorem restrictImage (A P : E) (ha : A*A=A) (hp : P*P=P) (h : P*(A*P)=A*P) :
    im (A*P) = im A ⊓ im P := by
  apply le_antisymm
  · refine le_inf (LinearMap.range_comp_le_range P A) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(A*P) x, DFunLike.congr_fun h x⟩
  · intro x hx
    exact ⟨x, show A (P x) = x by rw [fixes hp hx.2, fixes ha hx.1]⟩

theorem restrictDiff (A B P : E) (ha : A*A=A) (hb : B*B=B)
    (hba : B*A=B) (hp : P*P=P) (hu : P*(A*P)=A*P) (hv : P*(B*P)=B*P) :
    rk ((A-B)*P) + finrank ℚ ((im A ⊓ im P) ⊓ (im B ⊓ im P) : Submodule ℚ V) =
      finrank ℚ (im A ⊓ im P : Submodule ℚ V) := by
  rw [sub_mul, ← restrictImage A P ha hp hu, ← restrictImage B P hb hp hv]
  apply pairInf
  · rw [mul_assoc B P, hv, ← mul_assoc, hb]
  · rw [mul_assoc B P, hu, ← mul_assoc, hba]

omit [FiniteDimensional ℚ V] in
theorem pruneP (A P : E) : im P ⊔ im A = im P ⊔ im ((1-P)*A) := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, rfl⟩
    have h := Submodule.add_mem (im P ⊔ im ((1-P)*A))
      (Submodule.mem_sup_left (show P (A x) ∈ im P from ⟨A x, rfl⟩))
      (Submodule.mem_sup_right (show ((1-P)*A) x ∈ im ((1-P)*A) from ⟨x, rfl⟩))
    simpa only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
      add_sub_cancel] using h
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.sub_mem (im P ⊔ im A)
      (Submodule.mem_sup_right (show A x ∈ im A from ⟨x, rfl⟩))
      (Submodule.mem_sup_left (show P (A x) ∈ im P from ⟨A x, rfl⟩))

theorem quotientDiff (A B P : E) (ha : A*A=A) (hab : A*B=A) (hp : P*P=P)
    (hu : P*(A*P)=A*P) :
    finrank ℚ (im P ⊔ im A ⊔ im B : Submodule ℚ V) =
    finrank ℚ (im P ⊔ im A : Submodule ℚ V) + rk ((1-P)*(A-B)) := by
  have he : (1-P)*A*P=0 := by
    rw [mul_assoc, sub_mul, one_mul, hu, sub_self]
  have hf : ∀ (D : E) (x : V), x ∈ im ((1-P)*D) → P x = 0 := by
    rintro D _ ⟨x, rfl⟩
    exact DFunLike.congr_fun
      (show P*((1-P)*D)=0 by rw [← mul_assoc, mul_sub, mul_one, hp, sub_self, zero_mul]) x
  have hs : finrank ℚ (im P ⊔ im A : Submodule ℚ V) = rk P + rk ((1-P)*A) := by
    rw [pruneP]
    exact splitDim P _ hp (hf A)
  have ht : im P ⊔ im A ⊔ im B = im P ⊔ (im ((1-P)*A) ⊔ im ((1-P)*B)) := by
    rw [pruneP A P, sup_right_comm, pruneP B P, sup_right_comm, sup_assoc]
  rw [hs, ht, splitDim P _ hp, pairDim ((1-P)*A) ((1-P)*B), mul_sub (1-P), add_assoc]
  · rw [← mul_assoc, mul_sub, mul_one, he, sub_zero, mul_assoc, ha]
  · rw [← mul_assoc, mul_sub, mul_one, he, sub_zero, mul_assoc, hab]
  · intro x hx
    obtain ⟨a, h₁, b, h₂, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hf A _ h₁, hf B _ h₂, add_zero]

/-- The two directed threshold discrepancies on a binary line.
The first counts the top-cut loss, the second the middle-cut loss. -/
noncomputable def lineLoss (A B P : E) : ℕ :=
  (finrank ℚ (im A ⊓ im P : Submodule ℚ V) -
    finrank ℚ ((im A ⊓ im P) ⊓ (im B ⊓ im P) : Submodule ℚ V)) +
  (finrank ℚ (im P ⊔ im A ⊔ im B : Submodule ℚ V) -
    finrank ℚ (im P ⊔ im A : Submodule ℚ V))

theorem lineLoss_eq (A B P : E) (ha : A*A=A) (hb : B*B=B)
    (hab : A*B=A) (hba : B*A=B) (hp : P*P=P)
    (hu : P*(A*P)=A*P) (hv : P*(B*P)=B*P) :
    lineLoss A B P = loss (A-B) P := by
  have h := restrictDiff A B P ha hb hba hp hu hv
  have k := quotientDiff A B P ha hab hp hu
  unfold lineLoss loss
  omega

omit [FiniteDimensional ℚ V] in
theorem complement (P Q : E) (h : P*Q=Q) :
    (1-P)*(1-Q)=1-P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h]
  abel

omit [FiniteDimensional ℚ V] in
theorem stable (A P R : E) (hp : P*R=R) (hr : R*P=P) (hc : R*A=A*R) :
    P*(A*P)=A*P := by
  have h : R*(A*P)=A*P := by rw [← mul_assoc, hc, mul_assoc, hr]
  calc
    _ = P*(R*(A*P)) := by rw [h]
    _ = _ := by rw [← mul_assoc, hp, h]

/-- A square of oppositely polarized projections, with a reversed final matching. -/
structure Cuts (V : Type*) [AddCommGroup V] [Module ℚ V] where
  x : Bool → Bool → Module.End ℚ V
  y : Bool → Bool → Module.End ℚ V
  commonImage : ∀ i e j f, x i e * x j f = x j f
  commonKernel : ∀ i e j f, y i e * y j f = y i e
  firstCol : ∀ i e, x false e * y i e = y i e * x false e
  firstRow : ∀ j f, x j f * y false f = y false f * x j f
  finalCell : ∀ e, x true (!e) * y true e = y true e * x true (!e)

namespace Cuts

variable (G : Cuts V)

def P : E := G.x false false
def Q : E := 1 - G.y false false

noncomputable def row (i : Bool) := lineLoss (G.y i false) (G.y i true) G.P
noncomputable def col (j : Bool) := lineLoss (1-G.x j false) (1-G.x j true) G.Q

noncomputable def mass : ℕ :=
  rk (G.y false false) -
    finrank ℚ (im (G.y false false) ⊓ im (G.y false true) : Submodule ℚ V)

theorem row_eq (i : Bool) :
    G.row i = loss (G.y i false - G.y i true) G.P := by
  refine lineLoss_eq _ _ _ (G.commonKernel ..) (G.commonKernel ..)
    (G.commonKernel ..) (G.commonKernel ..) (G.commonImage ..) ?_ ?_
  · exact stable _ _ (G.x false false) (G.commonImage ..) (G.commonImage ..)
      (G.firstCol i false)
  · exact stable _ _ (G.x false true) (G.commonImage ..) (G.commonImage ..)
      (G.firstCol i true)

omit [FiniteDimensional ℚ V] in
theorem colStable (j e : Bool) :
    G.Q*((1-G.x j e)*G.Q)=(1-G.x j e)*G.Q := by
  apply stable _ _ (1-G.y false e)
  · unfold Q
    rw [sub_mul, one_mul, mul_sub, mul_one, G.commonKernel, sub_self, sub_zero]
  · unfold Q
    rw [sub_mul, one_mul, mul_sub, mul_one, G.commonKernel, sub_self, sub_zero]
  · simp only [sub_mul, mul_sub, one_mul, mul_one, G.firstRow]
    abel

theorem col_eq (j : Bool) :
    G.col j = loss (G.x j false - G.x j true) G.Q := by
  have h := lineLoss_eq _ _ G.Q
    (complement _ _ (G.commonImage j false j false))
    (complement _ _ (G.commonImage j true j true))
    (complement _ _ (G.commonImage ..)) (complement _ _ (G.commonImage ..))
    (complement _ _ (G.commonKernel false false false false))
    (G.colStable j false) (G.colStable j true)
  unfold col
  rw [h, show (1-G.x j false)-(1-G.x j true) = -(G.x j false - G.x j true) by abel,
    loss, neg_mul, mul_neg, rk_neg, rk_neg]
  rfl

theorem mass_eq : G.mass = rk (G.y false false - G.y false true) := by
  have h := pairInf (G.y false false) (G.y false true)
    (G.commonKernel ..) (G.commonKernel ..)
  unfold mass
  omega

/-- Four line discrepancies forced by one incident point-line pair. -/
theorem total : G.mass ≤ G.row false + G.row true + (G.col false + G.col true) := by
  rw [G.mass_eq, G.row_eq, G.row_eq, G.col_eq, G.col_eq]
  apply polarSquare
  · exact G.firstCol false false
  · exact G.firstCol false true
  · exact G.firstRow true false
  · exact G.firstRow true true
  · exact G.firstCol true false
  · exact G.firstCol true true
  · exact G.finalCell false
  · exact G.finalCell true
  · exact ⟨G.commonImage .., G.commonImage ..⟩
  · exact ⟨G.commonImage .., G.commonImage ..⟩
  · exact ⟨G.commonImage .., G.commonImage ..⟩
  · exact ⟨G.commonImage .., G.commonImage ..⟩
  · unfold Q
    simp only [sub_mul, mul_sub, mul_add, one_mul, G.commonKernel]
    abel
  · unfold Q
    simp only [mul_sub, sub_mul, add_mul, mul_one, G.commonKernel]
    abel

/-- If the variance-normalized line errors are all at most D, then D ≥ 1/2.
The mass in ambient dimension n is n*q*(1-q) at independent high cuts of bias q.
These inequalities use raw, unnormalized dimensions. -/
theorem half (D : ℚ) (hm : 0 < G.mass)
    (hr : ∀ i, 2 * (G.row i : ℚ) ≤ D * G.mass)
    (hc : ∀ j, 2 * (G.col j : ℚ) ≤ D * G.mass) : 1/2 ≤ D := by
  have ht : (G.mass : ℚ) ≤ (G.row false : ℚ) + G.row true +
      ((G.col false : ℚ) + G.col true) := by exact_mod_cast G.total
  have hm' : 0 < (G.mass : ℚ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ hm'
  linarith only [ht, hr false, hr true, hc false, hc true]

#print axioms half
end Cuts

/-- Upper cuts for the count of high readings in a pair. -/
def topCut (A P : E) := im A ⊓ im P
def midCut (A P : E) := im P ⊔ im A

noncomputable def dimQ (S : Submodule ℚ V) : ℚ := finrank ℚ S

/-- Rank pairing of the uncentered 0,1,2 counts using all four intersections. -/
noncomputable def countPair (A B P : E) : ℚ :=
  dimQ (topCut A P ⊓ topCut B P) + dimQ (topCut A P ⊓ midCut B P) +
  dimQ (midCut A P ⊓ topCut B P) + dimQ (midCut A P ⊓ midCut B P)

/-- Scaling a score of variance q*(1-q) to variance one multiplies
the dimension-weighted squared count difference by 1/m, m = n*q*(1-q).
Centering cancels from the difference. -/
noncomputable def cost (A B P : E) (m : ℕ) :=
  (countPair A A P + countPair B B P - 2 * countPair A B P) / m

def equalCounts (A B P : E) : Prop :=
  finrank ℚ (topCut A P) = finrank ℚ (topCut B P) ∧
  finrank ℚ (midCut A P) = finrank ℚ (midCut B P)

omit [FiniteDimensional ℚ V] in
theorem countPair_eq (A B P : E) : countPair A B P =
    dimQ (topCut A P ⊓ topCut B P) + dimQ (topCut A P) +
      dimQ (topCut B P) + dimQ (midCut A P ⊓ midCut B P) := by
  have h : ∀ (U W : E), topCut U P ≤ midCut W P := fun _ _ =>
    le_trans inf_le_right le_sup_left
  rw [countPair, inf_eq_left.mpr (h A B), inf_eq_right.mpr (h B A)]

theorem cost_eq (A B P : E) (m : ℕ) (h : equalCounts A B P) :
    cost A B P m = 2 * lineLoss A B P / m := by
  have h₁ : finrank ℚ (topCut A P ⊓ topCut B P : Submodule ℚ V) ≤
      finrank ℚ (topCut A P) := Submodule.finrank_mono inf_le_left
  have h₂ : finrank ℚ (midCut A P) ≤ finrank ℚ (midCut A P ⊔ midCut B P : Submodule ℚ V) :=
    Submodule.finrank_mono le_sup_left
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (midCut A P) (midCut B P)
  have h₄ : im P ⊔ im A ⊔ im B = midCut A P ⊔ midCut B P := by
    unfold midCut
    rw [← sup_assoc, sup_right_comm (im P) (im A) (im P), sup_idem]
  rw [cost, countPair_eq, countPair_eq, countPair_eq, inf_idem, inf_idem,
      inf_idem, inf_idem, lineLoss, h₄]
  apply congrArg (fun x : ℚ => x / m)
  unfold dimQ
  change _ = 2 * (↑((finrank ℚ (topCut A P) -
    finrank ℚ (topCut A P ⊓ topCut B P : Submodule ℚ V)) +
    (finrank ℚ (midCut A P ⊔ midCut B P : Submodule ℚ V) -
    finrank ℚ (midCut A P))) : ℚ)
  rw [Nat.cast_add, Nat.cast_sub h₁, Nat.cast_sub h₂]
  have hg : (finrank ℚ (midCut A P ⊔ midCut B P : Submodule ℚ V) : ℚ) +
      finrank ℚ (midCut A P ⊓ midCut B P : Submodule ℚ V) =
      (finrank ℚ (midCut A P) : ℚ) + finrank ℚ (midCut B P) := by exact_mod_cast h₃
  rw [h.1, h.2]
  rw [h.2] at hg
  linarith only [hg]

namespace Cuts
variable (G : Cuts V)

/-- The sum of four variance-normalized binary pair-total errors is ≥ 2.
Input dimensions are unnormalized, including the independent mass n*q*(1-q).
The two equal-count conditions follow from independence and common marginals. -/
theorem two (hm : 0 < G.mass)
    (hr : ∀ i, equalCounts (G.y i false) (G.y i true) G.P)
    (hc : ∀ j, equalCounts (1-G.x j false) (1-G.x j true) G.Q) :
    2 ≤ cost (G.y false false) (G.y false true) G.P G.mass +
        cost (G.y true false) (G.y true true) G.P G.mass +
       (cost (1-G.x false false) (1-G.x false true) G.Q G.mass +
        cost (1-G.x true false) (1-G.x true true) G.Q G.mass) := by
  rw [cost_eq _ _ _ _ (hr false), cost_eq _ _ _ _ (hr true),
      cost_eq _ _ _ _ (hc false), cost_eq _ _ _ _ (hc true),
      ← add_div, ← add_div, ← add_div, le_div_iff₀ (by exact_mod_cast hm : 0 < (G.mass : ℚ))]
  have ht : (G.mass : ℚ) ≤ (G.row false : ℚ) + G.row true +
      ((G.col false : ℚ) + G.col true) := by exact_mod_cast G.total
  unfold row col at ht
  linarith only [ht]

#print axioms two
end Cuts
end Graviterra.PolarSquare
