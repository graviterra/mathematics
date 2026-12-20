import TetraStereo.Combinatorics.RealCharts

/-! Simultaneous label renamings that preserve finite term ranks act on
all arities of the completed family. The action is defined on the actual
distinguished subspaces by descending an isometry of Cauchy codes. -/
namespace Graviterra.RankForcing
open Filter RationalPoints
variable {Λ : Type} {n m : ℕ}

namespace Term

/-- Rename just the labels. Matrix coefficients and coordinate order
are unchanged. -/
def rename (σ : Equiv.Perm Λ) : ∀ {n}, Term Λ n → Term Λ n
  | _, .zero k => .zero k
  | _, .all k => .all k
  | _, .gen l => .gen (σ l)
  | _, .join a b => .join (rename σ a) (rename σ b)
  | _, .meet a b => .meet (rename σ a) (rename σ b)
  | _, .push t a => .push t (rename σ a)
  | _, .pull t a => .pull t (rename σ a)

theorem rename_one (a : Term Λ n) : rename 1 a = a := by
  induction a <;> simp [rename, *]

theorem rename_mul (σ τ : Equiv.Perm Λ) (a : Term Λ n) :
    rename (σ * τ) a = rename σ (rename τ a) := by
  induction a <;> simp [rename, *]

/-- Any specified group of admissible relabelings may act via this
subgroup. Only the rank equations on finite syntax are required. -/
def rankPermutations (R : Rules Λ Valid) : Subgroup (Equiv.Perm Λ) where
  carrier := {σ | ∀ {n} (a : Term Λ n), R.r (rename σ a) = R.r a}
  one_mem' := by intro n a; rw [rename_one]
  mul_mem' := by
    intro σ τ h k n a
    rw [rename_mul,h,k]
  inv_mem' := by
    intro σ h n a
    have q := h (rename σ⁻¹ a)
    rw [← rename_mul,mul_inv_cancel,rename_one] at q
    exact q.symm

end Term

namespace RankAction
noncomputable section
variable {R : Term.Rules Λ Term.Valid}
local notation "S" => Term.universal R
local notation "D" => Table.seqTable (Term.universal R)
local notation "P" => Term.rankPermutations R

theorem rename_rank (σ : P) (a : Term Λ n) : R.r (Term.rename σ.val a) = R.r a :=
  σ.property a

theorem rename_d (σ : P) (a b : Term Λ n) :
    (S).d (Term.rename σ.val a) (Term.rename σ.val b) = (S).d a b := by
  change R.r (Term.rename σ.val a) - R.r (Term.rename σ.val (.meet a b)) +
    (R.r (Term.rename σ.val b) - R.r (Term.rename σ.val (.meet b a))) =
    R.r a - R.r (.meet a b) + (R.r b - R.r (.meet b a))
  rw [rename_rank,rename_rank,rename_rank,rename_rank]

def stage (σ : P) (a : (S).Seq n) : (S).Seq n :=
  (S).one (Term.rename σ.val) (fun x y => (rename_d σ x y).le) a

theorem stage_one (a : (S).Seq n) : stage (R := R) 1 a = a :=
  Subtype.ext (funext fun k => Term.rename_one (a.val k))

theorem stage_mul (σ τ : P) (a : (S).Seq n) :
    stage (σ * τ) a = stage σ (stage τ a) :=
  Subtype.ext (funext fun k => Term.rename_mul σ.val τ.val (a.val k))

theorem stage_rank (σ : P) (a : (S).Seq n) : (D).r (stage σ a) = (D).r a :=
  tendsto_nhds_unique_of_eventuallyEq ((S).limR_spec (stage σ a)) ((S).limR_spec a)
    (Eventually.of_forall fun k => rename_rank σ (a.val k))

theorem stage_le (σ : P) (a b : (S).Seq n) :
    (D).realize (stage σ a) ≤ (D).realize (stage σ b) ↔ (D).realize a ≤ (D).realize b := by
  change (D).representation.rel (stage σ a) ≤ (D).representation.rel (stage σ b) ↔
    (D).representation.rel a ≤ (D).representation.rel b
  rw [(D).representation.inc,(D).representation.inc,stage_rank]
  have e : (D).meet (stage σ a) (stage σ b) = stage σ ((D).meet a b) := rfl
  rw [e,stage_rank]

/-- The choice of code for the input subspace has no effect. -/
theorem stage_congr (σ : P) {a b : (S).Seq n} (h : (D).realize a = (D).realize b) :
    (D).realize (stage σ a) = (D).realize (stage σ b) :=
  le_antisymm ((stage_le σ a b).mpr h.le) ((stage_le σ b a).mpr h.ge)

def act (σ : P) (A : (D).family n) : (D).family n := (D).realize (stage σ ((D).code A))

theorem act_realize (σ : P) (a : (S).Seq n) :
    act σ ((D).realize a) = (D).realize (stage σ a) :=
  stage_congr σ ((D).realize_code _)

theorem act_one (A : (D).family n) : act (R := R) 1 A = A := by
  rw [act,stage_one,(D).realize_code]

theorem act_mul (σ τ : P) (A : (D).family n) :
    act (σ * τ) A = act σ (act τ A) := by
  change (D).realize (stage (σ * τ) ((D).code A)) =
    act σ ((D).realize (stage τ ((D).code A)))
  rw [stage_mul,act_realize]

/-- An order automorphism of the complete family in every arity. -/
def orderIso (σ : P) (n : ℕ) : (D).family n ≃o (D).family n where
  toFun := act σ
  invFun := act σ⁻¹
  left_inv A := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv A := by rw [← act_mul,mul_inv_cancel,act_one]
  map_rel_iff' := by
    intro A B
    change (D).realize (stage σ ((D).code A)) ≤ (D).realize (stage σ ((D).code B)) ↔ _
    rw [stage_le,(D).realize_code,(D).realize_code]

theorem orderIso_mul (σ τ : P) :
    orderIso (σ * τ) n = (orderIso τ n).trans (orderIso σ n) :=
  OrderIso.ext (funext fun A => act_mul σ τ A)

def action (R : Term.Rules Λ Term.Valid) (n : ℕ) :
    MulAction (Term.rankPermutations R) ((Term.universal R).seqTable.family n) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

theorem size (σ : P) (A : (D).family n) :
    (D).size (orderIso σ n A) = (D).size A := by
  change (D).size ((D).realize (stage σ ((D).code A))) = _
  rw [(D).realize_size,stage_rank]
  rfl

theorem onTerm (σ : P) (a : Term Λ n) :
    orderIso σ n (Table.interpret R a) = Table.interpret R (Term.rename σ.val a) :=
  act_realize σ ((S).const a)

/-- Rational direct and inverse images on the completed distinguished
family. Their values below are the ordinary operations on submodules. -/
def image (t : Fin m → Fin n → ℚ) (A : (D).family n) : (D).family m :=
  (D).realize ((D).push t ((D).code A))

def preimage (t : Fin m → Fin n → ℚ) (A : (D).family m) : (D).family n :=
  (D).realize ((D).pull t ((D).code A))

theorem image_val (t : Fin m → Fin n → ℚ) (A : (D).family n) :
    (image t A).val = A.val.map (mat (D).Space t) := by
  change (D).representation.rel ((D).push t ((D).code A)) = _
  rw [(D).representation.map,(D).code_spec]

theorem preimage_val (t : Fin m → Fin n → ℚ) (A : (D).family m) :
    (preimage t A).val = A.val.comap (mat (D).Space t) := by
  change (D).representation.rel ((D).pull t ((D).code A)) = _
  rw [(D).representation.comap,(D).code_spec]

theorem image_realize (t : Fin m → Fin n → ℚ) (a : (S).Seq n) :
    image t ((D).realize a) = (D).realize ((D).push t a) := by
  apply Subtype.ext
  rw [image_val]
  exact ((D).representation.map t a).symm

theorem preimage_realize (t : Fin m → Fin n → ℚ) (a : (S).Seq m) :
    preimage t ((D).realize a) = (D).realize ((D).pull t a) := by
  apply Subtype.ext
  rw [preimage_val]
  exact ((D).representation.comap t a).symm

theorem onImage (σ : P) (t : Fin m → Fin n → ℚ) (A : (D).family n) :
    orderIso σ m (image t A) = image t (orderIso σ n A) := by
  change act σ ((D).realize ((D).push t ((D).code A))) =
    image t ((D).realize (stage σ ((D).code A)))
  rw [act_realize,image_realize]
  rfl

theorem onPreimage (σ : P) (t : Fin m → Fin n → ℚ) (A : (D).family m) :
    orderIso σ n (preimage t A) = preimage t (orderIso σ m A) := by
  change act σ ((D).realize ((D).pull t ((D).code A))) =
    preimage t ((D).realize (stage σ ((D).code A)))
  rw [act_realize,preimage_realize]
  rfl

/-- A common relabeling commutes with passage from rational to real
thresholds, even when the cut has an atom. -/
theorem onRealCut (σ : P) (X : ℚ → (D).family n) (x : ℝ) :
    orderIso σ n (Replication.extendQ X x) =
      Replication.extendQ (fun p => orderIso σ n (X p)) x := by
  unfold Replication.extendQ
  rw [map_sInf]
  apply congrArg sInf
  ext b
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨X p,⟨p,hp,rfl⟩,rfl⟩

#print axioms stage_le
#print axioms orderIso
#print axioms orderIso_mul
#print axioms action
#print axioms size
#print axioms onTerm
#print axioms image_val
#print axioms preimage_val
#print axioms onImage
#print axioms onPreimage
#print axioms onRealCut
end
end RankAction
end Graviterra.RankForcing
