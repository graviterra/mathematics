import TetraStereo.Combinatorics.GridCubeBlock

/-! A borrowed coordinate outside the finite chart implements all
padded symmetries in the same ambient action. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection CubeSymmetry
  CubePaths BorrowedBit
noncomputable section
variable {S : Rules} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S

def vacant : ℕ := (Finset.univ.map u).sup id + 1

omit [DecidableEq ι] in
lemma apart_vacant (i : ι) : u i ≠ vacant u :=
  Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id)
    (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)))

def spare (J : Finset ι) : Option ↥J ↪ ℕ where
  toFun
    | none => vacant u
    | some i => u i.val
  inj' := by
    intro i j a
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (apart_vacant u j.val a.symm).elim
    | some i =>
      cases j with
      | none => exact (apart_vacant u i.val a).elim
      | some j => exact congrArg some (Subtype.ext (u.injective a))

lemma flat_map (v : κ ↪ ℕ) (f : κ ↪ ι) (J : Finset κ) (s : Bool)
    (e : ∀ i ∈ J, v i = u (f i)) :
    (standardFlat h v).read (signed J s) =
      (standardFlat h u).read (signed (J.map f) s) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.map_empty,
      show signed (∅ : Finset κ) s = 0 by ext; cases s <;> simp [signed,indicator],
      show signed (∅ : Finset ι) s = 0 by ext; cases s <;> simp [signed,indicator],
      (standardFlat h v).zero,(standardFlat h u).zero]
  | @insert j T hj ih =>
    rw [Finset.map_insert,flat_insert h v j s hj,flat_insert h u _ _ (by simpa using hj),
      e j (by simp),ih (fun i hi => e _ (Finset.mem_insert_of_mem hi))]

lemma spare_active (J : Finset ι) (s : Bool) :
    (cubeBlock h (spare u J)).chart.active none s = (standardFlat h u).read (signed J s) := by
  let f : ↥J ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  let g : ↥J ↪ Option ↥J := ⟨some, fun _ _ e => Option.some.inj e⟩
  have a : Finset.univ.map f = J := by
    ext i
    simp [f]
  have b : Finset.univ.map g = Finset.univ.erase none := by
    ext i
    cases i <;> simp [g]
  let w := f.trans u
  have x := flat_map h u w f Finset.univ s (fun _ _ => rfl)
  have y := flat_map h (spare u J) w g Finset.univ s (fun _ _ => rfl)
  rw [a] at x
  rw [b] at y
  exact y.symm.trans x

lemma spare_action (J : Finset ι) (p : Equiv.Perm (Bits ↥J)) :
    lifted u (permutation (localPerm J p)) = lifted (spare u J) (permutation (pad p)) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  funext k
  by_cases d : ∃ j : ↥J, u j.val = k
  · obtain ⟨j,rfl⟩ := d
    rw [lifted_at,permutation_apply (localPerm J p).bijective]
    change writeBits J (x ∘ u) (p (view J (x ∘ u))) j.val =
      (lifted (spare u J) (permutation (pad p))).val x (spare u J (some j))
    rw [lifted_at,permutation_apply (pad_bij p),writeBits,dif_pos j.property]
    rfl
  have a : (lifted u (permutation (localPerm J p))).val x k = x k := by
    by_cases e : ∃ i, u i = k
    · obtain ⟨i,rfl⟩ := e
      have c : i ∉ J := fun hi => d ⟨⟨i,hi⟩,rfl⟩
      rw [lifted_at,permutation_apply (localPerm J p).bijective]
      change writeBits J (x ∘ u) (p (view J (x ∘ u))) i = _
      rw [writeBits,dif_neg c]; rfl
    exact lifted_out _ _ _ (not_exists.mp e)
  rw [a]
  by_cases e : vacant u = k
  · subst k
    exact (lifted_at (spare u J) (permutation (pad p)) x none).trans
      (congrFun (permutation_apply (pad_bij p) _) none) |>.symm
  symm
  apply lifted_out
  rintro (_|j)
  · exact e
  exact fun eq => d ⟨j,eq⟩

def family : CubeChart.Family ι (cone (G)) calibrated where
  toBlock := cubeBlock h u
  sub J := cubeBlock h (spare u J)
  active := spare_active h u
  transport J p b := by
    change onCube h u (localPerm J p) _ = onCube h (spare u J) (pad p) _
    unfold onCube
    rw [spare_action]

#print axioms spare_active
#print axioms spare_action
#print axioms family
end
end Graviterra.GridMetric
