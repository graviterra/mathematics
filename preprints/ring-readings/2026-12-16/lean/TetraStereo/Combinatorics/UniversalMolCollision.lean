import TetraStereo.Combinatorics.UniversalMolChannels

/-! # Detecting two allowed poses that agree on measurements but differ on a target -/
namespace TetraStereo.Combinatorics.UniversalStereo.Identify
open HexagonStrip Universal UniversalCarbon Universal.Work HexagonCage.Runtime

variable {I : Type}

/-- A domain may combine a compiled molecule with exact or interval
observations. Injectivity, where desired, belongs inside this domain. -/
def Determines (F : Formula (Coord I)) (obs target : List (Channel I)) : Prop :=
  ∀ p q : I → V, F.Holds (encode p) → F.Holds (encode q) →
    Agree obs p q → Agree target p q

def namesM (xs : List (Coord I)) : Meter (List (Twin I)) :=
  append (emit xs fun i => unitOp (.inl i)) (emit xs fun i => unitOp (.inr i))

theorem names_cover (xs : List (Coord I)) (full : ∀ i, i ∈ xs) :
    ∀ i, i ∈ (namesM xs).out := by
  rintro (i|i) <;> simp [namesM,append,emit,unitOp,full]

theorem names_steps (xs : List (Coord I)) :
    (namesM xs).steps = loop xs.length 1 + loop xs.length 1 + xs.length + 1 := by
  simp only [namesM,append,emit,unitOp,cells_const,List.length_map]

def collisionM (F : Formula (Coord I)) (obs target : List (Channel I)) :=
  ((renameFM Sum.inl F).both (renameFM Sum.inr F) Formula.and).both
    ((allListM obs agreeM).both (allListM target agreeM) fun a b => .and a b.not)
    Formula.and

theorem collision_steps (F : Formula (Coord I)) (obs target : List (Channel I)) :
    (collisionM F obs target).steps = formulaNodes F + formulaNodes F + 1 +
      (cells obs price + cells target price + 1) + 1 := by
  simp only [collisionM,Meter.both,renameFM_steps,allListM,agreeM_steps]

theorem collision_iff (F : Formula (Coord I)) (obs target : List (Channel I))
    (x : Twin I → ℝ) :
    (collisionM F obs target).out.Holds x ↔
      let p := decode (x ∘ Sum.inl)
      let q := decode (x ∘ Sum.inr)
      (F.Holds (encode p) ∧ F.Holds (encode q)) ∧ Agree obs p q ∧ ¬ Agree target p q := by
  have e (ρ : Coord I → ℝ) : encode (decode ρ) = ρ := by funext i; cases i; rfl
  simp only [collisionM,Meter.both,allListM,Formula.Holds,renameFM_out,
    Formula.holds_rename,Formula.holds_all,agreeM_iff,e,Agree]

theorem separates_iff (F : Formula (Coord I)) (obs target : List (Channel I)) :
    ¬ (collisionM F obs target).out.Sat ↔ Determines F obs target := by
  constructor
  · intro h p q hp hq agree
    by_contra bad
    apply h
    refine ⟨Sum.elim (encode p) (encode q),(collision_iff _ _ _ _).mpr ?_⟩
    change (F.Holds (encode (decode (encode p))) ∧ F.Holds (encode (decode (encode q)))) ∧
      Agree obs (decode (encode p)) (decode (encode q)) ∧
        ¬ Agree target (decode (encode p)) (decode (encode q))
    rw [decode_encode,decode_encode]
    exact ⟨⟨hp,hq⟩,agree,bad⟩
  · rintro h ⟨x,hx⟩
    obtain ⟨⟨a,b⟩,eq,ne⟩ := (collision_iff _ _ _ x).mp hx
    exact ne (h _ _ a b eq)

variable [DecidableEq I]

def sufficientM (xs : List (Coord I)) (F : Formula (Coord I))
    (target obs : List (Channel I)) : Meter Bool :=
  (((namesM xs).both (collisionM F obs target) Prod.mk).next
    (fun z => decideSatM z.1 z.2)).localOp Bool.not

def trialCost (xs : List (Coord I)) (F : Formula (Coord I)) (target obs : List (Channel I)) :=
  loop xs.length 1 + loop xs.length 1 + xs.length + 1 +
    (formulaNodes F + formulaNodes F + 1 + (cells obs price + cells target price + 1) + 1) + 1 +
    work (namesM xs).out (collisionM F obs target).out + 1 + 1

theorem sufficient_steps (xs : List (Coord I)) (F : Formula (Coord I))
    (target obs : List (Channel I)) :
    (sufficientM xs F target obs).steps = trialCost xs F target obs := by
  simp only [sufficientM,Meter.localOp,Meter.next,Meter.both,names_steps,collision_steps,
    decideSatM_steps,trialCost]

theorem sufficient_iff (xs : List (Coord I)) (full : ∀ i, i ∈ xs) (F : Formula (Coord I))
    (target obs : List (Channel I)) :
    (sufficientM xs F target obs).out = true ↔ Determines F obs target := by
  rw [← separates_iff]
  change (! (decideSatM (namesM xs).out (collisionM F obs target).out).out) = true ↔ _
  rw [Bool.not_eq_true',← Bool.not_eq_true,(decideSatM_spec _ _ (names_cover xs full)).1]

assert_kernel_only names_cover
assert_kernel_only names_steps
assert_kernel_only collision_steps
assert_kernel_only collision_iff
assert_kernel_only separates_iff
assert_kernel_only sufficient_steps
assert_kernel_only sufficient_iff
end TetraStereo.Combinatorics.UniversalStereo.Identify
