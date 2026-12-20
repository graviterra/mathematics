import TetraStereo.Combinatorics.BlockProgram

/-! Closed comparisons on term ranks. A single finite-prefix feasibility
question imposes all the comparisons, including shrinking mesh errors. -/
namespace Graviterra.RankClauses
open BoxTree BoxTerms RankForcing PairTests
noncomputable section
variable {Λ : Type} {n : ℕ}

structure Side (Λ : Type) where
  scale : ℕ
  arg : AnyTerm Λ
  offset : ℕ

abbrev Clause (Λ : Type) := Side Λ × Side Λ
def side (a : Term Λ n) (u v : ℕ) : Side Λ := ⟨u,⟨n,a⟩,v⟩

def Side.poly (e : Code Λ) (s : Side Λ) : Poly :=
  .plus (.times (.num s.scale) (.var (e s.arg))) (.num s.offset)

def Side.val (R : Term.Rules Λ Term.Valid) (s : Side Λ) : ℝ :=
  s.scale * R.r s.arg.2 + s.offset

def check (e : Code Λ) (d : Clause Λ) : Check := (d.1.poly e,d.2.poly e)
def ok (R : Term.Rules Λ Term.Valid) (d : Clause Λ) : Prop := d.1.val R ≤ d.2.val R
def family (e : Code Λ) (P : Products Λ) (K : Set (Clause Λ)) : Set Check :=
  {t | Required e P t ∨ ∃ d ∈ K, check e d = t}

variable {e : Code Λ} {P : Products Λ} {K : Set (Clause Λ)} {c : Tests}
    {R : Term.Rules Λ Term.Valid}

theorem enumerate (e : Code Λ) (P : Products Λ) (K : Set (Clause Λ)) :
    ∃ c : Tests, Lists c (family e P K) ∧ ∀ i, c i ∈ family e P K := by
  letI : Nonempty (family e P K) := ⟨⟨_,Or.inl (.forward (.zero 0))⟩⟩
  obtain ⟨f,h⟩ := exists_surjective_nat (family e P K)
  refine ⟨fun i => (f i).val,fun t ht => ?_,fun i => (f i).property⟩
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem equivalent (cov : Lists c (family e P K)) (pure : ∀ j, c j ∈ family e P K) :
    Approximate (caps e) c ↔ ∃ R, Independent P R ∧ ∀ d ∈ K, ok R d := by
  constructor
  · intro f
    have h : Covers e P c := fun t ht => cov t (.inl ht)
    have sol := solves _ _ (exactOfApprox _ _ f)
    refine ⟨rules h sol,rules_product h sol,?_⟩
    intro d hd
    obtain ⟨j,hj⟩ := cov (check e d) (.inr ⟨d,hd,rfl⟩)
    have b := sol.2 j
    rw [hj] at b
    exact b
  rintro ⟨R,hI,hK⟩ n
  refine ⟨encode e R,encoded_bounds e R, fun j _ => ?_⟩
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  generalize ht : c j = t
  have req := pure j
  rw [ht] at req
  rcases req with h|⟨d,hd,rfl⟩
  · cases h with
    | forward h => exact (holds hI h).le
    | reverse h => exact (holds hI h).ge
    | inclusion a b h => simpa [Poly.read,v,encode_at] using R.mono h
  · simpa only [check,Side.poly,Poly.read,encode_at,ok,Side.val] using hK d hd

def near (a b : Term Λ n) (u v w : ℕ) : Set (Clause Λ) :=
  {(side a u 0,side b v w),(side b v 0,side a u w)}

theorem readNear {a b : Term Λ n} {u v w : ℕ}
    (h : ∀ d ∈ near a b u v w, ok R d) :
    |(u:ℝ)*R.r a - v*R.r b| ≤ w := by
  have hi := h _ (Set.mem_insert _ _)
  have lo := h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [ok,Side.val,side,Nat.cast_zero,add_zero] at hi lo
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def fixMass (a : Term Λ n) (p : ℝ) : Set (Clause Λ) :=
  {d | ∃ m : ℕ, d = (side a 0 ⌊m*p⌋₊,side a m 0) ∨
    d = (side a m 0,side a 0 (⌊m*p⌋₊+1))}

theorem readMass {a : Term Λ n} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ d ∈ fixMass a p, ok R d) : R.r a = p := by
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / |R.r a - p|)
  have big := (div_lt_iff₀ pos).mp hm
  have lo := h _ ⟨m,.inl rfl⟩
  have hi := h _ ⟨m,.inr rfl⟩
  simp only [ok,Side.val,side,Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_mul,add_zero,
    zero_add] at hi lo
  have f := Nat.floor_le (show 0 ≤ (m:ℝ)*p by positivity)
  have g := Nat.lt_floor_add_one ((m:ℝ)*p)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at big
  rw [← abs_mul,mul_sub] at big
  exact big.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

#print axioms enumerate
#print axioms equivalent
#print axioms readNear
#print axioms readMass
end
end Graviterra.RankClauses
