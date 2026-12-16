import TetraStereo.Combinatorics.UniversalRecoverAdaptiveBase

/-!
# Adaptive reconstruction by a threshold vote at each residue

The cursor counts completed residues. A decision costs exactly e+1
truthful replies. All other replies, including abandoned minority votes,
are accounted for by the two global corruption budgets.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive

/-- The number of finished decisions, two counters for the current residue,
and the values recorded at previously decided residues. -/
structure Ballot where
  cursor : ℕ
  votes : Bool → ℕ
  saved : ℕ → Bool

def Ballot.accept (S : Ballot) (e : ℕ) : Option Bool → Ballot
  | none => S
  | some b =>
    if S.votes b = e then
      ⟨S.cursor + 1,fun _ => 0,fun i => if i = S.cursor then b else S.saved i⟩
    else
      ⟨S.cursor,fun a => S.votes a + if a = b then 1 else 0,S.saved⟩

/-- Process replies in time order, with the newest at the list head. -/
def ballot (e : ℕ) : List (Option Bool) → Ballot
  | [] => ⟨0,fun _ => 0,fun _ => false⟩
  | b :: t => (ballot e t).accept e b

/-- Queries remain in the first q positions, even after all q have been
determined and the scheduled number of replies has not yet been reached. -/
def policy (q e : ℕ) : Strategy := fun t => (ballot e t).cursor % q

def decode (q e : ℕ) (t : List (Option Bool)) (i : ℕ) : Bool :=
  (ballot e t).saved (i % q)

variable {q e s n l m : ℕ} {x : ℕ → Bool} {S : Ballot} {t : List (Option Bool)}

theorem policy_lt (hq : 0 < q) : policy q e t < q := Nat.mod_lt _ hq

/-- The state after n replies including l lies and m missing readings. -/
structure Sound (e : ℕ) (x : ℕ → Bool) (S : Ballot) (l m n : ℕ) : Prop where
  recorded : ∀ i, i < S.cursor → S.saved i = x i
  bound : ∀ b, S.votes b ≤ e
  minority : S.votes (!(x S.cursor)) ≤ l
  balance : S.cursor * (e+1) + S.votes (x S.cursor) + l + m = n

private theorem Sound.step (h : Sound e x S l m n) (b : Option Bool)
    (budget : l + (if b = some (!(x S.cursor)) then 1 else 0) ≤ e) :
    Sound e x (S.accept e b)
      (l + if b = some (!(x S.cursor)) then 1 else 0)
      (m + if b = none then 1 else 0) (n+1) := by
  cases b with
  | none =>
    simp only [Ballot.accept,reduceCtorEq,↓reduceIte,add_zero]
    exact ⟨h.recorded,h.bound,h.minority,by rw [← Nat.add_assoc,h.balance]⟩
  | some b =>
    by_cases good : b = x S.cursor
    · subst b
      have diff : x S.cursor ≠ !(x S.cursor) := by cases x S.cursor <;> decide
      simp only [Option.some.injEq,diff,reduceCtorEq,↓reduceIte,add_zero,Ballot.accept]
      split
      · next done =>
        constructor
        · intro i hi
          change i < S.cursor + 1 at hi
          change (if i = S.cursor then x S.cursor else S.saved i) = x i
          split
          · next eq => rw [eq]
          · exact h.recorded i (by omega)
        · exact fun _ => Nat.zero_le _
        · exact Nat.zero_le _
        · have := h.balance
          simp only [Nat.succ_mul,add_zero]
          omega
      · next more =>
        constructor
        · exact h.recorded
        · intro a
          have k := h.bound a
          change S.votes a + (if a = x S.cursor then 1 else 0) ≤ e
          split
          · next eq => subst a; omega
          · omega
        · simpa only [if_neg diff.symm,add_zero] using h.minority
        · have := h.balance
          simp only [↓reduceIte]
          omega
    · have bad : b = !(x S.cursor) := by cases b <;> cases v : x S.cursor <;> simp_all
      subst b
      simp only [reduceCtorEq,↓reduceIte] at budget ⊢
      have min := h.minority
      have more : S.votes (!(x S.cursor)) ≠ e := by omega
      simp only [Ballot.accept,if_neg more,add_zero]
      constructor
      · exact h.recorded
      · intro a
        change S.votes a + (if a = !(x S.cursor) then 1 else 0) ≤ e
        split
        · next eq => subst a; omega
        · simpa using h.bound a
      · simp only [↓reduceIte]
        omega
      · have diff : x S.cursor ≠ !(x S.cursor) := by cases x S.cursor <;> decide
        have := h.balance
        simp only [if_neg diff,add_zero]
        omega

/-- Exact accounting holds at every finite prefix of an admissible run. -/
theorem accounting (per : ∀ i, x i = x (i%q)) (h : lies (policy q e) x t ≤ e) :
    Sound e x (ballot e t) (lies (policy q e) x t) (missing t) t.length := by
  induction t with
  | nil =>
    simp only [ballot,lies,missing,List.length_nil]
    exact ⟨fun i hi => False.elim (Nat.not_lt_zero _ hi),fun _ => Nat.zero_le _,
      Nat.zero_le _,by simp⟩
  | cons b t ih =>
    have eq : x (policy q e t) = x (ballot e t).cursor := (per _).symm
    rw [lies,eq] at h
    rw [ballot,lies,eq,missing,List.length_cons]
    exact (ih (by omega)).step b h

/-- Every residue has been decided once there are q(e+1) truthful
answers, irrespective of their order among the other reports. -/
theorem all_decided (per : ∀ i, x i = x (i%q)) (h : lies (policy q e) x t ≤ e)
    (enough : q*(e+1) + lies (policy q e) x t + missing t ≤ t.length) :
    q ≤ (ballot e t).cursor := by
  have a := accounting per h
  have b := a.balance
  have c := a.bound (x (ballot e t).cursor)
  by_contra! lt
  have le := Nat.mul_le_mul_right (e+1) (show (ballot e t).cursor+1 ≤ q from lt)
  rw [Nat.succ_mul] at le
  omega

/-- The cursor is observable without knowing x. It detects exactly when
the number of correct replies has reached the required threshold. -/
theorem decided_iff (per : ∀ i, x i = x (i%q)) (h : lies (policy q e) x t ≤ e) :
    q ≤ (ballot e t).cursor ↔ q*(e+1) + lies (policy q e) x t + missing t ≤ t.length := by
  refine ⟨fun done => ?_,all_decided per h⟩
  have b := (accounting per h).balance
  have le := Nat.mul_le_mul_right (e+1) done
  omega

/-- At the first complete ballot, each lie or erasure has cost precisely
one additional query. The cost uses actual counts, not the budget. -/
theorem stopping_cost {b : Option Bool} (per : ∀ i, x i = x (i%q))
    (h : lies (policy q e) x (b::t) ≤ e)
    (pending : (ballot e t).cursor < q) (done : q ≤ (ballot e (b::t)).cursor) :
    (b::t).length = q*(e+1) + lies (policy q e) x (b::t) + missing (b::t) := by
  have ht : lies (policy q e) x t ≤ e := by rw [lies] at h; omega
  have prev := mt (decided_iff per ht).mpr pending.not_ge
  have now := (decided_iff per h).mp done
  rw [lies,missing,List.length_cons] at now ⊢
  omega

/-- A completed ballot can be decoded before the worst-case horizon. -/
theorem recover_early (hq : 0 < q) (per : ∀ i, x i = x (i%q))
    (h : lies (policy q e) x t ≤ e) (done : q ≤ (ballot e t).cursor) :
    decode q e t = x := by
  funext i
  exact ((accounting per h).recorded _ ((Nat.mod_lt i hq).trans_le done)).trans (per i).symm

theorem recover_word (hq : 0 < q) (per : ∀ i, x i = x (i%q))
    (len : q*(e+1) + e + s ≤ t.length) (fit : Fits (policy q e) e s x t) :
    decode q e t = x := by
  obtain ⟨hl,hm⟩ := fit
  exact recover_early hq per hl (all_decided per hl (by omega))

theorem upper (q e s : ℕ) (hq : 0 < q) :
    ∃ P : Strategy, ∀ t : List (Option Bool), q*(e+1)+e+s ≤ t.length → ∀ x y : ℕ → Bool,
      (∀ i, x i = x (i%q)) → (∀ i, y i = y (i%q)) →
      Fits P e s x t → Fits P e s y t → x = y :=
  ⟨policy q e,fun _ len _ _ px py fx fy =>
    (recover_word hq px len fx).symm.trans (recover_word hq py len fy)⟩

assert_kernel_only policy_lt
assert_kernel_only accounting
assert_kernel_only all_decided
assert_kernel_only decided_iff
assert_kernel_only stopping_cost
assert_kernel_only recover_early
assert_kernel_only recover_word
assert_kernel_only upper
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
