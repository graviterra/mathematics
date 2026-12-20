import Mathlib.Data.List.Nodup

/-! A local reversible gate suffices in every dimension. The scratch bit
starts in an arbitrary state. The predicate P may assert simultaneous
preservation of two signed flags on the entire padded support. -/
namespace Graviterra.BorrowedBit
variable {ι : Type*} [DecidableEq ι]
abbrev Bits (ι : Type*) := ι → Bool

def fire (s : List ι) (x : Bits ι) : Bool := s.all x

def gate (s : List ι) (t : ι) (x : Bits ι) : Bits ι :=
  fun i => if i = t then x t ^^ fire s x else x i

@[simp] lemma atTarget (s : List ι) (t : ι) (x : Bits ι) :
    gate s t x t = (x t ^^ fire s x) := by simp [gate]

@[simp] lemma off {t i : ι} (h : i ≠ t) (s : List ι) (x : Bits ι) :
    gate s t x i = x i := by simp [gate, h]

omit [DecidableEq ι] in
@[simp] lemma cons (c : ι) (s : List ι) (x : Bits ι) :
    fire (c :: s) x = (x c && fire s x) := by simp [fire]

omit [DecidableEq ι] in
@[simp] lemma nil (x : Bits ι) : fire [] x = true := rfl

@[simp] lemma untouched {s : List ι} {t : ι} (h : t ∉ s) (u : List ι) (x : Bits ι) :
    fire s (gate u t x) = fire s x := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [cons, off (Ne.symm h.1), ih h.2]

/-- A toggles the borrowed bit on s, B the target on the borrowed bit
and c. In execution order A B A B removes the unknown initial bit. -/
theorem restore {s : List ι} {b t c : ι} (hb : b ∉ s) (ht : t ∉ s)
    (cb : c ≠ b) (ct : c ≠ t) (bt : b ≠ t) :
    gate (c :: s) t = gate [b,c] t ∘ gate s b ∘ gate [b,c] t ∘ gate s b := by
  funext x i
  by_cases it : i = t
  · subst i
    simp only [Function.comp_apply, atTarget, cons, nil, off cb, off ct, off bt,
      off (Ne.symm bt), untouched hb, untouched ht]
    cases x t <;> cases x b <;> cases x c <;> cases fire s x <;> decide
  by_cases ib : i = b
  · subst i
    simp only [Function.comp_apply, atTarget, off bt, untouched ht, untouched hb]
    cases x b <;> cases fire s x <;> decide
  simp only [Function.comp_apply, off it, off ib]

/-- Removing one control by using its two settings. -/
theorem removeControl {s : List ι} {c t : ι} (ct : c ≠ t) (hc : c ∉ s) (ht : t ∉ s) :
    gate s t = gate [] c ∘ gate (c :: s) t ∘ gate [] c ∘ gate (c :: s) t := by
  funext x i
  by_cases it : i = t
  · subst i
    simp only [Function.comp_apply, atTarget, cons, nil, off ct, off (Ne.symm ct),
      untouched ht, untouched hc]
    cases x t <;> cases x c <;> cases fire s x <;> decide
  by_cases ic : i = c
  · subst i
    simp only [Function.comp_apply, atTarget, nil, off ct]
    cases x c <;> decide
  simp only [Function.comp_apply, off it, off ic]

structure Stable (P : (Bits ι → Bits ι) → Prop) : Prop where
  comp : ∀ {f g}, P f → P g → P (f ∘ g)
  flip : ∀ i, P (gate [] i)
  localGate : ∀ {a b t}, a ≠ b → a ≠ t → b ≠ t → P (gate [a,b] t)

variable {P : (Bits ι → Bits ι) → Prop}

/-- No extra wire at the recursive step. The inner call borrows the
outer target, then gives it back unchanged. -/
theorem many (h : Stable P) (s : List ι) {a c t b : ι}
    (nd : (a :: c :: s).Nodup) (ht : t ∉ a :: c :: s)
    (hb : b ∉ a :: c :: s) (bt : b ≠ t) : P (gate (a :: c :: s) t) := by
  induction s generalizing a c t b with
  | nil =>
    simp at nd ht
    exact h.localGate nd (Ne.symm ht.1) (Ne.symm ht.2)
  | cons d s ih =>
    have t' : t ∉ c :: d :: s := fun e => ht (List.mem_cons_of_mem _ e)
    have b' : b ∉ c :: d :: s := fun e => hb (List.mem_cons_of_mem _ e)
    have ab : a ≠ b := fun e => hb (List.mem_cons.mpr (.inl e.symm))
    have at' : a ≠ t := fun e => ht (List.mem_cons.mpr (.inl e.symm))
    have A := ih nd.of_cons b' t' bt.symm
    have B := h.localGate ab.symm bt at'
    rw [restore b' t' ab at' bt]
    exact h.comp B (h.comp A (h.comp B A))

/-- On a padded cube, every controlled flip preserves P. Only a free
wire and, for a single control, a third wire are required. -/
theorem allControls (h : Stable P) (s : List ι) {t b : ι} (nd : s.Nodup)
    (ht : t ∉ s) (hb : b ∉ s) (bt : b ≠ t) : P (gate s t) := by
  match s with
  | [] => exact h.flip _
  | [a] =>
    have ba : b ≠ a := by simpa using hb
    have ta : t ≠ a := by simpa using ht
    have B := h.localGate ba bt ta.symm
    rw [removeControl bt hb ht]
    exact h.comp (h.flip _) (h.comp B (h.comp (h.flip _) B))
  | _ :: _ :: u => exact many h u nd ht hb bt

#print axioms restore
#print axioms removeControl
#print axioms allControls
end Graviterra.BorrowedBit
