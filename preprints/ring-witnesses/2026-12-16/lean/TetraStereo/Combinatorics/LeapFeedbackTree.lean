import TetraStereo.Combinatorics.LeapAdaptiveLower

/-! # Query trees in the absence of errors

A saved answer may replace a repeated request along the same path. The
replacement works for every signal and retains the original depth bound.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback

open Tree Finset

variable {n p q r j : ℕ} {S : Finset ℕ} {x : ℕ → Bool}

def readout (x : ℕ → Bool) : Tree → ℕ
  | leaf p => p
  | ask i a b => if x i then readout x b else readout x a

def InRange (n : ℕ) : Tree → Prop
  | leaf _ => True
  | ask i a b => i < n ∧ InRange n a ∧ InRange n b

theorem path_readout {t : Tree} {k a : ℕ}
    (h : Path x t k a) (le : k ≤ 0) : readout x t = a := by
  induction h with
  | done => rfl
  | @no i u v k p _ ih =>
    cases e : x i
    · simpa [readout,e] using ih (by simpa [e] using le)
    simp [e] at le
  | @yes i u v k p _ ih =>
    cases e : x i
    · simp [e] at le
    simpa [readout,e] using ih (by simpa [e] using le)

theorem readout_path (x : ℕ → Bool) (t : Tree) : Path x t 0 (readout x t) := by
  induction t with
  | leaf p => exact .done p
  | ask i a b ha hb =>
    cases hi : x i
    · simpa [readout,hi] using (Path.no (i := i) (b := b) ha)
    simpa [readout,hi] using (Path.yes (i := i) (a := a) hb)

/-- Branch on agreement with the recorded sign. -/
def compareAt (i : ℕ) (c : Bool) (same diff : Tree) :=
  if c then ask i diff same else ask i same diff

theorem compare_read (i : ℕ) (c : Bool) (a b : Tree) :
    readout x (compareAt i c a b) = if x i = c then readout x a else readout x b := by
  cases c <;> cases e : x i <;> simp [compareAt,readout,e]

theorem compare_range {i : ℕ} (hi : i < n) (c : Bool) {a b : Tree}
    (ha : InRange n a) (hb : InRange n b) : InRange n (compareAt i c a b) := by
  cases c <;> simp [compareAt,InRange,hi,ha,hb]

theorem compare_depth (i : ℕ) (c : Bool) (a b : Tree) :
    depth (compareAt i c a b) = 1 + max (depth a) (depth b) := by
  cases c <;> simp [compareAt,depth,max_comm]

def Agrees (seen : List ℕ) (cache x : ℕ → Bool) := ∀ i ∈ seen, x i = cache i

theorem record {seen : List ℕ} {cache : ℕ → Bool} (old : Agrees seen cache x)
    {i : ℕ} {c : Bool} (e : x i = c) :
    Agrees (i :: seen) (Function.update cache i c) x := by
  intro j hj
  by_cases h : j = i
  · subst j
    rw [Function.update_self,e]
  rw [Function.update_of_ne h]
  exact old j ((List.mem_cons.mp hj).resolve_left h)

theorem prune_aux {t : Tree} (ht : InRange n t) (seen : List ℕ) (cache : ℕ → Bool) :
    ∃ u, legal n seen u = true ∧ depth u ≤ depth t ∧
      ∀ x : ℕ → Bool, Agrees seen cache x → readout x u = readout x t := by
  induction t generalizing seen cache with
  | leaf p => exact ⟨leaf p,rfl,le_rfl,fun _ _ => rfl⟩
  | ask i a b ha hb =>
    obtain ⟨bound,ra,rb⟩ := ht
    by_cases prev : i ∈ seen
    · cases e : cache i
      · obtain ⟨u,l,d,h⟩ := ha ra seen cache
        refine ⟨u,l,by rw [depth];omega,fun x hx => ?_⟩
        simp [h x hx,readout,hx i prev,e]
      obtain ⟨u,l,d,h⟩ := hb rb seen cache
      refine ⟨u,l,by rw [depth];omega,fun x hx => ?_⟩
      simp [h x hx,readout,hx i prev,e]
    obtain ⟨u,l,d,h⟩ := ha ra (i::seen) (Function.update cache i false)
    obtain ⟨v,l',d',h'⟩ := hb rb (i::seen) (Function.update cache i true)
    refine ⟨ask i u v,by simp [legal,bound,prev,l,l'],by simp only [depth];omega,fun x hx => ?_⟩
    cases e : x i
    · simpa [readout,e] using h x (record hx e)
    simpa [readout,e] using h' x (record hx e)

theorem prune {t : Tree} (ht : InRange n t) :
    ∃ u, legal n [] u = true ∧ depth u ≤ depth t ∧
      ∀ x : ℕ → Bool, readout x u = readout x t := by
  obtain ⟨u,l,d,h⟩ := prune_aux ht [] (fun _ => false)
  exact ⟨u,l,d,fun x => h x (by simp [Agrees])⟩

assert_kernel_only path_readout
assert_kernel_only readout_path
assert_kernel_only compare_read
assert_kernel_only compare_range
assert_kernel_only compare_depth
assert_kernel_only prune

end TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback
