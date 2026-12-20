import TetraStereo.Combinatorics.FairBridgeSelector

/-! # Independent control, payload, and one auxiliary position per context -/
namespace Graviterra.Switching
open GridMetric RankForcing RankForcing.Table SignedSelection Replication BorrowedBit
noncomputable section
variable {ι : Type} [DecidableEq ι] {n : ℕ}

local notation "J" => Bits (Fin n)
local notation "α" => Equiv.Perm (Bits ι)
open scoped Classical
structure Deck (ι : Type) (n : ℕ) where
  c : Fin n ↪ ι
  a : ι
  pool : Bits (Fin n) ↪ ι
  ca : ∀ i, c i ≠ a
  pa : ∀ i, pool i ≠ a
  pc : ∀ i j, pool i ≠ c j

abbrev blank : Bits (Fin n) := fun _ => false

namespace Deck
variable (d : Deck ι n)
def ctx (x : Bits ι) : J := x ∘ d.c
def base := insert d.a (Finset.univ.map d.c)
def arm (j : J) := insert (d.pool j) d.base
def both (j : J) := insert (d.pool j) (d.arm blank)
def full := d.base ∪ (Finset.univ.map d.pool)

@[simp] lemma out (j : J) : d.pool j ∉ d.base := by
  simp [base,d.pa,fun i => (d.pc j i).symm]

omit [DecidableEq ι] in
lemma off (j : J) : d.pool j ∉ Set.range d.c :=
  fun ⟨i,e⟩ => d.pc j i e.symm

def edit (r : J → J) (f g : J → J) (x : Bits ι) (i : ι) : Bool :=
  if hi : i ∈ Set.range d.c then r (d.ctx x) hi.choose
  else x (Equiv.swap (d.pool (f (d.ctx x))) (d.pool (g (d.ctx x))) i)

@[simp] lemma edit_ctx (r f g : J → J) (x : Bits ι) :
    d.ctx (d.edit r f g x) = r (d.ctx x) := by
  funext i
  have hi : d.c i ∈ Set.range d.c := ⟨i,rfl⟩
  change d.edit _ _ _ x (d.c i) = _
  rw [edit,dif_pos hi,d.c.injective hi.choose_spec]

@[simp] lemma edit_a (r f g : J → J) (x : Bits ι) : d.edit r f g x d.a = x d.a := by
  rw [edit,dif_neg (show d.a ∉ Set.range d.c from fun ⟨i,e⟩ => d.ca i e)]
  rw [Equiv.swap_apply_of_ne_of_ne (d.pa _).symm (d.pa _).symm]

lemma edit_pool (r f g : J → J) (x : Bits ι) (i : J) :
    d.edit r f g x (d.pool i) = x (d.pool (Equiv.swap (f (d.ctx x)) (g (d.ctx x)) i)) := by
  rw [edit,dif_neg (d.off i)]
  by_cases e : i = f (d.ctx x)
  · simp [e]
  by_cases z : i = g (d.ctx x)
  · simp [z]
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => e (d.pool.injective h)) (fun h => z (d.pool.injective h)),
      Equiv.swap_apply_of_ne_of_ne e z]

lemma undo (r : Equiv.Perm J) (f g : J → J) (x : Bits ι) :
    d.edit r.symm (f ∘ r.symm) (g ∘ r.symm) (d.edit r f g x) = x := by
  funext i
  by_cases hi : i ∈ Set.range d.c
  · obtain ⟨i,rfl⟩ := hi
    exact congrFun (show d.ctx (d.edit r.symm (f ∘ r.symm) (g ∘ r.symm) (d.edit r f g x))
       = d.ctx x by simp) i
  rw [edit,dif_neg hi,edit_ctx]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  generalize ef : f (d.ctx x) = j
  generalize eg : g (d.ctx x) = k
  have ne : Equiv.swap (d.pool j) (d.pool k) i ∉ Set.range d.c := by
    rintro ⟨t,e⟩
    have l := congrArg (Equiv.swap (d.pool j) (d.pool k)) e
    rw [Equiv.swap_apply_of_ne_of_ne (d.pc j t).symm (d.pc k t).symm,
      Equiv.swap_apply_self] at l
    exact hi ⟨t,l⟩
  rw [edit,dif_neg ne]
  rw [ef,eg,Equiv.swap_apply_self]

def shuffle (f g : J → J) : α :=
  ⟨d.edit id f g,d.edit id f g,d.undo 1 f g,d.undo 1 f g⟩

def exchange (j : J) : α :=
  ⟨d.edit (Equiv.swap blank j) (fun _ => blank) (fun _ => j),
   d.edit (Equiv.swap blank j) (fun _ => blank) (fun _ => j),
   d.undo (Equiv.swap blank j) (fun _ => blank) (fun _ => j),
   d.undo (Equiv.swap blank j) (fun _ => blank) (fun _ => j)⟩

#print axioms undo
#print axioms exchange
end Deck
end
end Graviterra.Switching
