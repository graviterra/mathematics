import TetraStereo.Combinatorics.UniversalMolJointRename

/-!
# Two symmetry conventions for the four-cycle

A single transposition fixes the two ends of the first diagonal.
The eight rotations and reversals are exactly the permutations
preserving cycle adjacency.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename

abbrev Site := Fin 4

def turn (f : Bool) (k : Site) : Site → Site :=
  fun i => if f then k - i else k + i

def swap13 := turn true 0
def quarter := turn false 1

theorem turn_zero : turn false 0 = id := by
  funext i
  simp [turn]

theorem compose (f g : Bool) (k l : Site) :
    turn f k ∘ turn g l = turn (f ^^ g) (turn f k l) := by
  funext i
  cases f <;> cases g <;> simp [turn] <;> abel

def mirror : Scheme 4 where
  moves := [id,swap13]
  identity := by simp
  comp := by
    intro g h hg hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg hh ⊢
    rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;>
      first | left; rfl | right; rfl | left; funext i; fin_cases i <;> rfl
  inverse := by
    intro g hg
    refine ⟨g,hg,?_⟩
    suffices g ∘ g = id from ⟨this,this⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · rfl
    funext i
    fin_cases i <;> rfl

def cycles := (List.finRange 4).map (turn false) ++ (List.finRange 4).map (turn true)

theorem mem_cycles (g : Site → Site) : g ∈ cycles ↔ ∃ f k, turn f k = g := by
  simp [cycles,Bool.exists_bool]

def ringGroup : Scheme 4 where
  moves := cycles
  identity := (mem_cycles _).mpr ⟨false,0,turn_zero⟩
  comp := by
    intro g h hg hh
    obtain ⟨u,k,rfl⟩ := (mem_cycles _).mp hg
    obtain ⟨v,l,rfl⟩ := (mem_cycles _).mp hh
    exact (mem_cycles _).mpr ⟨_,_,(compose u v k l).symm⟩
  inverse := by
    intro g hg
    obtain ⟨u,k,rfl⟩ := (mem_cycles _).mp hg
    refine ⟨turn u (if u then k else -k), (mem_cycles _).mpr ⟨_,_,rfl⟩,?_⟩
    cases u <;> simp [compose,turn_zero,show ∀ k, turn false k (-k) = 0 from
      fun k => add_neg_cancel k,show ∀ k, turn false (-k) k = 0 from
      fun k => neg_add_cancel k,show ∀ k, turn true k k = 0 from fun k => sub_self k]

def Adj (i j : Site) := i+1 = j ∨ j+1 = i
instance (i j : Site) : Decidable (Adj i j) := by unfold Adj; infer_instance

theorem turn_adj : ∀ (f : Bool) (k i j : Site), Adj (turn f k i) (turn f k j) ↔ Adj i j := by
  decide +kernel

private theorem determine : ∀ a b c d : Site,
    Adj a b → Adj b c → Adj c d → c ≠ a → d ≠ b →
    ∃ f : Bool, turn f a 1 = b ∧ turn f a 2 = c ∧ turn f a 3 = d := by
  decide +kernel

theorem ring_iff (g : Site → Site) :
    g ∈ ringGroup.moves ↔ Function.Bijective g ∧ ∀ i j, Adj (g i) (g j) ↔ Adj i j := by
  constructor
  · intro h
    refine ⟨ringGroup.bijective h,?_⟩
    obtain ⟨f,k,rfl⟩ := (mem_cycles _).mp h
    exact turn_adj _ _
  rintro ⟨h,m⟩
  obtain ⟨f,u,v,w⟩ := determine (g 0) (g 1) (g 2) (g 3)
    ((m _ _).mpr (by decide)) ((m _ _).mpr (by decide)) ((m _ _).mpr (by decide))
    (h.1.ne (by decide)) (h.1.ne (by decide))
  apply (mem_cycles _).mpr
  refine ⟨f,g 0,?_⟩
  funext i
  fin_cases i
  · simp [turn]
  · exact u
  · exact v
  · exact w

theorem mirror_sub {g : Site → Site} (h : g ∈ mirror.moves) : g ∈ ringGroup.moves := by
  change g ∈ [id,swap13] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ringGroup.identity
  exact (mem_cycles _).mpr ⟨true,0,rfl⟩

#guard ringGroup.moves.length == 8
#guard mirror.moves.length == 2
assert_kernel_only ring_iff
assert_kernel_only mirror_sub

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
