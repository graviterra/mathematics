import TetraStereo.Combinatorics.UniversalMolJointRename
import TetraStereo.Combinatorics.UniversalMolJointSourceReplayEight

/-!
# One geometry for the three pairs of hydrogens in the triangle example

Fix the three numbered carbons. Permit an independent exchange of each
carbon's two attached hydrogens. Under the stated ideal bond and angle
data these eight permutations give exactly one way to match any two
solutions by a proper rigid motion.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Hydrogens
open HexagonStrip HexagonCage Source.Replay.Cyclo

def bits : List Bits :=
  [false,true].product ([false,true].product [false,true])

theorem full (b : Bits) : b ∈ bits := by
  revert b
  decide +kernel

theorem zero : flip (false,false,false) = id := by
  funext i
  fin_cases i <;> rfl

theorem twice (b : Bits) : flip b ∘ flip b = id :=
  funext (flip_invol b)

theorem add (x y : Bits) :
    flip x ∘ flip y = flip (x.1 ^^ y.1,x.2.1 ^^ y.2.1,x.2.2 ^^ y.2.2) := by
  funext i
  revert x y i
  decide +kernel

def scheme : Scheme 9 where
  moves := bits.map flip
  identity := List.mem_map.mpr ⟨_,full _,zero⟩
  comp := by
    intro g h hg hh
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hh
    exact List.mem_map.mpr ⟨_,full _,(add x y).symm⟩
  inverse := by
    intro g hg
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨_,List.mem_map.mpr ⟨x,full _,rfl⟩,twice x,twice x⟩

theorem mem_iff {g : Fin 9 → Fin 9} :
    g ∈ scheme.moves ↔ Source.Twins.Allowed sibling g ∧ Function.Injective g := by
  constructor
  · intro hg
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨flip_ok b,(flip_invol b).injective⟩
  rintro ⟨ok,inj⟩
  obtain ⟨b,rfl⟩ := flip_complete ok inj
  exact List.mem_map.mpr ⟨b,full _,rfl⟩

theorem realized : ∃ p, Realizes cs p := by
  obtain ⟨p,_,hp⟩ := witness
  exact ⟨p,hp⟩

variable {p q : Fin 9 → V}

theorem unique (hp : Realizes cs p) (hq : Realizes cs q) :
    ∃! g, g ∈ scheme.moves ∧ Proper p (q ∘ g) := by
  obtain ⟨g,⟨ok,fit⟩,_⟩ := one_geometry hp hq
  exact ⟨g,⟨mem_iff.mpr ⟨ok,g.injective⟩,fit⟩,
    fun _ h => (paired hq).unique (mem_iff.mp h.1).1 ok h.2 fit⟩

theorem related (hp : Realizes cs p) (hq : Realizes cs q) : Related scheme p q :=
  (unique hp hq).exists

assert_kernel_only full
assert_kernel_only zero
assert_kernel_only twice
assert_kernel_only add
assert_kernel_only mem_iff
assert_kernel_only realized
assert_kernel_only unique
assert_kernel_only related

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Hydrogens
