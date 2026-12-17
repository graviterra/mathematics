import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesCyclo
import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesAnchors
import TetraStereo.Combinatorics.UniversalMolJointMotion

/-!
# How many labels separate the eight placements?

Carbon labels remain fixed. Give every site an arbitrary additional
color. Within a sibling pair, exchanging hydrogens is permitted exactly
when their colors agree. Each pair receiving two distinct colors doubles
the number of classes, regardless of color coincidences between pairs.
The colors govern only permitted matching, leaving all constraints fixed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open HexagonStrip HexagonCage Source.Replay.Cyclo Division

variable {A : Type} [DecidableEq A] {n : ℕ}

def colored (G : Scheme n) (color : Fin n → A) : Scheme n where
  moves := G.moves.filter (fun g => decide (∀ i, color (g i) = color i))
  identity := List.mem_filter.mpr ⟨G.identity,decide_eq_true (fun _ => rfl)⟩
  comp := by
    intro g h hg hh
    simp only [List.mem_filter,decide_eq_true_eq] at hg hh ⊢
    exact ⟨G.comp hg.1 hh.1,fun i => (hg.2 (h i)).trans (hh.2 i)⟩
  inverse := by
    intro g hg
    simp only [List.mem_filter,decide_eq_true_eq] at hg ⊢
    obtain ⟨h,hm,gh,hg'⟩ := G.inverse hg.1
    refine ⟨h,⟨hm,fun i => ?_⟩,gh,hg'⟩
    exact (hg.2 (h i)).symm.trans (congrArg color (congrFun gh i))

theorem colored_iff (G : Scheme n) (color : Fin n → A) (g : Fin n → Fin n) :
    g ∈ (colored G color).moves ↔ g ∈ G.moves ∧ ∀ i, color (g i) = color i := by
  simp [colored]

assert_kernel_only colored_iff

namespace Hydrogens

variable {G : Scheme 9}

theorem stable (sub : G.moves ⊆ scheme.moves) : Stable G cs := by
  intro p hp g hg
  obtain ⟨q,hd,hq⟩ := witness
  obtain ⟨f,hf,pr⟩ := related hp hq
  obtain ⟨b,_,eq⟩ := List.mem_map.mp (show f ∘ g ∈ bits.map flip from scheme.comp hf (sub hg))
  apply (Axis.transport_pose (proper_comp pr g) cs).mpr
  rw [Function.comp_assoc,← eq]
  exact preserves hq hd b

theorem free (sub : G.moves ⊆ scheme.moves) : Free G cs := by
  apply free_of_triangle 0 1 2
  · intro g hg x hx
    have m := (mem_iff.mp (sub hg)).1 x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> exact m.elim id id
  exact fun _ hp => (paired hp).positive

theorem census (sub : G.moves ⊆ scheme.moves) (k : ℕ) :
    Representatives G k (Realizes cs) ↔ k * size G = 8 := by
  rw [exact_division (stable sub) (free sub),eight,Option.some.injEq,eq_comm]

variable (color : Fin 9 → A)

def split : Bits :=
  (decide (color 3 ≠ color 4),decide (color 5 ≠ color 6),decide (color 7 ≠ color 8))

def weight (d : Bits) := d.1.toNat + d.2.1.toNat + d.2.2.toNat

def compatible (d b : Bits) : Bool :=
  !(d.1 && b.1 || d.2.1 && b.2.1 || d.2.2 && b.2.2)

theorem compatible_iff (b : Bits) :
    compatible (split color) b = true ↔ ∀ i, color (flip b i) = color i := by
  rcases b with ⟨x,y,z⟩
  have cond (g : Fin 9 → Fin 9) : (∀ i, color (g i) = color i) ↔
      (color (g 0) = color 0 ∧ color (g 1) = color 1 ∧ color (g 2) = color 2 ∧
       color (g 3) = color 3 ∧ color (g 4) = color 4 ∧ color (g 5) = color 5 ∧
       color (g 6) = color 6 ∧ color (g 7) = color 7 ∧ color (g 8) = color 8) := by
    constructor
    · intro h
      exact ⟨h _,h _,h _,h _,h _,h _,h _,h _,h _⟩
    rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ i
    fin_cases i <;> assumption
  rw [cond]
  cases x <;> cases y <;> cases z <;>
    simp [compatible,split,Source.Replay.Cyclo.flip] <;> grind

theorem colored_moves : (colored scheme color).moves =
    (bits.filter (compatible (split color))).map flip := by
  dsimp only [colored,scheme]
  rw [List.filter_map]
  congr 2
  funext b
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,compatible_iff]

theorem census_color (k : ℕ) :
    Representatives (colored scheme color) k (Realizes cs) ↔
      k = 2 ^ weight (split color) := by
  have sub : (colored scheme color).moves ⊆ scheme.moves :=
    fun _ hg => ((colored_iff _ _ _).mp hg).1
  have card : 2 ^ weight (split color) * size (colored scheme color) = 8 := by
    unfold size
    rw [colored_moves,List.toFinset_card_of_nodup, List.length_map]
    · exact (show ∀ d, 2 ^ weight d * (bits.filter (compatible d)).length = 8 by
        decide +kernel) _
    exact ((show bits.Nodup by decide +kernel).filter _).map flip_injective
  rw [census sub,← card]
  exact ⟨Nat.eq_of_mul_eq_mul_right (size_pos _),fun e => by rw [e]⟩

assert_kernel_only stable
assert_kernel_only free
assert_kernel_only census
assert_kernel_only compatible_iff
assert_kernel_only colored_moves
assert_kernel_only census_color

end Hydrogens
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
