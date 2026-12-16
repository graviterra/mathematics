import TetraStereo.Combinatorics.SlotDegree

/-! # Contract a quartic by two affine forms

A carrier is silent if pairing its form with any of the carrier forms
annihilates every member of the lifted family.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}

abbrev Square5 := Sym (Option (Fin 5)) 2 → ℚ

def prependCubic (j : Option (Fin 5)) (l : Sym (Option (Fin 5)) 2) :
    Sym (Option (Fin 5)) 3 :=
  ⟨j ::ₘ l.val,by simp⟩

noncomputable def lowerCubic (g : Form5) : Cubic5 →ₗ[ℚ] Square5 where
  toFun u l := ∑ j, g j * u (prependCubic j l)
  map_add' u v := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c u := by ext; simp [mul_add,mul_sum,mul_left_comm]

noncomputable def twice (g f : Form5) (T : Quartic5) : Square5 :=
  lowerCubic g (contract T f)

theorem twice_comm (g f : Form5) (T : Quartic5) : twice g f T = twice f g T := by
  funext l
  change (∑ j, g j * ∑ k, f k * T (prepend5 k (prependCubic j l))) =
    ∑ j, f j * ∑ k, g k * T (prepend5 k (prependCubic j l))
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have eq : prepend5 j (prependCubic k l) = prepend5 k (prependCubic j l) :=
    Subtype.ext (Multiset.cons_swap _ _ _)
  rw [eq,mul_left_comm]

def squareAt (x : Fin 5 → ℤ) (l : Sym (Option (Fin 5)) 2) : ℚ :=
  ((l.val.map (fun j => j.elim 1 x)).prod : ℤ)

theorem lower_cubicAt (g : Form5) (x : Fin 5 → ℤ) :
    lowerCubic g (cubicAt x) = valueAt x g • squareAt x := by
  funext l
  change ∑ j, g j * cubicAt x (prependCubic j l) = _
  rw [Fintype.sum_option]
  simp [cubicAt,prependCubic,squareAt,valueAt,add_mul,sum_mul,mul_assoc]

def SilentAt (b : Fin 5 → Row (Fin n)) (f : Finset (Fin n) → Form5)
    (T : ClassSpace b →ₗ[ℚ] Quartic5) (F : Finset (Fin n)) : Prop :=
  ∀ G ∈ nontrivialPeaks b, ∀ x : ClassSpace b, twice (f G) (f F) (T x) = 0

assert_kernel_only twice_comm
assert_kernel_only lower_cubicAt
#print axioms Zakharov.Lattice.twice_comm
end Zakharov.Lattice
