import TetraStereo.Combinatorics.LiftZNFour
import TetraStereo.Combinatorics.LiftZAtoms
/-! The support table permits reconstruction even when a face center is absent. -/
namespace Zakharov.Family.LiftZ.Nineteen
open Columns Eight Ten Finset Face

def unpack {α : Type} (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) (k : ℕ) :=
  f (k%9) (k/9%9) (k/81%9) (k/729%9) (k/6561%27) (k/177147%27) (k/4782969%27) (k/129140163)

theorem unpack_key {a b c d x y z w : ℕ} {α : Type}
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) (ha : a < 9) (hb : b < 9)
    (hc : c < 9) (hd : d < 9) (hx : x < 27) (hy : y < 27) (hz : z < 27) :
    unpack f (key a b c d x y z w) = f a b c d x y z w := by
  unfold unpack key
  congr 1 <;> omega

def rich (a b c d x y z w : ℕ) := decide (
  0 < o c ∧ 0 < o d ∧
  (0 < o b ∨ (0 < B x ∧ 0 < C x)) ∧
  (0 < o a ∨ (0 < B y ∧ 0 < C y) ∨
    (0 < o b ∧ 0 < B z ∧ 0 < C z) ∨ (0 < o b ∧ 0 < B w ∧ 0 < C w)))

set_option maxHeartbeats 3000000 in
theorem covered : codes.all (unpack rich) = true := by decide +kernel

def Reach (Y : Record) (a : I) :=
  0 < O Y a ∨ ∃ b c d, Distinct a b c d ∧ 0 < O Y c ∧ 0 < O Y d ∧
    0 < Eight.X Y c b ∧ 0 < Eight.X Y d b

variable {Y : Record} {a b c d : I}

set_option maxHeartbeats 2000000 in
theorem data_of (hd : Distinct a b c d) (h : CutRules Y) (acc : accepted Y a b c d) :
    (∃ k ∈ codes, freq Y a b c d = unpack raw k) ∧
    Reach Y a ∧ Reach Y b ∧ Reach Y c ∧ Reach Y d := by
  unfold accepted forms19 at acc
  have mem := List.contains_iff_mem.mp acc
  have get {α : Type} (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :=
    unpack_key f (rdecode h a).1 (rdecode h b).1 (rdecode h c).1 (rdecode h d).1
      (pdecode h b c d a).1 (pdecode h a c d b).1 (pdecode h a b d c).1 (w:=pack Y a b c d)
  refine ⟨⟨_,mem,(frequency h).trans (get raw).symm⟩,?_⟩
  have hc := List.all_eq_true.mp covered _ mem
  rw [get rich,rich] at hc
  simp only [decide_eq_true_eq,fun j => (rdecode h j).2.1,
    fun i j k l => (pdecode h i j k l).2.2.1,fun i j k l => (pdecode h i j k l).2.2.2] at hc
  obtain ⟨pc,pd,pb,pa⟩ := hc
  refine ⟨?_,?_,Or.inl pc, Or.inl pd⟩
  · rcases pa with pa|⟨l,r⟩|⟨p,l,r⟩|⟨p,l,r⟩
    · exact Or.inl pa
    · exact Or.inr ⟨b,c,d,hd,pc,pd,l,r⟩
    · exact Or.inr ⟨c,b,d,by unfold Distinct at hd ⊢;grind,p,pd,l,r⟩
    · exact Or.inr ⟨d,b,c,by unfold Distinct at hd ⊢;grind,p,pc,l,r⟩
  · rcases pb with pb|⟨l,r⟩
    · exact Or.inl pb
    · exact Or.inr ⟨a,c,d,by unfold Distinct at hd ⊢;grind,pc,pd,l,r⟩

assert_kernel_only data_of
end Zakharov.Family.LiftZ.Nineteen
