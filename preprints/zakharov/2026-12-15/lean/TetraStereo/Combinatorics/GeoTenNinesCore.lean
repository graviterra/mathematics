import TetraStereo.Combinatorics.GeoTenSearch
import TetraStereo.Combinatorics.GeoTenWitnessCheck

/-! # A checkable list of the surviving nine-site sets -/
namespace Zakharov.Ten

def sel (n s : ℕ) := (List.range n).filter s.testBit

def NineSum (P : List Point) (s : ℕ) : Prop :=
  ∃ a ∈ sel P.length s, ∃ b ∈ sel P.length s, ∃ c ∈ sel P.length s,
    ∀ k : Fin 3, ((sel P.length s).map (fun i => (P[i]?.getD 0) k)).sum =
      3 * ((P[a]?.getD 0) k + (P[b]?.getD 0) k + (P[c]?.getD 0) k)

theorem survives {n s : ℕ} {blocks wins : List ℕ}
    (upper : ∀ t : ℕ, t < 2^n → (∀ e ∈ blocks ++ wins, t &&& e ≠ e) → Count n t ≤ 8)
    (good : wins.all (fun w => Count n w == 9) = true)
    (hs : s < 2^n) (avoid : ∀ e ∈ blocks, s &&& e ≠ e)
    (hn : Count n s = 9) : s ∈ wins := by
  by_contra miss
  have ub : Count n s ≤ 8 := by
    apply upper s hs
    intro e mem
    rcases List.mem_append.mp mem with h|h
    · exact avoid e h
    intro he
    have hm : Count n e = 9 := eq_of_beq (List.all_eq_true.mp good _ h)
    have ne : e &&& s ≠ s := by
      rw [Nat.and_comm,he]
      rintro rfl
      exact miss h
    have lt := strict (s:=e) (a:=0) (by intro i hi;simp at hi) hs ne
    simp only [remove,Nat.and_zero,Nat.xor_zero,Nat.and_comm e s,he,hn,hm] at lt
    omega
  omega

assert_kernel_only survives
end Zakharov.Ten
