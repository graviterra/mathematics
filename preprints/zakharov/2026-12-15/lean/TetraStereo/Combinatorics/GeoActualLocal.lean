import TetraStereo.Combinatorics.GeoActualCatalog

/-! A large side is looked up directly. Small sides use only
the inequalities on the three lines through the center. -/
namespace Zakharov.Actual
open Face

def Simple (f : Facet) :=
    f.CA+f.BA+f.O ≤ 9 ∧ f.CB+f.AB+f.O ≤ 9 ∧ f.AC+f.BC+f.O ≤ 9

def Legal (f : Facet) := Simple f ∧ (19 ≤ f.mass → f.Listed)

theorem large {f : Facet} (h : f.Listed) :
    (f.mass = 19 ∨ f.mass = 20) ∧
    (mask f).testBit (pos f.x f.y f.O) = true ∧
    ∃ g ∈ f.orientations, g.code ∈ registry.edges := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨l,hg,hm⟩ := List.mem_flatten.mp hk
  have ok := List.all_eq_true.mp (List.all_eq_true.mp catalog _ hg) _ hm
  simp only [accept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at ok
  obtain ⟨⟨ma,hb⟩,g,hg,ha⟩ := ok
  exact ⟨ma,hb,g,hg,by rw [ha];exact Ten.Book.mem _ _⟩

theorem le {f : Facet} (h : Legal f) : f.mass ≤ 20 := by
  by_contra! hgt
  have := (large (h.2 (by omega))).1
  omega

theorem low_bit (e : Side) {a i j c : ℕ} (hi : i<25) (hj : j<25) (hc : c<5)
    (hY : i%5 + e.p + c ≤ 9)
    (hZ : j%5 + e.u + c ≤ 9)
    (hM : i/5 + j/5 + c ≤ 9)
    (hT : e.mass a + s i + s j + c ≤ 18) :
    (low e a).testBit (pos i j (H i j c)) = true := by
  let r := pos i j (s i+s j)
  have l : (left i).testBit r = true := join_mem hj Nat.testBit_two_pow_self
  have t : (right j).testBit r = true := join_mem hi Nat.testBit_two_pow_self
  have hleft : (tabY e.p c).testBit r = true := by
    rw [tabY_eq]
    apply join_mem hi
    simp only [cap,decide_eq_true hY, if_true]
    exact l
  have hright : (tabZ e.u c).testBit r = true := by
    rw [tabZ_eq]
    apply join_mem hj
    simp only [cap,decide_eq_true hZ,if_true]
    exact t
  have m : (tabM c).testBit r = true := by
    rw [tabM_eq]
    apply join_mem hi
    apply join_mem hj
    rw [cap,if_pos (decide_eq_true hM)]
    exact Nat.testBit_two_pow_self
  have e1 : pos i j (H i j c) = 1250*c + r := by unfold r H pos; omega
  have e2 : r < 625 * (19-e.mass a-c) := by unfold r pos;omega
  unfold low
  apply join_mem hc
  rw [Nat.testBit_shiftLeft,e1, Nat.add_sub_cancel_left]
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨Nat.le_add_right _ _,⟨⟨⟨hleft,hright⟩,m⟩,e2⟩⟩

theorem legal_bit {f : Facet} {m : ℕ} (h : Legal f) (hf : f.Bounded) (hm : f.mass ≤ m)
    (ub : m ≤ 20) :
    (possible m f.C f.edge).testBit (pos f.x f.y (H f.x f.y f.O)) = true := by
  have eq : f.edge.mass f.C + s f.x + s f.y + f.O = f.mass := by
    unfold Facet.Bounded at hf
    unfold Facet.edge Side.mass s Facet.x Facet.y Facet.mass;dsimp;omega
  rw [possible,Nat.testBit_or,Bool.or_eq_true]
  by_cases hl : 19 ≤ f.mass
  · right
    rw [Nat.testBit_or,Bool.or_eq_true]
    obtain ⟨e,bit,_⟩ := large (h.2 hl)
    rcases e with e|e
    · left
      apply shift (eq.trans e)
      simpa only [mask,e,beq_self_eq_true,if_true] using bit
    · right
      rw [if_pos (beq_iff_eq.mpr (show m = 20 by omega))]
      apply shift (eq.trans e)
      simpa only [mask,e,show ((20:Nat) == 19) = false by decide,Bool.false_eq_true,if_false] using bit
  · left
    unfold Facet.Bounded at hf
    obtain ⟨⟨h1,h2,h3⟩,_⟩ := h
    apply low_bit <;> simp only [Facet.edge,Facet.x,Facet.y,s] at * <;> omega

assert_kernel_only legal_bit
end Zakharov.Actual
