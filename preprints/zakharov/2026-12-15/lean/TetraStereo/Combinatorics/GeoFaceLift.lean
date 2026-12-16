import TetraStereo.Combinatorics.GeoFaceInput

/-! Recover the canonical orientation and the three side tests from a
single table of unfiltered ten-site lift rows. -/
namespace Zakharov.Face
open Prepared

private theorem pair {α β : Type} {xs : List α} {ys : List β} {y : β}
    (len : ys.length = xs.length) (hy : y ∈ ys) :
    ∃ x ∈ xs, (x,y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons z ys =>
      rcases List.mem_cons.mp hy with rfl|h
      · exact ⟨x,by simp,by simp⟩
      · obtain ⟨u,hu,hp⟩ := ih (by simpa using len) h
        exact ⟨u,by simp [hu],by simp [hp]⟩

namespace Facet
def Listed (f : Facet) := ∃ k ∈ inputs.flatten, read k = f

def Valid (f : Facet) := f.tests = true ∧ (19 ≤ f.mass → f.Listed)

theorem Valid.large {f : Facet} (h : f.Valid) (hm : 19 ≤ f.mass) :
    (f.mass = 19 ∨ f.mass = 20) ∧
    f.mask.testBit (pos f.x f.y f.O) = true ∧
    ∃ g ∈ f.orientations, Anchor g.code := by
  obtain ⟨k,hm',rfl⟩ := h.2 hm
  obtain ⟨xs,hx,hk⟩ := List.mem_flatten.mp hm'
  obtain ⟨rs,hr,hp⟩ := pair no_drop hx
  have ok : verifyInput (rs,xs) = true := List.all_eq_true.mp raw_ok _ hp
  have hit : (read k).checked rs = true := List.all_eq_true.mp ok _ hk
  simp only [checked,h.1,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,List.any_eq_true,List.contains_iff_mem] at hit
  obtain ⟨⟨ma,hb⟩,g,hg,ha⟩ := hit
  exact ⟨ma,hb,g,hg,_,hr,ha⟩

theorem Valid.le {f : Facet} (h : f.Valid) : f.mass ≤ 20 := by
  by_contra! hgt
  have := (h.large (by omega)).1
  omega

theorem Valid.row {f : Facet} {m : ℕ} (h : f.Valid) (hm : f.mass ≤ m)
    (ho : f.O < 5) (hc : f.CA < 5) (hd : f.CB < 5) :
    localRow m f.edge f.C f.x f.y f.O := by
  have L := h.1
  simp only [tests,Bool.and_eq_true] at L
  have eq : f.edge.mass f.C + s f.x + s f.y + f.O = f.mass := by
    unfold edge Side.mass s x y mass; dsimp; omega
  unfold localRow
  rw [eq]
  refine ⟨hm,ho,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show f.x / 5 = f.AC by unfold x;omega,show f.x%5 = f.CA by unfold x;omega]
    exact L.1.1.1.1.2
  · rw [show f.y / 5 = f.BC by unfold y;omega,show f.y%5 = f.CB by unfold y;omega]
    exact L.1.1.1.2
  · rw [show f.x%5 = f.CA by unfold x;omega]
    have t := L.1.2
    unfold center at *
    simpa only [Nat.add_comm f.BA f.CA, Bool.or_comm (f.BA == 1)] using t
  · rw [show f.y%5 = f.CB by unfold y;omega]
    have t := L.1.1.2
    unfold center at *
    simpa only [Nat.add_comm f.AB f.CB, Bool.or_comm (f.AB == 1)] using t
  · rw [show f.x/5 = f.AC by unfold x;omega,show f.y/5 = f.BC by unfold y;omega]
    exact L.2
  · intro ht
    simpa only [mask,ht,beq_self_eq_true,if_true] using (h.large ht.ge).2.1
  · intro ht
    simpa only [mask,ht,show ((20:Nat) == 19) = false by decide, Bool.false_eq_true,if_false]
      using (h.large (by omega)).2.1

def Bounded (f : Facet) :=
  f.A<5 ∧ f.AB<5 ∧ f.BA<5 ∧ f.B<5 ∧ f.AC<5 ∧ f.O<5 ∧
  f.BC<5 ∧ f.CA<5 ∧ f.CB<5 ∧ f.C<5

theorem decode {f : Facet} (h : Bounded f) : read f.code = f := by
  rcases f with ⟨A,AB,BA,B,AC,O,BC,CA,CB,C⟩
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩
  simp only at *
  unfold read code digit
  congr 1 <;> norm_num <;> omega

theorem pop (k : ℕ) : population k = (read k).mass := by
  simp only [population,show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by decide,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,read,mass]
  omega

end Facet
assert_kernel_only Facet.Valid.large
assert_kernel_only Facet.Valid.row
end Zakharov.Face
