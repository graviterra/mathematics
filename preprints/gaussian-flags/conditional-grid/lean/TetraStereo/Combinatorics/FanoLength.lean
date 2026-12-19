import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! A quantitative Fano obstruction directly on finite abelian groups.
No freeness, prime-power assumption, or common exponent is required. -/
namespace Graviterra.FanoLength
open AddSubgroup
noncomputable section
variable {V : Type*} [AddCommGroup V] [Finite V]
local notation "S" => AddSubgroup V

def L (A : S) := Real.log (Nat.card A)
def miss (A B : S) := L A - L (A ⊓ B)

lemma mono {A B : S} (h : A ≤ B) : L A ≤ L B :=
  Real.log_le_log (by exact_mod_cast (Nat.card_pos (α := A)))
    (by exact_mod_cast AddSubgroup.card_le_of_le h)

lemma rel (A B : S) : Real.log (B.relIndex A) = miss A B := by
  have eq : B.relIndex A * Nat.card ↥(A ⊓ B) = Nat.card A := by
    apply mul_left_cancel₀ (show A.index ≠ 0 from FiniteIndex.index_ne_zero)
    rw [← mul_assoc, mul_comm A.index, inf_comm A B,
      ← inf_relIndex_right B A, relIndex_mul_index inf_le_right,
      index_mul_card, index_mul_card]
  have hp : 0 < B.relIndex A := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at eq
    exact (Nat.card_pos (α := A)).ne eq
  have aux := congrArg (fun m : ℕ => Real.log (m:ℝ)) eq
  dsimp at aux
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast
      (Nat.card_pos (α := ↥(A ⊓ B))).ne')] at aux
  exact eq_sub_of_add_eq aux

lemma modular (A B : S) : L (A ⊔ B) + L (A ⊓ B) = L A + L B := by
  have h := rel (A ⊔ B) B
  rw [relIndex_sup_right, rel] at h
  unfold miss at h
  rw [inf_of_le_right (show B ≤ A ⊔ B from le_sup_right)] at h
  linarith

lemma map_loss {A B : S} (f : V →+ V) (h : A ≤ B) :
    L (B.map f) ≤ L (A.map f) + (L B - L A) := by
  have hm (C : S) : L (C.map f) = miss C f.ker := by
    rw [← rel, relIndex_ker]; rfl
  rw [hm, hm]
  unfold miss
  linarith only [mono (show A ⊓ f.ker ≤ B ⊓ f.ker from inf_le_inf h le_rfl)]

lemma shrink {U W : S} (h : U ≤ W) (A : S) :
    L (A ⊔ W) ≤ L (A ⊔ U) + (L W - L U) := by
  linarith only [modular A W, modular A U,
    mono (show A ⊓ U ≤ A ⊓ W from inf_le_inf le_rfl h)]

lemma intersect {U W : S} (h : U ≤ W) (A : S) :
    L (A ⊓ W) ≤ L (A ⊓ U) + (L W - L U) := by
  linarith only [modular A W, modular A U, mono (sup_le_sup_left h A)]

lemma discard (G A F B : S) :
    miss G (A ⊔ (F ⊓ B)) ≤ miss G (A ⊔ F) + miss F B := by
  unfold miss
  linarith only [intersect (sup_le_sup_left (show F ⊓ B ≤ F from inf_le_left) A) G,
    shrink (show F ⊓ B ≤ F from inf_le_left) A]

lemma both (G A B : S) : miss G (A ⊓ B) ≤ miss G A + miss G B := by
  have m := modular (G ⊓ A) (G ⊓ B)
  rw [← inf_inf_distrib_left] at m
  unfold miss
  linarith only [m, mono (show (G ⊓ A) ⊔ (G ⊓ B) ≤ G from sup_le inf_le_left inf_le_left)]

lemma grow (G A B : S) : L (G ⊓ (A ⊔ B)) ≤ L (G ⊓ A) + L B := by
  have hn : 0 ≤ L (A ⊓ B) := by
    have h := mono (show (⊥ : S) ≤ A ⊓ B from bot_le)
    simpa [L] using h
  linarith only [intersect (show A ≤ A ⊔ B from le_sup_left) G, modular A B, hn]

def twice (V : Type*) [AddCommGroup V] : V →+ V := AddMonoidHom.id V + AddMonoidHom.id V

def good (A B C D E F G : S) :=
  G ⊓ (((A ⊔ (F ⊓ (B ⊔ C))) ⊓ (B ⊔ (E ⊓ (A ⊔ C)))) ⊓
    (C ⊔ (D ⊓ ((A ⊔ B) ⊓ (E ⊔ F)))))

omit [Finite V] in
/-- A compatible point doubles into the opposite plane, up to two
overlap groups in the initial three-coordinate frame. -/
theorem double_good (A B C D E F G : S) :
    (good A B C D E F G).map (twice V) ≤
    G ⊓ (((E ⊔ F) ⊔ (B ⊓ (A ⊔ C))) ⊔ (C ⊓ (A ⊔ B))) := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := AddSubgroup.mem_map.mp hx
  change g + g ∈ _
  simp only [good, AddSubgroup.mem_inf] at hg
  obtain ⟨hg, ⟨h₁,h₂⟩,h₃⟩ := hg
  obtain ⟨a, ha, f, hf, e₁⟩ := AddSubgroup.mem_sup.mp h₁
  obtain ⟨b, hb, e, he, e₂⟩ := AddSubgroup.mem_sup.mp h₂
  obtain ⟨c, hc, d, hd, e₃⟩ := AddSubgroup.mem_sup.mp h₃
  obtain ⟨hf,hf'⟩ := AddSubgroup.mem_inf.mp hf
  obtain ⟨he,he'⟩ := AddSubgroup.mem_inf.mp he
  obtain ⟨hd,hd'⟩ := AddSubgroup.mem_inf.mp hd
  obtain ⟨hd₁,hd₂⟩ := AddSubgroup.mem_inf.mp hd'
  obtain ⟨b',hb',c',hc',ef⟩ := AddSubgroup.mem_sup.mp hf'
  have hB : b - b' ∈ B ⊓ (A ⊔ C) := by
    refine AddSubgroup.mem_inf.mpr ⟨B.sub_mem hb hb', ?_⟩
    have hh : b - b' = a + c' - e := by
      rw [eq_sub_of_add_eq e₂, ← e₁, ← ef]
      abel
    rw [hh]
    exact (A ⊔ C).sub_mem (AddSubgroup.mem_sup.mpr ⟨a, ha, c', hc', rfl⟩) he'
  have hC : c - c' ∈ C ⊓ (A ⊔ B) := by
    refine AddSubgroup.mem_inf.mpr ⟨C.sub_mem hc hc', ?_⟩
    have hh : c - c' = a + b' - d := by
      rw [eq_sub_of_add_eq e₃, ← e₁, ← ef]
      abel
    rw [hh]
    exact (A ⊔ B).sub_mem (AddSubgroup.mem_sup.mpr ⟨a, ha, b', hb', rfl⟩) hd₁
  have hefd := (E ⊔ F).add_mem (AddSubgroup.mem_sup.mpr ⟨e,he,f,hf,rfl⟩) hd₂
  refine AddSubgroup.mem_inf.mpr ⟨G.add_mem hg hg, AddSubgroup.mem_sup.mpr
    ⟨_, AddSubgroup.mem_sup.mpr ⟨_,hefd,_,hB,rfl⟩,_,hC,?_⟩⟩
  rw [eq_sub_of_add_eq e₂, eq_sub_of_add_eq e₃, ← ef]
  abel

/-- Seven incidence losses and three independence losses control the
entire image of doubling on any chosen point of the Fano diagram. -/
theorem double_bound (A B C D E F G : S) :
    L (G.map (twice V)) ≤
      miss G (A ⊔ F) + miss G (B ⊔ E) + miss G (C ⊔ D) +
      miss F (B ⊔ C) + miss E (A ⊔ C) + miss D (A ⊔ B) + miss D (E ⊔ F) +
      L (B ⊓ (A ⊔ C)) + L (C ⊓ (A ⊔ B)) + L (G ⊓ (E ⊔ F)) := by
  let U := A ⊔ (F ⊓ (B ⊔ C))
  let W := B ⊔ (E ⊓ (A ⊔ C))
  let Y := C ⊔ (D ⊓ ((A ⊔ B) ⊓ (E ⊔ F)))
  have h₁ : miss G U ≤ miss G (A ⊔ F) + miss F (B ⊔ C) := discard _ _ _ _
  have h₂ : miss G W ≤ miss G (B ⊔ E) + miss E (A ⊔ C) := discard _ _ _ _
  have h₃ : miss G Y ≤ miss G (C ⊔ D) + miss D ((A ⊔ B) ⊓ (E ⊔ F)) :=
    discard _ _ _ _
  have h₄ : L (G.map (twice V)) ≤ L ((good A B C D E F G).map (twice V)) +
      miss G ((U ⊓ W) ⊓ Y) :=
    map_loss _ (show good A B C D E F G ≤ G from inf_le_left)
  linarith only [h₁,h₂,h₃,h₄,both D (A ⊔ B) (E ⊔ F),both G U W,both G (U ⊓ W) Y,
    mono (double_good A B C D E F G),grow G (E ⊔ F) (B ⊓ (A ⊔ C)),
    grow G ((E ⊔ F) ⊔ (B ⊓ (A ⊔ C))) (C ⊓ (A ⊔ B))]

def budget (A B C D E F G : S) (i j : ℝ) : Prop :=
  miss G (A ⊔ F) ≤ i ∧ miss G (B ⊔ E) ≤ i ∧ miss G (C ⊔ D) ≤ i ∧
  miss F (B ⊔ C) ≤ i ∧ miss E (A ⊔ C) ≤ i ∧ miss D (A ⊔ B) ≤ i ∧
  miss D (E ⊔ F) ≤ i ∧ L (B ⊓ (A ⊔ C)) ≤ j ∧ L (C ⊓ (A ⊔ B)) ≤ j ∧
  L (G ⊓ (E ⊔ F)) ≤ j

lemma one_point (A B C D E F G : S) {i j : ℝ} (h : budget A B C D E F G i j) :
    L (G.map (twice V)) ≤ 7*i + 3*j := by
  obtain ⟨a,b,c,d,e,f,g,p,q,r⟩ := h
  linarith only [a,b,c,d,e,f,g,p,q,r,double_bound A B C D E F G]

lemma length_sum (A B : S) : L (A ⊔ B) ≤ L A + L B := by
  have h := mono (show (⊥ : S) ≤ A ⊓ B from bot_le)
  have hn : 0 ≤ L (A ⊓ B) := by simpa [L] using h
  linarith only [modular A B, hn]

/-- At the ambient level three points suffice. The original labels
are A,B,C,D=A+B,E=A+C,F=B+C,G=A+B+C in the binary index space. -/
theorem ambient (A B C D E F G : S) {i j : ℝ}
    (a : budget G B C E D F A i j)
    (b : budget A G C F E D B i j)
    (c : budget A B G D F E C i j)
    (h : L (⊤ : S) - L (A ⊔ B ⊔ C) ≤ j) :
    L ((⊤ : S).map (twice V)) ≤ 21*i + 10*j := by
  have m := map_loss (twice V) (show A ⊔ B ⊔ C ≤ (⊤ : S) from le_top)
  rw [AddSubgroup.map_sup, AddSubgroup.map_sup] at m
  linarith only [one_point _ _ _ _ _ _ _ a, one_point _ _ _ _ _ _ _ b,
    one_point _ _ _ _ _ _ _ c, h, m,
    length_sum (A.map (twice V)) (B.map (twice V)),
    length_sum (A.map (twice V) ⊔ B.map (twice V)) (C.map (twice V))]
end
end Graviterra.FanoLength
#print axioms Graviterra.FanoLength.double_good
#print axioms Graviterra.FanoLength.double_bound
#print axioms Graviterra.FanoLength.ambient
