import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Fano obstruction with the pencil deficit. The analytic hypotheses enter through explicit rank data.
The inclusion uses rational scalar division. The inequalities work in an arbitrary
distinguished lattice, without requiring a valuation on the full submodule lattice. -/

namespace Graviterra.Pencils

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem force (X Y Z D E F P Q R S : Submodule ℚ V)
    (hX : X ≤ Q ⊓ R) (hY : Y ≤ P ⊓ R) (hZ : Z ≤ P ⊓ Q)
    (hD : D ≤ R ⊓ S) (hE : E ≤ Q ⊓ S) (hF : F ≤ P ⊓ S) :
    (D ⊔ Z) ⊓ (E ⊔ Y) ⊓ (F ⊔ X) ≤ S ⊔ (P ⊓ Q ⊓ R) := by
  intro g hg
  obtain ⟨d, hd, z, hz, hdz⟩ := Submodule.mem_sup.mp hg.1.1
  obtain ⟨e, he, y, hy, hey⟩ := Submodule.mem_sup.mp hg.1.2
  obtain ⟨f, hf, x, hx, hfx⟩ := Submodule.mem_sup.mp hg.2
  let h := g - x - y - z
  have hp : h ∈ P := by
    have eq : h = f - y - z := by unfold h; rw [← hfx]; abel
    rw [eq]
    exact P.sub_mem (P.sub_mem (hF hf).1 (hY hy).1) (hZ hz).1
  have hq : h ∈ Q := by
    have eq : h = e - x - z := by unfold h; rw [← hey]; abel
    rw [eq]
    exact Q.sub_mem (Q.sub_mem (hE he).1 (hX hx).1) (hZ hz).2
  have hr : h ∈ R := by
    have eq : h = d - x - y := by unfold h; rw [← hdz]; abel
    rw [eq]
    exact R.sub_mem (R.sub_mem (hD hd).1 (hX hx).2) (hY hy).2
  have hs : d + e + f ∈ S := S.add_mem (S.add_mem (hD hd).2 (hE he).2) (hF hf).2
  have ht : h ∈ P ⊓ Q ⊓ R := ⟨⟨hp, hq⟩, hr⟩
  have eq : (2 : ℚ) • g = d + e + f + -h := by
    have ed : d = g - z := eq_sub_of_add_eq hdz
    have ee : e = g - y := eq_sub_of_add_eq hey
    have ef : f = g - x := eq_sub_of_add_eq hfx
    unfold h
    rw [ed, ee, ef, two_smul]
    abel
  have twice : (2 : ℚ) • g ∈ S ⊔ (P ⊓ Q ⊓ R) := by
    rw [eq]
    exact Submodule.mem_sup.mpr ⟨_, hs, _, (P ⊓ Q ⊓ R).neg_mem ht, rfl⟩
  simpa [smul_smul] using (S ⊔ (P ⊓ Q ⊓ R)).smul_mem ((2 : ℚ)⁻¹) twice

variable {L : Type*} [Lattice L]

structure Rank (L : Type*) [Lattice L] where
  r : L → ℝ
  mono : Monotone r
  val : ∀ a b, r (a ⊓ b) + r (a ⊔ b) = r a + r b

variable (m : Rank L)

theorem loss {a b : L} (h : a ≤ b) (c : L) :
    m.r a - m.r (a ⊓ c) ≤ m.r b - m.r (b ⊓ c) := by
  have e := m.mono (sup_le_sup h (le_refl c))
  linarith [m.val a c, m.val b c]

structure Pencil (m : Rank L) (A B G : L) (q α β u : ℝ) : Prop where
  first : m.r A = q^2 - α
  second : m.r B = q^2 - α
  overlap : m.r (A ⊓ B) ≤ q * (q^2 - α)
  cover : m.r (G ⊔ (A ⊔ B)) ≤ q * (2*q - q^2 + β) - u

theorem cost {A B G : L} {q α β u : ℝ} (h : Pencil m A B G q α β u) :
    m.r G - m.r (G ⊓ (A ⊔ B)) ≤ (2-q)*α+q*β-u := by
  linarith only [m.val A B, m.val G (A ⊔ B), h.first, h.second, h.overlap, h.cover]

theorem threshold {X Y Z D E F G S T : L} {q α β u : ℝ}
    (p₁ : Pencil m D Z G q α β u) (p₂ : Pencil m E Y G q α β u)
    (p₃ : Pencil m F X G q α β u)
    (inc : (D ⊔ Z) ⊓ (E ⊔ Y) ⊓ (F ⊔ X) ≤ S ⊔ T)
    (g : m.r G = q^2 - α) (gs : m.r (G ⊓ S) = q * (q^2 - α))
    (t : m.r T = q^3) (cap : D ⊓ Z ≤ T ⊓ S) :
    q^2 * (1-q) ≤ (7-3*q)*α + 3*q*β-3*u := by
  let A := G ⊓ (D ⊔ Z)
  let B := A ⊓ (E ⊔ Y)
  let C := B ⊓ (F ⊔ X)
  have aG : A ≤ G := inf_le_left
  have bG : B ≤ G := le_trans inf_le_left aG
  have cG : C ≤ G ⊓ (S ⊔ T) := by
    refine le_inf (le_trans inf_le_left bG) (le_trans ?_ inc)
    unfold C B A
    exact le_inf (le_trans inf_le_left (le_inf (le_trans inf_le_left inf_le_right)
        inf_le_right)) inf_le_right
  have add : m.r (G ⊓ (S ⊔ T)) - m.r (G ⊓ S) ≤ m.r T - m.r (T ⊓ S) := by
    have e := m.mono (show G ⊔ S ≤ G ⊔ (S ⊔ T) from
      sup_le_sup le_rfl le_sup_left)
    rw [inf_comm T S]
    linarith only [e, m.val G S, m.val G (S ⊔ T), m.val S T]
  have first : m.r G - m.r (G ⊓ (D ⊔ Z)) ≤
      (2-q)*α + q*β-u + m.r (T ⊓ S) - q*(q^2-α) := by
    linarith only [m.val D Z, m.val G (D ⊔ Z), p₁.first, p₁.second, p₁.cover, m.mono cap]
  have low : m.r G - m.r C ≤ 3*((2-q)*α+q*β-u) + m.r (T ⊓ S) - q*(q^2-α) := by
    have ha := loss m aG (E ⊔ Y)
    have hb := loss m bG (F ⊔ X)
    dsimp only [C,B,A] at ha hb ⊢
    linarith only [ha, hb, first, cost m p₂, cost m p₃]
  linarith only [low, m.mono cG, add, g, gs, t]

/-- A2 on four constructs recovers distributivity of the outside cut. -/
theorem independent_split {A B Z : L} {q : ℝ}
    (strict : StrictMono m.r)
    (a : m.r (A ⊓ Z) = q * m.r A)
    (b : m.r (B ⊓ Z) = q * m.r B)
    (ab : m.r ((A ⊓ B) ⊓ Z) = q * m.r (A ⊓ B))
    (s : m.r ((A ⊔ B) ⊓ Z) = q * m.r (A ⊔ B)) :
    (A ⊔ B) ⊓ Z = (A ⊓ Z) ⊔ (B ⊓ Z) := by
  have e : ((A ⊓ Z) ⊓ (B ⊓ Z)) = (A ⊓ B) ⊓ Z := by
    apply le_antisymm
    · exact le_inf (le_inf (le_trans inf_le_left inf_le_left)
        (le_trans inf_le_right inf_le_left)) (le_trans inf_le_left inf_le_right)
    · exact le_inf (le_inf (le_trans inf_le_left inf_le_left) inf_le_right)
        (le_inf (le_trans inf_le_left inf_le_right) inf_le_right)
  have le : (A ⊓ Z) ⊔ (B ⊓ Z) ≤ (A ⊔ B) ⊓ Z :=
    sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  by_contra ne
  have eq := m.val (A ⊓ Z) (B ⊓ Z)
  rw [e] at eq
  linarith only [strict (lt_of_le_of_ne le (Ne.symm ne)), eq, a, b, ab, s,
    congrArg (fun t : ℝ => q * t) (m.val A B)]

theorem budget {H X Z K : L} (hz : H ≤ Z) (hk : H ≤ K) (xk : X ≤ K)
    {q α β u v e f : ℝ}
    (x : m.r X = q)
    (h : m.r H = q*(1-((1-q)^2-β))-u)
    (k : m.r K = 1-((1-q)*(1-(q^2-α))-v))
    (eh : m.r (H ⊓ X) = q^2-e)
    (ek : m.r (K ⊔ Z) = 1-(1-q)^2+f)
    (xz : m.r (X ⊔ Z) = 1-(1-q)^2) :
    e + f ≤ u+v-(1-q)*α-q*β := by
  have inc : H ⊔ X ≤ K ⊓ (X ⊔ Z) :=
    le_inf (sup_le hk xk) (sup_le (le_trans hz le_sup_right) le_sup_left)
  have a : K ⊔ (X ⊔ Z) = K ⊔ Z := by
    rw [← sup_assoc, sup_eq_left.mpr xk]
  have eq := m.val K (X ⊔ Z)
  rw [a] at eq
  linarith only [eq, m.val H X, x, h, k, eh, ek, xz, m.mono inc]

theorem increment {A B : L} (H : L) (ha : H ≤ B) :
    m.r (B ⊔ A) - m.r B ≤ m.r A - m.r (A ⊓ H) := by
  linarith only [m.val A B, m.mono (inf_le_inf (le_refl A) ha),
    show m.r (B ⊔ A) = m.r (A ⊔ B) by rw [sup_comm]]

theorem trim {H A B C : L} {e : ℝ}
    (a : m.r A - m.r (A ⊓ H) ≤ e)
    (b : m.r B - m.r (B ⊓ H) ≤ e)
    (c : m.r C - m.r (C ⊓ H) ≤ e) :
    m.r (A ⊔ B ⊔ C) - m.r H ≤ 3*e := by
  have i : H ≤ H ⊔ A := le_sup_left
  have j : H ≤ H ⊔ A ⊔ B := le_trans i le_sup_left
  have k : A ⊔ B ⊔ C ≤ H ⊔ A ⊔ B ⊔ C :=
    sup_le_sup (sup_le_sup le_sup_right le_rfl) le_rfl
  linarith only [a,b,c,m.mono k,increment m (A := A) H le_rfl,
    increment m (A := B) H i, increment m (A := C) H j]

theorem coupled {q α β u v e f : ℝ}
    (direct : q^2*(1-q) ≤ (7-3*q)*α + 3*q*β-3*u)
    (dual : (1-q)^2*q ≤ (7-3*(1-q))*β + 3*(1-q)*α-3*v)
    (share : e+f ≤ u+v-(1-q)*α-q*β)
    (t : u ≤ 3*e) (s : v ≤ 3*f) :
    2*q*(1-q) ≤ (11-3*q)*α+(8+3*q)*β := by
  linarith only [direct,dual,share,t,s]

theorem at_median {α β : ℝ}
    (h : 2*(1/2:ℝ)*(1-1/2) ≤ (11-3*(1/2))*α+(8+3*(1/2))*β) :
    1/19 ≤ α+β ∧ 1/28 < α+β := by
  constructor <;> linarith

end Graviterra.Pencils

#print axioms Graviterra.Pencils.force
#print axioms Graviterra.Pencils.threshold
#print axioms Graviterra.Pencils.independent_split
#print axioms Graviterra.Pencils.budget
#print axioms Graviterra.Pencils.trim
#print axioms Graviterra.Pencils.coupled
#print axioms Graviterra.Pencils.at_median
