import TetraStereo.Combinatorics.ZakharovSixExposure
import TetraStereo.Combinatorics.ZakharovSixCommon
import TetraStereo.Combinatorics.ZakharovSixPyramid
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A direction outside the silent images of its exposed supports

Reassemble a field-valued test from rational coordinates on its finite
dimensional image. This removes a terminal parent even when its silent
direction is transverse to the readings on every other parent.
-/

noncomputable section
namespace Zakharov.Six
open Finset
variable {K : Type} [Field K] [CharZero K] {n h k : ℕ}
  {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}
  {s : Finset (Fin n)} {v : Fin (k+1) → K}
  {f : Module.Dual K (Fin (k+1) → K)}

/-- Reconstruct a field-valued functional, without a finiteness
assumption on the degree of K over the rationals. -/
theorem realize_field (F : (Fin n → ℚ) →ₗ[ℚ] K)
    (hl : ∀ e, OnBase X s e → ¬ Detects (OnBase X s) Y e → F e = 0) :
    ∃ g : Module.Dual K (Fin (k+1) → K), ∀ e, OnBase X s e → g (weight Y e) = F e := by
  let B := Module.finBasis ℚ (LinearMap.range F)
  let l (i) := (B.coord i).comp F.rangeRestrict
  have van (i) (e) (he : OnBase X s e) (hn : ¬ Detects (OnBase X s) Y e) : l i e = 0 := by
    have h : F.rangeRestrict e = 0 := Subtype.ext (hl e he hn)
    rw [show l i e = B.coord i (F.rangeRestrict e) from rfl, h, map_zero]
  choose g hg using fun i => realize_test (l i) (van i)
  refine ⟨∑ i, (B i : K) • g i, fun e he => ?_⟩
  rw [LinearMap.sum_apply]
  have eq := congrArg (LinearMap.range F).subtype (B.sum_repr (F.rangeRestrict e))
  rw [map_sum] at eq
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq
  rw [LinearMap.smul_apply, hg i e he, map_smul, smul_eq_mul, Algebra.smul_def,
    mul_comm]
  change (↑(l i e) : K) * ↑(B i) = _
  simp [l]

/-- A reached direction is already in the field span of the images
missed by all tests ignoring that direction, in dual form. -/
theorem Reaches.missed {V : Submodule K (Fin (k+1) → K)}
    (reach : Reaches X Y s V) (hv : v ∈ V) (hf : f v ≠ 0) :
    ∃ d, OnBase X s d ∧ ¬ DetectsOff X Y s (Submodule.span K {v}) d ∧
      f (weight Y d) ≠ 0 := by
  by_contra! bad
  let R := LinearMap.id (R := K) - f.smulRight ((f v)⁻¹ • v)
  have rv : R v = 0 := by simp [R, smul_smul, hf]
  let F := (f.restrictScalars ℚ).comp (combine Y)
  have eq (d) : F d = f (weight Y d) := by rw [weight_eq_sum]; rfl
  obtain ⟨g,hg⟩ := realize_field (X := X) (Y := R ∘ Y) (s := s) F (by
    intro d hd hn
    rw [eq]
    apply bad d hd
    rintro ⟨a,ha,hq,had⟩
    have av := ha v (Submodule.subset_span (Set.mem_singleton v))
    have ar (e) : a (weight (R ∘ Y) e) = a (weight Y e) := by
      rw [weight_linear]
      simp [R, av]
    exact hn ⟨a, fun e he => by rw [ar]; exact hq e he, by rw [ar]; exact had⟩)
  have z := reach (f - g.comp R) (fun d hd => by
    rw [LinearMap.sub_apply, LinearMap.comp_apply, ← weight_linear, hg d hd, eq, sub_self]) v hv
  exact hf (by simpa [rv] using z)


/-- Only the exact supports of exposed comparisons have to share
a covector. A detector ignoring v protects even a nonterminal parent. -/
theorem exchange_exposed_covector (adm : Admissible X Y) (hf : f v ≠ 0)
    (allow : ∀ w, Exposed X Y (Submodule.span K {v}) w → Allows X Y (used w) f) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  let V := Submodule.span K ({v} : Set (Fin (k+1) → K))
  have hv : v ∈ V := Submodule.subset_span (Set.mem_singleton v)
  have nz : V ≠ ⊥ := fun h => hf (by
    rw [show v = 0 from (Submodule.mem_bot K).mp (h ▸ hv), map_zero])
  let C (s) := ∃ w, used w = s ∧ Exposed X Y V w
  let F := (f.restrictScalars ℚ).comp (combine Y)
  have eq (d) : F d = f (weight Y d) := by rw [weight_eq_sum]; rfl
  have le : silentSpan X Y C ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro e ⟨_,⟨w,rfl,hw⟩,he,hn⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, eq]
    exact allow w hw e he hn
  apply exchange_exposed adm nz (C := C) (fun w h => ⟨_, ⟨w,rfl,h⟩, Finset.Subset.refl _⟩)
  rintro _ ⟨w,rfl,hw⟩
  obtain ⟨d,hd,hn,hnz⟩ := hw.2.1.missed hv hf
  exact ⟨d, hd, hn, fun h => hnz ((eq d).symm.trans (le h))⟩

/-- On each active support, either the covector kills the silent
images, or one of those images spans the proposed escape line. -/
theorem exchange_escape (adm : Admissible X Y) (hf : f v ≠ 0)
    (cover : ∀ s, Active X s → ∀ e, OnBase X s e →
      ¬ Detects (OnBase X s) Y e → f (weight Y e) ≠ 0 →
        ∃ a : K, v = a • weight Y e) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  apply exchange_exposed_covector adm hf
  intro w hw e he hn
  by_contra ne
  obtain ⟨a,ha⟩ := cover _ ⟨w,rfl,hw.1⟩ e he hn ne
  obtain ⟨g,hg,hd⟩ := adm.localTest w hw.1
  have gz : g (weight Y e) = 0 := by
    by_contra h
    exact hn ⟨g,hg,h⟩
  have van : Submodule.span K {v} ≤ LinearMap.ker g := Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr (by rw [ha, map_smul, gz, smul_zero])))
  exact hw.2.2 ⟨g, fun _ h => van h, hg, hd⟩

/-- All undetectable images lie on one prescribed line. -/
def SilentLine (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (s : Finset (Fin n)) (v : Fin k → K) : Prop :=
  ∀ e, OnBase X s e → ¬ Detects (OnBase X s) Y e → ∃ a : K, weight Y e = a • v

theorem Allows.mono {t : Finset (Fin n)} (h : Allows X Y t f) (le : s ⊆ t) :
    Allows X Y s f := by
  intro e he hn
  exact h e (he.mono le) (fun ⟨g,hg,hd⟩ => hn ⟨g, fun d h => hg d (h.mono le), hd⟩)

theorem SilentLine.mono {t : Finset (Fin n)} (h : SilentLine X Y t v) (le : s ⊆ t) :
    SilentLine X Y s v := by
  intro e he hn
  exact h e (he.mono le) (fun ⟨g,hg,hd⟩ => hn ⟨g, fun d h => hg d (h.mono le), hd⟩)

/-- One arbitrary terminal direction can be added to a common-reading
cover, even if no single nonzero covector works on the enlarged cover. -/
theorem exchange_one_line (adm : Admissible X Y) (hf : f ≠ 0)
    (cover : ∀ s, Active X s → Allows X Y s f ∨ SilentLine X Y s v) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  by_cases hz : f v = 0
  · apply exchange_common adm (C := Active X) (fun s h _ => ⟨s,h,Finset.Subset.refl _⟩) hf
    intro s hs
    rcases cover s hs with a | b
    · exact a
    intro e he hn
    obtain ⟨a,ha⟩ := b e he hn
    rw [ha,map_smul,hz,smul_zero]
  apply exchange_escape adm hz
  intro s hs e he hn ne
  rcases cover s hs with a | b
  · exact (ne (a e he hn)).elim
  obtain ⟨a,ha⟩ := b e he hn
  have nz : a ≠ 0 := fun h => ne (by rw [ha,h,zero_smul,map_zero])
  exact ⟨a⁻¹, by rw [ha, inv_smul_smul₀ nz]⟩


/-- A first test b can vary from one parent to another. The common
covector need only be valid on comparisons surviving that first test.
In particular one can split a binary parent into two rational layers. -/
theorem exchange_after_test (adm : Admissible X Y) (hf : f v ≠ 0)
    (cover : ∀ w, weight X (delta w) = 0 →
      ∃ b : Module.Dual K (Fin (k+1) → K), b v = 0 ∧
      (∀ e, OnBase X (used w) e → ∃ q : ℚ, b (weight Y e) = (q : K)) ∧
      (b (weight Y (delta w)) = 0 → Allows X Y (used w) f)) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  apply exchange_exposed_covector adm hf
  intro w hw
  obtain ⟨b,hb,hq,ha⟩ := cover w hw.1
  apply ha
  by_contra hn
  have le : Submodule.span K {v} ≤ LinearMap.ker b :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hb))
  exact hw.2.2 ⟨b, fun _ h => le h, hq, hn⟩

namespace Pyramid.Middle
variable {m : Middle}

/-- Two short sides are incompatible with a total of 45 if every
side costs at most 25. The 26 cap would not suffice. -/
theorem two_heavy (hc : m.Caps) (hn : 45 ≤ m.mass)
    (hx : m.first ≤ 25 ∧ m.second ≤ 25 ∧ m.third ≤ 25) :
    (21 ≤ m.first ∧ 21 ≤ m.second) ∨ (21 ≤ m.second ∧ 21 ≤ m.third) ∨
      (21 ≤ m.first ∧ 21 ≤ m.third) := by
  have := hc.vertices
  have := hc.midpoints
  have ht := hc.nine
  unfold first second third at *
  unfold mass at hn
  omega



/-- At 43 one side is heavy, at most one side fails both terminal
tests, and a missing vertex forces both incident midpoints to be full. -/
theorem threshold (hc : m.Caps) (hn : 43 ≤ m.mass)
    (hx : m.first ≤ 25 ∧ m.second ≤ 25 ∧ m.third ≤ 25) :
    (21 ≤ m.first ∨ 21 ≤ m.second ∨ 21 ≤ m.third) ∧
    (m.first ≤ 18 → m.p ≤ 8 → 19 ≤ m.second ∨ m.q = 9) ∧
    (m.x = 0 → m.q = 9 ∧ m.r = 9 ∧ 21 ≤ m.first) ∧ 0 < m.p := by
  have := hc.vertices
  have := hc.midpoints
  have ht := hc.nine
  unfold first second third at *
  unfold mass at hn
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- In a normalized doubled triangle embedded in the ground, two
nonterminal sides cannot meet at a private ground vertex. The last
inequality uses the opposite side of the original pyramid. -/
theorem private_vertex (hc : m.Caps) {N L outside : ℕ}
    (hn : 97 ≤ N) (hy : 2*L < N) (ho : outside ≤ 25)
    (hi : N ≤ L + outside + m.x + m.q + m.r) (ha : 40 ≤ m.mass) :
    19 ≤ m.second ∨ 19 ≤ m.third := by
  have := hc.midpoints
  unfold mass at ha
  unfold second third
  omega

end Pyramid.Middle

/-- A side of weight at least 19 is assumed terminal, and one of
weight at least 21 rational. An extra ground reading is enough here. -/
def SideTest (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin (k+1) → K)
    (s : Finset (Fin n)) (a : ℕ) : Prop :=
  (19 ≤ a → ∃ v, SilentLine X Y s v) ∧ (21 ≤ a → RationalFace X Y s)

theorem pyramid_exchange {m : Pyramid.Middle} (hc : m.Caps) (hn : 45 ≤ m.mass)
    (hx : m.first ≤ 25 ∧ m.second ≤ 25 ∧ m.third ≤ 25)
    (adm : Admissible X Y) (hf : f ≠ 0) {A B C D : Finset (Fin n)}
    (cover : ∀ s, Active X s → s ⊆ A ∨ s ⊆ B ∨ s ⊆ C ∨ s ⊆ D)
    (ha : Allows X Y A f) (hb : SideTest X Y B m.first)
    (hc' : SideTest X Y C m.second) (hd : SideTest X Y D m.third) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  obtain ⟨h₁,h₂,h₃⟩ := Pyramid.Middle.nineteen hc hn
  have side : ∃ v, (Allows X Y B f ∨ SilentLine X Y B v) ∧
      (Allows X Y C f ∨ SilentLine X Y C v) ∧
      (Allows X Y D f ∨ SilentLine X Y D v) := by
    rcases Pyramid.Middle.two_heavy hc hn hx with ⟨b,c⟩ | ⟨c,d⟩ | ⟨b,d⟩
    · obtain ⟨v,hv⟩ := hd.1 h₃
      exact ⟨v,.inl ((hb.2 b).allows f),.inl ((hc'.2 c).allows f),.inr hv⟩
    · obtain ⟨v,hv⟩ := hb.1 h₁
      exact ⟨v,.inr hv,.inl ((hc'.2 c).allows f),.inl ((hd.2 d).allows f)⟩
    · obtain ⟨v,hv⟩ := hc'.1 h₂
      exact ⟨v,.inl ((hb.2 b).allows f),.inr hv,.inl ((hd.2 d).allows f)⟩
  obtain ⟨v,b,c,d⟩ := side
  apply exchange_one_line (v := v) adm hf
  intro s hs
  rcases cover s hs with l | l | l | l
  · exact .inl (ha.mono l)
  · exact b.imp (fun a => a.mono l) (fun a => a.mono l)
  · exact c.imp (fun a => a.mono l) (fun a => a.mono l)
  · exact d.imp (fun a => a.mono l) (fun a => a.mono l)


namespace Pyramid.Middle

variable {m : Middle}

/-- The last two masses admitted by the numerical reduction. -/
theorem top_masses {N A B h X Y : ℕ}
    (hn : 100 ≤ N) (hN : N = A + B + h) (hy : 2*Y < N) (hx : 2*X ≤ Y)
    (ha : A ≤ Y) (hh : h ≤ 9) (hb : B ≤ 42) :
    B = 42 ∧ h = 9 ∧ ((N = 100 ∧ A = 49 ∧ X ≤ 24) ∨
                     (N = 101 ∧ A = 50 ∧ X ≤ 25)) := by omega

/-- A side missing the 19 and middle-nine tests entails another
side reaching 21. -/
theorem heavy_at_42 (hc : m.Caps) (hn : m.mass = 42)
    (hs : m.first ≤ 18) (hp : m.p ≤ 8) :
    21 ≤ m.second ∨ 21 ≤ m.third := by
  have := hc.midpoints
  have ht := hc.nine
  unfold first second third at *
  unfold mass at hn
  omega

/-- Missing positions in a 42-label middle are rigid. -/
theorem missing_at_42 (hc : m.Caps) (hn : m.mass = 42)
    (hx : m.first ≤ 25 ∧ m.second ≤ 25 ∧ m.third ≤ 25) :
    (m.x = 0 → 24 ≤ m.first ∧ (m.q = 9 ∨ m.r = 9)) ∧
    (m.p = 0 → m.y = 9 ∧ m.z = 9 ∧ m.second = 25 ∧ m.third = 25) := by
  have := hc.vertices
  have := hc.midpoints
  have ht := hc.nine
  unfold first second third at *
  unfold mass at hn
  exact ⟨by omega, by omega⟩

/-- Two sides missing the terminality tests, numbered so their
other endpoints have nondecreasing loads. -/
theorem two_short (hc : m.Caps) (hn : m.mass = 42) (hx : m.first ≤ 25)
    (h₂ : m.second ≤ 18 ∧ m.q ≤ 8) (h₃ : m.third ≤ 18 ∧ m.r ≤ 8)
    (ho : m.y ≤ m.z) :
    m = ⟨1,8,9,8,8,8⟩ ∨ m = ⟨1,9,9,7,8,8⟩ ∨
    m = ⟨2,8,8,8,8,8⟩ ∨ m = ⟨2,8,9,8,7,8⟩ := by
  have := hc.vertices
  have := hc.midpoints
  have ht := hc.nine
  unfold first second third at *
  unfold mass at hn
  by_cases h : m.x = 1
  · by_cases he : m.y = 8
    · left; apply Middle.ext <;> dsimp <;> omega
    · right; left; apply Middle.ext <;> dsimp <;> omega
  right; right
  by_cases he : m.z = 8
  · left; apply Middle.ext <;> dsimp <;> omega
  · right; apply Middle.ext <;> dsimp <;> omega

/-- A section through the two-label endpoint has cap nine.
At nine its first entry would have to be one, three or four. -/
theorem no_279 {a b c p q : ℕ}
    (h : (a = 1 ∧ b = 4 ∧ c = 4) ∨ (a = 3 ∧ b = 3 ∧ c = 3) ∨
      (a = 4 ∧ b = 4 ∧ c = 1))
    (hv : p + q = 7 ∧ p ≤ 4 ∧ q ≤ 4)
    (lo : 2 + p + a ≤ 8) (hi : 2 + q + c ≤ 8) : False := by omega

end Pyramid.Middle

namespace SimplexFour

/-- Five distinct directions with all occupied sites of multiplicity
at least three. Each missing double-zero site removes four incidences. -/
theorem five_directions {N F C : ℕ}
    (incidence : 4*F + 8*C ≤ 100) (mass : N ≤ 3*F + 4*C) :
    N + 2*C ≤ 75 := by omega

/-- In the repeated-direction case, some sections through a center
have no corner. Pairs of type 22 sites remove distinct possible
four-label sites on the plane where the two repeated indices vanish. -/
theorem repeated_direction {N F C A B extra : ℕ}
    (incidence : 4*F + 4*C + 3*A + C ≤ 100)
    (incidence' : 4*F + 4*C + 3*A + 2*C ≤ 102)
    (sites : C ≤ 5 ∧ A+B ≤ 6 ∧ B ≤ 3)
    (pairs : extra ≤ 3 ∧ (2 ≤ B → extra ≤ 2) ∧ (B = 3 → extra = 0))
    (mass : N ≤ 3*F + extra + 4*C + 3*A + 3*B) :
    N ≤ 86 := by
  by_cases h : B = 3 <;> by_cases k : B = 2 <;> omega

/-- Four intersecting directions with irrational cross-ratio already
suffice. No reading or activity is assumed on the fifth facet.
T,F,C count exterior sites at fifth coordinates two, one and one
respectively. G,A,B are the three types on the remaining facet,
apart from the possible center there. -/
theorem four_facets {N M T F C G A B : ℕ}
    (hN : N < 2*M) (ext : M ≤ 3*(T+F) + 4*C)
    (facet : N ≤ M + 4*G + 3*(A+B) + 4)
    (caps : T ≤ 6 ∧ C ≤ 4 ∧ B ≤ 6)
    (slice : F+C ≤ 10)
    (inc : 4*(T+F+C) + 2*(G+A) + C ≤ 80)
    (pairs : (5 ≤ B → G ≤ 4) ∧ (B = 6 → G = 0))
    (centers : C = 4 → G + 2*T ≤ 12) : N ≤ 96 := by
  by_cases n : N ≤ 96
  · exact n
  have me : 49 ≤ M := by omega
  have hi : T+F+C = 16 ∨ (T+F+C = 15 ∧ C = 4) := by omega
  rcases hi with h | ⟨h,hc⟩
  · have g : G+A ≤ 7 := by omega
    rcases lt_or_ge B 5 with b | b
    · omega
    obtain ⟨p,q⟩ := pairs
    have := p b
    omega
  · have g : G+A ≤ 8 := by omega
    have := centers hc
    omega

end SimplexFour
end Zakharov.Six
