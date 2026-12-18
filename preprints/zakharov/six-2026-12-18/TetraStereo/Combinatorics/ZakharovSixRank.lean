import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank-two test at the exceptional cube face

Let F ⊆ K be a field extension (ℚ and its algebraic closure in the
application).  The F-subspace B is the rational frame in the three
height coordinates and T is the rational frame in the two measurements.
The F-subspace G of actual readings need not be contained in B.  Let C
be its K-span.  The question is whether the plane C has a basis in B.
-/

namespace Zakharov.Six.Rank

open Module Submodule

variable {F K V U : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
  [AddCommGroup U] [Module F U] [Module K U] [IsScalarTower F K U]

/-- Passing to the K-span can only reduce the dimension of an F-space. -/
theorem span_rank_le (K : Type*) [Field K] [Algebra F K] [Module K V]
    [IsScalarTower F K V] (A : Submodule F V) [FiniteDimensional F A] :
    finrank K (span K (A : Set V)) ≤ finrank F A := by
  let b := Module.finBasis F A
  have hb : span F (Set.range (A.subtype ∘ b)) = A := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  rw [← hb, span_span_of_tower F K, hb]
  simpa using (finrank_range_le_card (R := K) (A.subtype ∘ b))

/-- Restriction to a rational image and extension to K commute. -/
theorem map_span_frame (P : V →ₗ[K] U) (A : Submodule F V) :
    (span K (A : Set V)).map P =
      span K (A.map (P.restrictScalars F) : Set U) := by
  rw [Submodule.map_span]
  rfl

/-- A rational image that spans all measurement values over K already
contains every rational pair. -/
theorem map_eq_frame (P : V →ₗ[K] U) (A : Submodule F V)
    (T : Submodule F U) [FiniteDimensional F T]
    (hd : finrank F T = finrank K U)
    (h : A.map (P.restrictScalars F) ≤ T)
    (hs : (span K (A : Set V)).map P = ⊤) :
    A.map (P.restrictScalars F) = T := by
  haveI := Submodule.finiteDimensional_of_le h
  apply Submodule.eq_of_le_of_finrank_le h
  have hh := span_rank_le K (A.map (P.restrictScalars F))
  rw [← map_span_frame, hs, finrank_top] at hh
  exact hd.le.trans hh

/-- In the cube application P evaluates a height covector on two
independent differences at a shared vertex. -/
structure Evaluation (P : V →ₗ[K] U) (B : Submodule F V) (T : Submodule F U) :
    Prop where
  ambient : finrank K V = 3
  measurements : finrank K U = 2
  frame : finrank F B = 3
  rationalValues : finrank F T = 2
  spans : span K (B : Set V) = ⊤
  onto : Function.Surjective P
  rational : B.map (P.restrictScalars F) ≤ T

variable {P : V →ₗ[K] U} {B : Submodule F V} {T : Submodule F U}

namespace Evaluation

variable (e : Evaluation P B T)
include e

theorem kernel_line : finrank K (LinearMap.ker P) = 1 := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K V by rw [e.ambient]; decide)
  have h := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr e.onto, finrank_top, e.measurements, e.ambient] at h
  omega

theorem covers : B.map (P.restrictScalars F) = T := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank F T by rw [e.rationalValues]; decide)
  apply map_eq_frame P B T (e.rationalValues.trans e.measurements.symm) e.rational
  rw [e.spans, Submodule.map_top, LinearMap.range_eq_top.mpr e.onto]

/-- The one-dimensional kernel is generated over K by a rational vector.
Rank-nullity over F produces that vector without choosing coordinates. -/
theorem kernel_generator : ∃ b ∈ B, span K ({b} : Set V) = LinearMap.ker P := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank F B by rw [e.frame]; decide)
  haveI := Module.finite_of_finrank_pos (show 0 < finrank F T by rw [e.rationalValues]; decide)
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K V by rw [e.ambient]; decide)
  let Q : B →ₗ[F] T := ((P.restrictScalars F).domRestrict B).codRestrict T
    (fun a => e.rational ⟨a.val, a.property, rfl⟩)
  have hne : LinearMap.ker Q ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [e.rationalValues, e.frame]; decide)
  obtain ⟨b, hb, hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h : (b : V) ≠ 0 := fun h₀ => hb' (Subtype.ext h₀)
  refine ⟨b, b.property, Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr ?_) ?_⟩
  · exact show P b = 0 from congrArg Subtype.val (LinearMap.mem_ker.mp hb)
  · rw [e.kernel_line, finrank_span_singleton h]

end Evaluation

/-- Rationality in the frame B means that the rational points span the
whole space over the large field. -/
def RationalIn (B : Submodule F V) (C : Submodule K V) : Prop :=
  span K {v | v ∈ B ∧ v ∈ C} = C

namespace Evaluation

variable (e : Evaluation P B T) {G : Submodule F V} {C : Submodule K V}

include e

/-- If P vanishes on some nonzero vector of C, C contains its whole
kernel since the kernel has dimension one. -/
theorem kernel_le (hn : ¬ Function.Injective (P.domRestrict C)) :
    LinearMap.ker P ≤ C := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K V by rw [e.ambient]; decide)
  obtain ⟨c, hc, hc'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => hn (LinearMap.ker_eq_bot.mp h))
  have hm : (c : V) ∈ LinearMap.ker P := show P c = 0 from LinearMap.mem_ker.mp hc
  have hne : (c : V) ≠ 0 := fun h => hc' (Subtype.ext h)
  have hs : span K ({(c : V)} : Set V) = LinearMap.ker P :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr hm)
      (by rw [e.kernel_line, finrank_span_singleton hne])
  rw [← hs, Submodule.span_singleton_le_iff_mem]
  exact c.property

/-- Rank-one case. Every generating reading differs from a rational
lift of its two evaluations by a multiple of the rational kernel vector.
This works even when the generators are outside B. -/
theorem rational_of_kernel (hs : span K (G : Set V) = C)
    (hr : G.map (P.restrictScalars F) ≤ T)
    (hk : LinearMap.ker P ≤ C) : RationalIn B C := by
  let D := span K {v | v ∈ B ∧ v ∈ C}
  have hkd : LinearMap.ker P ≤ D := by
    obtain ⟨b, hb, he⟩ := e.kernel_generator
    rw [← he, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨hb, hk (by rw [← he]; exact mem_span_singleton_self b)⟩
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
  suffices span K (G : Set V) ≤ D from hs.ge.trans this
  apply Submodule.span_le.mpr
  intro g hg
  have hm : P g ∈ T := hr ⟨g, hg, rfl⟩
  rw [← e.covers] at hm
  obtain ⟨b, hb, hb'⟩ := hm
  have hbg : b - g ∈ LinearMap.ker P := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hb'
  have hg' : g ∈ C := by rw [← hs]; exact Submodule.subset_span hg
  have hbC : b ∈ C := by simpa using C.add_mem (hk hbg) hg'
  have hbD : b ∈ D := Submodule.subset_span ⟨hb, hbC⟩
  simpa using D.sub_mem hbD (hkd hbg)

/-- Rank-two case. Surjectivity on C implies the F-generators already
give *all* rational pairs, and injectivity identifies their lifts. -/
theorem readings_of_injective (hs : span K (G : Set V) = C)
    (hr : G.map (P.restrictScalars F) ≤ T)
    (hd : finrank K C = 2)
    (hi : Function.Injective (P.domRestrict C))
    {h : V} (hc : h ∈ C) (hp : P h ∈ T) : h ∈ G := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K C by rw [hd]; decide)
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K U by rw [e.measurements]; decide)
  haveI := Module.finite_of_finrank_pos (show 0 < finrank F T by rw [e.rationalValues]; decide)
  have ho : Function.Surjective (P.domRestrict C) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hd.trans e.measurements.symm)).mp hi
  have hm : G.map (P.restrictScalars F) = T := by
    apply map_eq_frame P G T (e.rationalValues.trans e.measurements.symm) hr
    rw [hs, ← LinearMap.range_domRestrict, LinearMap.range_eq_top.mpr ho]
  rw [← hm] at hp
  obtain ⟨g, hg, he⟩ := hp
  have hg' : g ∈ C := by rw [← hs]; exact Submodule.subset_span hg
  have hgh : (⟨g, hg'⟩ : C) = ⟨h, hc⟩ := hi he
  exact (show g = h from congrArg Subtype.val hgh) ▸ hg

end Evaluation

/-- Final dichotomy. If h is a rational covector lying in the K-plane of
the exceptional face, either that plane is rational, or h belongs to the
actual reading space of the face. Only in the latter alternative can h
be combined directly with readings on the other five faces. -/
theorem rank_two_test {G : Submodule F V} {C : Submodule K V} {h : V}
    (e : Evaluation P B T) (hs : span K (G : Set V) = C)
    (hr : G.map (P.restrictScalars F) ≤ T) (hd : finrank K C = 2)
    (hb : h ∈ B) (hc : h ∈ C) : RationalIn B C ∨ h ∈ G := by
  by_cases hi : Function.Injective (P.domRestrict C)
  · exact Or.inr (e.readings_of_injective hs hr hd hi hc (e.rational ⟨h, hb, rfl⟩))
  · exact Or.inl (e.rational_of_kernel hs hr (e.kernel_le hi))

section Sides

variable {q₀ q₁ r₀ r₁ : Submodule F V}

/-- One of the two vertices where a fixed side meets a pair of opposite
sides has full rational span, whenever the opposite sides have just one
common direction. -/
theorem adjacent_span (hd : finrank F B = 3)
    (hq₀ : q₀ ≤ B) (hq₁ : q₁ ≤ B) (hr₀ : r₀ ≤ B)
    (dq₀ : 2 ≤ finrank F q₀) (dq₁ : 2 ≤ finrank F q₁) (dr₀ : 2 ≤ finrank F r₀)
    (hl : finrank F (q₀ ⊓ q₁ : Submodule F V) ≤ 1) :
    q₀ ⊔ r₀ = B ∨ q₁ ⊔ r₀ = B := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank F B by omega)
  have hh : ∀ q : Submodule F V, q ≤ B → 2 ≤ finrank F q → q ⊔ r₀ ≠ B → q = r₀ := by
    intro q hq dq hn
    have hle := sup_le hq hr₀
    haveI := Submodule.finiteDimensional_of_le hle
    have hu : finrank F (q ⊔ r₀ : Submodule F V) < 3 := by
      by_contra h
      exact hn (Submodule.eq_of_le_of_finrank_le hle (by omega))
    exact (Submodule.eq_of_le_of_finrank_le (show q ≤ q ⊔ r₀ from le_sup_left)
      (by omega)).trans (Submodule.eq_of_le_of_finrank_le
        (show r₀ ≤ q ⊔ r₀ from le_sup_right) (by omega)).symm
  by_cases h : q₀ ⊔ r₀ = B
  · exact Or.inl h
  right
  by_contra h'
  rw [hh q₀ hq₀ dq₀ h, hh q₁ hq₁ dq₁ h', inf_idem] at hl
  omega

private theorem side_line (hd : finrank F B = 3)
    (hq₀ : q₀ ≤ B) (hq₁ : q₁ ≤ B)
    (dq₀ : 2 ≤ finrank F q₀) (dq₁ : 2 ≤ finrank F q₁) :
    1 ≤ finrank F (q₀ ⊓ q₁ : Submodule F V) := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank F B by omega)
  haveI := Submodule.finiteDimensional_of_le hq₀
  haveI := Submodule.finiteDimensional_of_le hq₁
  have := Submodule.finrank_sup_add_finrank_inf_eq q₀ q₁
  have := Submodule.finrank_mono (sup_le hq₀ hq₁)
  omega

end Sides

/-- The rational frame prevents rank loss on any of its subspaces. -/
theorem frame_rank {A : Submodule F V} (h : A ≤ B)
    (hB : finrank F B = 3) (hV : finrank K V = 3)
    (hs : span K (B : Set V) = ⊤) :
    finrank K (span K (A : Set V)) = finrank F A := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank F B by omega)
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K V by omega)
  haveI := Submodule.finiteDimensional_of_le h
  obtain ⟨D, hD⟩ := A.exists_isCompl
  let E := D ⊓ B
  haveI := Submodule.finiteDimensional_of_le (show E ≤ B from inf_le_right)
  have hu : A ⊔ E = B := by
    unfold E
    rw [← sup_inf_assoc_of_le D h, hD.sup_eq_top, top_inf_eq]
  have hi : A ⊓ E = ⊥ := by
    unfold E
    rw [← inf_assoc, hD.inf_eq_bot, bot_inf_eq]
  have hf := Submodule.finrank_sup_add_finrank_inf_eq A E
  rw [hu, hi, finrank_bot] at hf
  have hu' : span K (A : Set V) ⊔ span K (E : Set V) = ⊤ := by
    rw [← Submodule.span_union, ← span_span_of_tower F K, Submodule.span_union,
        A.span_eq, E.span_eq, hu, hs]
  have hk := Submodule.finrank_sup_add_finrank_inf_eq
    (span K (A : Set V)) (span K (E : Set V))
  rw [hu', finrank_top] at hk
  have := span_rank_le K A
  have := span_rank_le K E
  omega

/-- Two rational directions on the exterior plane suffice. -/
theorem rational_of_two {A : Submodule F V} {C : Submodule K V}
    (hB : finrank F B = 3) (hV : finrank K V = 3)
    (hs : span K (B : Set V) = ⊤) (hd : finrank K C = 2)
    (hb : A ≤ B) (hc : ∀ a ∈ A, a ∈ C)
    (ha : 2 ≤ finrank F A) : RationalIn B C := by
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K C by omega)
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (fun _ h => h.2))
  haveI := Module.finite_of_finrank_pos (show 0 < finrank K V by omega)
  rw [hd]
  rw [← frame_rank hb hB hV hs] at ha
  exact ha.trans (Submodule.finrank_mono
    (Submodule.span_mono (fun a h => ⟨hb h, hc a h⟩)))

/-- Input from two independent vertex differences. Their evaluations are
rational on each of the three faces meeting at the vertex. -/
def VertexTest (T : Submodule F U) (G q r : Submodule F V) : Prop :=
  ∃ P : V →ₗ[K] U, Function.Surjective P ∧ G.map (P.restrictScalars F) ≤ T ∧
    q.map (P.restrictScalars F) ≤ T ∧ r.map (P.restrictScalars F) ≤ T

/-- The exceptional RT, TT, TT argument when the exterior of the face
opposite R is the same plane C as the face. The H-space from the sides
is only assumed to lie in that plane. In particular its rank is not
assumed to be two. Two adjacent corners, one on each opposite side,
suffice for the evaluation argument. -/
theorem exceptional_face {G q₀ q₁ r₀ r₁ : Submodule F V} {C : Submodule K V}
    (hV : finrank K V = 3) (hU : finrank K U = 2)
    (hB : finrank F B = 3) (hT : finrank F T = 2)
    (hs : span K (B : Set V) = ⊤) (hd : finrank K C = 2)
    (hG : span K (G : Set V) = C)
    (hq₀ : q₀ ≤ B) (hq₁ : q₁ ≤ B) (hr₀ : r₀ ≤ B) (hr₁ : r₁ ≤ B)
    (dq₀ : 2 ≤ finrank F q₀) (dq₁ : 2 ≤ finrank F q₁)
    (dr₀ : 2 ≤ finrank F r₀) (dr₁ : 2 ≤ finrank F r₁)
    (hC : ∀ h ∈ (q₀ ⊓ q₁) ⊔ (r₀ ⊓ r₁), h ∈ C)
    (v₀ : VertexTest (K := K) T G q₀ r₀)
    (v₁ : VertexTest (K := K) T G q₁ r₀)
    (hn : (q₀ ⊓ q₁) ⊓ (r₀ ⊓ r₁) ⊓ G = ⊥) : RationalIn B C := by
  let H := (q₀ ⊓ q₁) ⊔ (r₀ ⊓ r₁)
  have hb : H ≤ B := sup_le (inf_le_left.trans hq₀) (inf_le_left.trans hr₀)
  by_cases h₂ : 2 ≤ finrank F H
  · exact rational_of_two hB hV hs hd hb hC h₂
  haveI := Module.finite_of_finrank_pos (show 0 < finrank F B by omega)
  haveI := Submodule.finiteDimensional_of_le hb
  have dq := side_line hB hq₀ hq₁ dq₀ dq₁
  have dr := side_line hB hr₀ hr₁ dr₀ dr₁
  have hq : q₀ ⊓ q₁ = H := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have hr : r₀ ⊓ r₁ = H := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
  have vt : ∃ P : V →ₗ[K] U, Evaluation P B T ∧ G.map (P.restrictScalars F) ≤ T := by
    have helper : ∀ q : Submodule F V, q ⊔ r₀ = B → VertexTest (K := K) T G q r₀ →
        ∃ P : V →ₗ[K] U, Evaluation P B T ∧ G.map (P.restrictScalars F) ≤ T := by
      intro q he hv
      obtain ⟨P, ho, hg, hp, hp'⟩ := hv
      refine ⟨P, ⟨hV, hU, hB, hT, hs, ho, ?_⟩, hg⟩
      rw [← he, Submodule.map_sup]
      exact sup_le hp hp'
    rcases adjacent_span hB hq₀ hq₁ hr₀ dq₀ dq₁ dr₀ (by rw [hq]; omega) with h|h
    · exact helper q₀ h v₀
    · exact helper q₁ h v₁
  obtain ⟨P, ep, hp⟩ := vt
  rw [hq] at dq
  obtain ⟨h, hh, hh'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp dq)
  rcases rank_two_test ep hG hp hd (hb hh) (hC h hh) with he|hg
  · exact he
  rw [hq, hr, inf_idem] at hn
  have hz : h ∈ H ⊓ G := ⟨hh, hg⟩
  rw [hn] at hz
  exact (hh' hz).elim

/-- Realization of a vertex test from two height differences d. Any
prescribed pair of values extends from their span to a height covector.
Rationality on these differences is the within-site condition. -/
theorem vertex_test_of_differences {W : Type*} [AddCommGroup W] [Module K W]
    {d : Fin 2 → W} (hd : LinearIndependent K d)
    (T : Submodule F (Fin 2 → K)) (G q r : Submodule F (W →ₗ[K] K))
    (hG : ∀ g ∈ G, (fun i => g (d i)) ∈ T)
    (hq : ∀ g ∈ q, (fun i => g (d i)) ∈ T)
    (hr : ∀ g ∈ r, (fun i => g (d i)) ∈ T) : VertexTest (K := K) T G q r := by
  let P : (W →ₗ[K] K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun g i => g (d i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro u
    let b := Basis.span hd
    obtain ⟨g, hg⟩ := (b.constr K u).exists_extend
    refine ⟨g, funext (fun i => ?_)⟩
    have h := LinearMap.congr_fun hg (b i)
    simpa [P, b] using h
  · rintro _ ⟨g, hg, rfl⟩
    exact hG g hg
  · rintro _ ⟨g, hg, rfl⟩
    exact hq g hg
  · rintro _ ⟨g, hg, rfl⟩
    exact hr g hg

/-- A site with more than two labels, no three collinear, supplies the
required pair of measurements whenever each incident reading gives
rational values on within-site differences. -/
theorem vertex_test_of_line_cap {W : Type*} [AddCommGroup W] [Module K W]
    (T : Submodule F (Fin 2 → K)) (G q r : Submodule F (W →ₗ[K] K))
    (hT : ∀ u : Fin 2 → K, (∀ i, ∃ x : F, algebraMap F K x = u i) → u ∈ T)
    (S : Finset W) (hc : 2 < S.card)
    (hl : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ∀ t : K, t • (b - a) ≠ c - a)
    (hw : ∀ g : W →ₗ[K] K, g ∈ G ∨ g ∈ q ∨ g ∈ r →
      ∀ a ∈ S, ∀ b ∈ S, ∃ x : F, algebraMap F K x = g (b - a)) :
    VertexTest (K := K) T G q r := by
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hc
  let d : Fin 2 → W := fun i => if i = 0 then c-a else b-a
  have hd : LinearIndependent K d := by
    rw [linearIndependent_fin2]
    exact ⟨sub_ne_zero.mpr hab.symm, hl a ha b hb c hc' hab hac hbc⟩
  have hh : ∀ g : W →ₗ[K] K, g ∈ G ∨ g ∈ q ∨ g ∈ r → (fun i => g (d i)) ∈ T := by
    intro g hg
    apply hT
    intro i
    unfold d
    split
    · exact hw g hg a ha c hc'
    · exact hw g hg a ha b hb
  exact vertex_test_of_differences hd T G q r (fun g hg => hh g (.inl hg))
    (fun g hg => hh g (.inr (.inl hg))) (fun g hg => hh g (.inr (.inr hg)))

end Zakharov.Six.Rank
