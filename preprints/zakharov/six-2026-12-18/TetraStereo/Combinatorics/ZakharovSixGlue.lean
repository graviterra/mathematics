import TetraStereo.Combinatorics.ZakharovSixCorrection

/-!
# Gluing on cancelling relations

A local rational replacement is only needed on the comparison differences
assigned to that group. The consistency equations are exactly the tuples
of local differences summing to zero. Their individual height images can
be rational in different frames. No assumption is made about the number
of shared labels, or the presence of any common reading on their union.
-/

noncomputable section
namespace Zakharov.Six
variable {G : Type} [Fintype G] {n h : ℕ} {K : Type} [Field K] [CharZero K]

/-- Glue rational pairs of linear functionals defined on overlapping
subspaces. It suffices that they take every cancellation to zero. -/
theorem glue_linear (V : G → Submodule ℚ (Fin n → ℚ))
    (F : G → (Fin n → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
    (hc : ∀ d : ∀ g, V g, (∑ g, (d g).val) = 0 → (∑ g, F g (d g).val) = 0) :
    ∃ Z : Fin n → Fin 2 → ℚ, ∀ g e, e ∈ V g → weight Z e = F g e := by
  classical
  let A := LinearMap.lsum ℚ (fun g => ↥(V g)) ℚ (fun g => (V g).subtype)
  let B := LinearMap.lsum ℚ (fun g => ↥(V g)) ℚ (fun g => (F g).comp (V g).subtype)
  have hab (d) (hd : A d = 0) : B d = 0 := by
    simp only [A, B, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply] at hd ⊢
    exact hc d hd
  obtain ⟨U, hU⟩ := factor_linear A B hab
  refine ⟨fun i => U (Pi.single i 1), fun g e he => ?_⟩
  have hu := hU (Pi.single g (⟨e, he⟩ : V g))
  simp only [A, B, LinearMap.lsum_piSingle, LinearMap.comp_apply, Submodule.subtype_apply] at hu
  rw [weight_eq_sum, ← hu]
  simpa only [map_sum, map_smul] using (congrArg U (pi_eq_sum_univ' e)).symm

/-- The two rational matrices obtained by applying f to a, b and c, d
undo the local frame on the relevant vectors. -/
def Matches (x : Fin 2 → K) (u v a b c d : Row K) : Prop :=
  ∀ f : K →ₗ[ℚ] ℚ, f 1 = 1 → det (imageRow f c) (imageRow f d) ≠ 0 →
    frame (imageRow f a) (imageRow f b)
      (back (imageRow f c) (imageRow f d) (f ∘ frame u v x)) = f ∘ x

/-- A different frame is allowed for the rational vectors at each group. -/
def RationalIn (a b : Row K) (x : Fin 2 → K) : Prop :=
  ∃ q : Fin 2 → ℚ, frame a b (fun j => (q j : K)) = x

def rowComp (p a b : Row K) : Row K :=
  (p.1*a.1 + p.2*b.1, p.1*a.2 + p.2*b.2)

omit [CharZero K] in
theorem det_comp (u v a b : Row K) :
    det (rowComp u a b) (rowComp v a b) = det u v * det a b := by
  simp only [rowComp, det]
  ring

omit [CharZero K] in
theorem frame_comp (u v a b : Row K) (y : Fin 2 → K) :
    frame u v (frame a b y) = frame (rowComp u a b) (rowComp v a b) y := by
  ext j
  fin_cases j <;> simp [frame, read, rowComp] <;> ring

private theorem eval_frame (a b : Row K) (f : K →ₗ[ℚ] ℚ) (q : Fin 2 → ℚ) :
    f ∘ frame a b (fun j => (q j : K)) = frame (imageRow f a) (imageRow f b) q := by
  ext j
  fin_cases j <;> simp [frame, read_rat]

private theorem match_rational {a b : Row K} {x : Fin 2 → K} (h : RationalIn a b x)
    (u v : Row K) : Matches x u v a b (rowComp u a b) (rowComp v a b) := by
  obtain ⟨q, rfl⟩ := h
  intro f _ hd
  rw [frame_comp, eval_frame, back_frame hd, eval_frame]

variable {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin 2 → K}

/-- Only tuples of relations cancelling across groups constrain the charts. -/
def Fits (Y : Fin n → Fin 2 → K) (V : G → Submodule ℚ (Fin n → ℚ))
    (g : G) (u v : Row K) : Prop :=
  ∃ a b c d : Row K, det a b ≠ 0 ∧ det c d ≠ 0 ∧
    ∀ z : ∀ i, V i, (∑ i, (z i).val) = 0 → Matches (weight Y (z g).val) u v a b c d

theorem fits_rational {V : G → Submodule ℚ (Fin n → ℚ)} {g : G}
    {u v a b : Row K} (hd : det u v ≠ 0) (hab : det a b ≠ 0)
    (hr : ∀ z : ∀ i, V i, (∑ i, (z i).val) = 0 → RationalIn a b (weight Y (z g).val)) :
    Fits Y V g u v :=
  ⟨a, b, rowComp u a b, rowComp v a b, hab, by rw [det_comp]; exact mul_ne_zero hd hab,
    fun z hz => match_rational (hr z hz) u v⟩

theorem fits_triangular {V : G → Submodule ℚ (Fin n → ℚ)} {g : G}
    (a b : K) (hb : det (1,a) (0,b) ≠ 0)
    (hr : ∀ z : ∀ i, V i, (∑ i, (z i).val) = 0 → ∃ q : ℚ, weight Y (z g).val 1 = (q : K)) :
    Fits Y V g (1,a) (0,b) := by
  refine ⟨(1,0), (0,1), (1,a), (0,b), by simp [det], hb, fun z hz f hf hd => ?_⟩
  let x := weight Y (z g).val
  have eq : back (imageRow f (1,a)) (imageRow f (0,b)) (f ∘ frame (1,a) (0,b) x) = f ∘ x :=
    agrees_triangular (Y := fun _ : Unit => x) (i := ()) (hr z hz) a b f hf hd
  rw [eq]
  ext j
  fin_cases j <;> simp [imageRow, hf, frame, read, x]

theorem glue_frames (adm : Local X Y)
    (V : G → Submodule ℚ (Fin n → ℚ)) (group : Supports X → G)
    (hv : ∀ w : Comparison (Fin n), ∀ hw : weight X (delta w) = 0,
      delta w ∈ V (group ⟨used w, w, rfl, hw⟩))
    (u v : G → Row K) (hd : ∀ g, det (u g) (v g) ≠ 0)
    (prim : ∀ s : Supports X, Primary (OnBase X s.val) (frame (u (group s)) (v (group s)) ∘ Y))
    (fit : ∀ g, Fits Y V g (u g) (v g)) :
    ∃ Z : Fin n → Fin 2 → ℚ,
      ∀ w : Comparison (Fin n), weight X (delta w) = 0 → weight Z (delta w) ≠ 0 := by
  choose a b c d hab hcd match' using fit
  choose t w ht hw hs using fun s => (prim s).witnesses
  let I := (G ⊕ G) ⊕ Supports X
  let A : I → Row K := Sum.elim (Sum.elim a c) (fun _ => (1,0))
  let B : I → Row K := Sum.elim (Sum.elim b d) (fun _ => (0,1))
  have hn : ∀ i, det (A i) (B i) ≠ 0 := by
    rintro ((i|i)|s)
    · exact hab i
    · exact hcd i
    · exact show det ((1,0) : Row K) (0,1) ≠ 0 by simp [det]
  have pad (r : Supports X → K) (hr : ∀ s, r s ≠ 0) :
      ∀ i : I, Sum.elim (fun _ => 1) r i ≠ 0 := by
    rintro (i|s)
    · exact one_ne_zero
    · exact hr s
  obtain ⟨f, hf, h⟩ := many_det A B hn _ _ (pad _ ht) (pad _ hw)
  let R g := frame (imageRow f (a g)) (imageRow f (b g))
  let T g := back (imageRow f (c g)) (imageRow f (d g))
  let U g := project f (frame (u g) (v g) ∘ Y)
  let F g := (R g).comp ((T g).comp (combine (U g)))
  have cd (g) : det (imageRow f (c g)) (imageRow f (d g)) ≠ 0 := (h (.inl (.inr g))).1
  have ab (g) : det (imageRow f (a g)) (imageRow f (b g)) ≠ 0 := (h (.inl (.inl g))).1
  have hc (z : ∀ g, V g) (hz : (∑ g, (z g).val) = 0) : (∑ g, F g (z g).val) = 0 := by
    have he (g) : F g (z g).val = combine (project f Y) (z g).val := by
      have H (W : Fin n → Fin 2 → K) :
          combine (project f W) (z g).val = f ∘ weight W (z g).val := by
        rw [combine_apply, ← weight_eq_sum]
        exact funext fun j => (project_weight f W (z g).val j).symm
      simp only [F, LinearMap.comp_apply, U, H, reweight]
      exact match' g z hz f hf (cd g)
    simp only [he, ← map_sum, hz, map_zero]
  obtain ⟨Z, hZ⟩ := glue_linear V F hc
  refine ⟨Z, fun m hm hz => ?_⟩
  let s : Supports X := ⟨used m, m, rfl, hm⟩
  let g := group s
  apply hs s f hf (h (.inr s)).2.1 (h (.inr s)).2.2 (delta m)
    (delta_base m X hm) ((adm m hm).frame (hd g))
  rw [hZ g _ (hv m hm)] at hz
  change R g (T g (combine (U g) (delta m))) = 0 at hz
  have he := congrArg (back (imageRow f (a g)) (imageRow f (b g))) hz
  simp only [R, back_frame (ab g), map_zero] at he
  have he' := congrArg (frame (imageRow f (c g)) (imageRow f (d g))) he
  simp only [T, frame_back (cd g), map_zero, combine_apply, ← weight_eq_sum] at he'
  exact he'

end Zakharov.Six
