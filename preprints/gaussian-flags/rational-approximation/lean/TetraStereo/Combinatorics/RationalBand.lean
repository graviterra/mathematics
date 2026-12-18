import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# A quantitative Fano obstruction for arbitrary rational first bands

All losses are dimensions, with no division by ambient dimension.
No hypothesized bound on the dimensions of the individual score spaces is used.
-/

namespace Graviterra.RationalBand
open Module
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
local notation "Space" => Submodule ℚ V

def wt (A : Space) : ℝ := finrank ℚ A
def loss (A B : Space) : ℝ := wt A - wt (A ⊓ B)

section Dimension
variable [FiniteDimensional ℚ V]

theorem modular (A B : Space) :
    wt (A ⊔ B) + wt (A ⊓ B) = wt A + wt B := by
  unfold wt
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

theorem mono {A B : Space} (h : A ≤ B) : wt A ≤ wt B := by
  unfold wt
  exact_mod_cast Submodule.finrank_mono h

theorem grow (A B : Space) : loss A B = wt (A ⊔ B) - wt B := by
  unfold loss
  linarith only [modular A B]

theorem left {A B C : Space} (h : A ≤ B) : loss A C ≤ loss B C := by
  rw [grow, grow]
  exact sub_le_sub (mono (sup_le_sup h le_rfl)) le_rfl

omit [FiniteDimensional ℚ V] in
theorem zero {A B : Space} (h : A ≤ B) : loss A B = 0 := by
  rw [loss,inf_eq_left.mpr h,sub_self]

theorem right {A B C : Space} (h : B ≤ C) : loss A C ≤ loss A B :=
  sub_le_sub le_rfl (mono (inf_le_inf le_rfl h))

theorem meet (A B C : Space) : loss A (B ⊓ C) ≤ loss A B + loss A C := by
  have h := modular (A ⊓ B) (A ⊓ C)
  rw [show (A ⊓ B) ⊓ (A ⊓ C) = A ⊓ (B ⊓ C) from by
      rw [inf_assoc, inf_left_comm B A, ← inf_assoc, inf_idem]] at h
  have le : (A ⊓ B) ⊔ (A ⊓ C) ≤ A := sup_le inf_le_left inf_le_left
  unfold loss
  linarith only [h,mono le]

theorem tri (A B C : Space) : loss A C ≤ loss A B + loss B C := by
  have h : loss (A ⊓ B) C ≤ loss B C := left inf_le_right
  unfold loss at *
  linarith only [h,mono (show (A ⊓ B) ⊓ C ≤ A ⊓ C from inf_le_inf inf_le_left le_rfl)]

theorem join (A B C : Space) : loss (A ⊔ B) C ≤ loss A C + loss B C := by
  rw [grow,grow,grow]
  have h := modular (A ⊔ C) (B ⊔ C)
  rw [show (A ⊔ C) ⊔ (B ⊔ C) = A ⊔ B ⊔ C by
      rw [sup_assoc, sup_left_comm C B, sup_idem, sup_assoc]] at h
  linarith only [h,mono (show C ≤ (A ⊔ C) ⊓ (B ⊔ C) from le_inf le_sup_right le_sup_right)]

set_option maxHeartbeats 480000 in
theorem clipped (G D Z W : Space) :
    loss G ((D ⊓ W) ⊔ Z) ≤ loss G (D ⊔ Z) + loss D W := by
  have h := join D Z ((D ⊓ W) ⊔ Z)
  rw [zero (show Z ≤ (D ⊓ W) ⊔ Z from le_sup_right),add_zero] at h
  have a : loss D ((D ⊓ W) ⊔ Z) ≤ loss D W := by
    have u := right (A:=D) (show D ⊓ W ≤ (D ⊓ W) ⊔ Z from le_sup_left)
    simpa only [loss, ← inf_assoc, inf_idem] using u
  exact (tri G (D ⊔ Z) _).trans (add_le_add le_rfl (h.trans a))

end Dimension


/-- The directions shared by pairs of basis labels. -/
def shared (X Y Z : Space) : Space := ((X ⊓ Y) ⊔ (X ⊓ Z)) ⊔ (Y ⊓ Z)

/-- This is automatic in a common adapted basis. -/
structure Split (X Y Z : Space) : Prop where
  x : X ⊓ (Y ⊔ Z) ≤ shared X Y Z
  y : Y ⊓ (X ⊔ Z) ≤ shared X Y Z

def clean (X Y Z D E F : Space) : Space :=
  (((D ⊓ (X ⊔ Y)) ⊔ Z) ⊓ ((E ⊓ (X ⊔ Z)) ⊔ Y)) ⊓ ((F ⊓ (Y ⊔ Z)) ⊔ X)

/-- The Fano doubling identity with the pairwise intersections retained. -/
theorem doubled {X Y Z D E F : Space} (h : Split X Y Z) :
    clean X Y Z D E F ≤ ((D ⊔ E) ⊔ F) ⊔ shared X Y Z := by
  intro g hg
  obtain ⟨d,⟨hd,hxy⟩,z,hz,hdz⟩ := Submodule.mem_sup.mp hg.1.1
  obtain ⟨e,⟨he,hxz⟩,y,hy,hey⟩ := Submodule.mem_sup.mp hg.1.2
  obtain ⟨f,⟨hf,hyz⟩,x,hx,hfx⟩ := Submodule.mem_sup.mp hg.2
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hxy
  have dx : x - a ∈ shared X Y Z := by
    apply h.x
    refine ⟨X.sub_mem hx ha,?_⟩
    have eq : x - a = (b + z) - f := by
      rw [show x = g - f from eq_sub_of_add_eq' hfx, ← hdz, ← hab]
      abel
    rw [eq]
    exact (Y ⊔ Z).sub_mem (Submodule.add_mem_sup hb hz) hyz
  have dy : y - b ∈ shared X Y Z := by
    apply h.y
    refine ⟨Y.sub_mem hy hb,?_⟩
    have eq : y - b = (a + z) - e := by
      rw [show y = g - e from eq_sub_of_add_eq' hey, ← hdz, ← hab]
      abel
    rw [eq]
    exact (X ⊔ Z).sub_mem (Submodule.add_mem_sup ha hz) hxz
  have twice : (2 : ℚ) • g = (d + e + f) + ((x - a) + (y - b)) := by
    rw [two_smul,show f = g - x from eq_sub_of_add_eq hfx,
      show e = g - y from eq_sub_of_add_eq hey, ← hab]
    abel
  have ht : (2 : ℚ) • g ∈ ((D ⊔ E) ⊔ F) ⊔ shared X Y Z := by
    rw [twice]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup hd he) hf)
      ((shared _ _ _).add_mem dx dy)
  simpa [smul_smul] using (((D ⊔ E) ⊔ F) ⊔ shared X Y Z).smul_mem ((2 : ℚ)⁻¹) ht


variable [FiniteDimensional ℚ V]

theorem core_bound (X Y Z D E F G : Space) (s : Split X Y Z) :
    loss G (((D ⊔ E) ⊔ F) ⊔ shared X Y Z) ≤
     (loss G (D ⊔ Z) + loss D (X ⊔ Y)) +
     (loss G (E ⊔ Y) + loss E (X ⊔ Z)) +
     (loss G (F ⊔ X) + loss F (Y ⊔ Z)) := by
  refine (right (A:=G) (doubled (D:=D) (E:=E) (F:=F) s)).trans ?_
  unfold clean
  refine (meet G _ _).trans (add_le_add ?_ (clipped G F X (Y ⊔ Z)))
  exact (meet G _ _).trans (add_le_add (clipped G D Z (X ⊔ Y)) (clipped G E Y (X ⊔ Z)))

theorem direct_band (X Y Z D E F G : Space) (s : Split X Y Z) :
    loss G (D ⊔ E) ≤
     (loss G (D ⊔ Z) + loss D (X ⊔ Y)) +
     (loss G (E ⊔ Y) + loss E (X ⊔ Z)) +
     (loss G (F ⊔ X) + loss F (Y ⊔ Z)) +
     (loss (X ⊓ Y) D + loss (X ⊓ Z) E + loss (Y ⊓ Z) F + loss F (D ⊔ E)) := by
  refine (tri G _ _).trans (add_le_add (core_bound X Y Z D E F G s) ?_)
  let W := (D ⊔ E) ⊔ F
  have H : loss (W ⊔ shared X Y Z) W ≤ loss (X ⊓ Y) D +
      loss (X ⊓ Z) E + loss (Y ⊓ Z) F := by
    have h := join W (shared X Y Z) W
    rw [zero (le_refl W),zero_add] at h
    refine h.trans ((join _ _ _).trans (add_le_add ?_ (right le_sup_right)))
    exact (join _ _ _).trans (add_le_add
      (right (le_sup_left.trans le_sup_left)) (right (le_sup_right.trans le_sup_left)))
  have hw := join (D ⊔ E) F (D ⊔ E)
  rw [zero (le_refl _),zero_add] at hw
  exact (tri _ W _).trans (add_le_add H hw)

#print axioms core_bound
#print axioms direct_band

section Bands

/-- A point's low and high thresholds. A choice from a common finite
support with bottom m and first increment h uses m+h and m+2h. -/
structure Band (V : Type*) [AddCommGroup V] [Module ℚ V] where
  first : Submodule ℚ V
  second : Submodule ℚ V
  nested : second ≤ first

def one (A B : Band V) : Space := A.first ⊔ B.first
def two (A B : Band V) : Space := (A.second ⊔ B.second) ⊔ (A.first ⊓ B.first)

/-- At the lower pair threshold, replacing A by B and retaining C. -/
theorem first_leak (A B C : Band V) :
    loss A.first (B.first ⊔ C.first) ≤ loss (one A C) (one B C) :=
  left le_sup_left

/-- At the upper threshold the spectator's upper band may still carry the defect. -/
theorem two_leak (A B C : Band V) :
    loss (A.first ⊓ C.first) (B.first ⊔ C.second) ≤ loss (two A C) (two B C) := by
  have h : two B C ≤ B.first ⊔ C.second :=
    sup_le (sup_le_sup B.nested le_rfl) (inf_le_left.trans le_sup_left)
  exact (right h).trans (left le_sup_right)

theorem single_leak (A B C : Band V) :
    loss A.second (B.first ⊔ C.second) ≤ loss (two A C) (two B C) := by
  have h : two B C ≤ B.first ⊔ C.second :=
    sup_le (sup_le_sup B.nested le_rfl) (inf_le_left.trans le_sup_left)
  exact (right h).trans (left (le_sup_left.trans le_sup_left))

private theorem drop_pairs (X Y Z D E F : Band V) {b : ℝ}
    (hd : loss (X.first ⊓ Y.first) (D.first ⊔ Y.second) ≤ b)
    (he : loss (X.first ⊓ Z.first) (E.first ⊔ Z.second) ≤ b)
    (hf : loss (Y.first ⊓ Z.first) (F.first ⊔ Z.second) ≤ b) :
    let W := ((D.first ⊔ E.first) ⊔ F.first)
    loss (W ⊔ shared X.first Y.first Z.first) ((W ⊔ Y.second) ⊔ Z.second) ≤ 3*b := by
  intro W
  let U := (W ⊔ Y.second) ⊔ Z.second
  have dw : D.first ≤ W := le_sup_left.trans le_sup_left
  have ew : E.first ≤ W := le_sup_right.trans le_sup_left
  have fw : F.first ≤ W := le_sup_right
  have d : D.first ⊔ Y.second ≤ U := (sup_le_sup dw le_rfl).trans le_sup_left
  have e : E.first ⊔ Z.second ≤ U := sup_le_sup (ew.trans le_sup_left) le_rfl
  have f : F.first ⊔ Z.second ≤ U := sup_le_sup (fw.trans le_sup_left) le_rfl
  have h := join W (shared X.first Y.first Z.first) U
  rw [zero (show W ≤ U from le_sup_left.trans le_sup_left),zero_add] at h
  have d' := (right (A:=X.first ⊓ Y.first) d).trans hd
  have e' := (right (A:=X.first ⊓ Z.first) e).trans he
  have f' := (right (A:=Y.first ⊓ Z.first) f).trans hf
  rw [show 3*b = b+b+b by ring]
  exact h.trans ((join _ _ _).trans (add_le_add ((join _ _ _).trans (add_le_add d' e')) f'))

private theorem drop_singles (D E F Y Z G : Band V) {a b : ℝ}
    (hf : loss F.first (D.first ⊔ E.first) ≤ a)
    (hy : loss Y.second (E.first ⊔ G.second) ≤ b)
    (hz : loss Z.second (D.first ⊔ G.second) ≤ b) :
    let W := (D.first ⊔ E.first) ⊔ F.first
    loss ((W ⊔ Y.second) ⊔ Z.second) ((D.first ⊔ E.first) ⊔ G.second) ≤ a+b+b := by
  intro W
  let U := (D.first ⊔ E.first) ⊔ G.second
  have dy : E.first ⊔ G.second ≤ U := sup_le_sup le_sup_right le_rfl
  have dz : D.first ⊔ G.second ≤ U := sup_le_sup le_sup_left le_rfl
  have hy' := (right (A:=Y.second) dy).trans hy
  have hz' := (right (A:=Z.second) dz).trans hz
  have hf' := join (D.first ⊔ E.first) F.first U
  rw [zero (show D.first ⊔ E.first ≤ U from le_sup_left),zero_add] at hf'
  have h : loss W U ≤ a := hf'.trans ((right le_sup_left).trans hf)
  exact (join _ _ _).trans (add_le_add ((join _ _ _).trans (add_le_add h hy')) hz')

/-- Only seven first-cut and five second-cut comparisons are needed.
The line triples are XDY, XEZ, YFZ, ZDG, YEG, XFG, FDE.
The bound is uniform in all finite multiplicities and the ambient dimension. -/
theorem band_core (X Y Z D E F G : Band V) {a b : ℝ}
    (s : Split X.first Y.first Z.first)
    (hd : loss (one D Y) (one X Y) ≤ a)
    (he : loss (one E Z) (one X Z) ≤ a)
    (hf : loss (one F Z) (one Y Z) ≤ a)
    (hg1 : loss (one G Z) (one D Z) ≤ a)
    (hg2 : loss (one G Y) (one E Y) ≤ a)
    (hg3 : loss (one G X) (one F X) ≤ a)
    (hf' : loss (one F E) (one D E) ≤ a)
    (kd : loss (X.first ⊓ Y.first) (D.first ⊔ Y.second) ≤ b)
    (ke : loss (X.first ⊓ Z.first) (E.first ⊔ Z.second) ≤ b)
    (kf : loss (Y.first ⊓ Z.first) (F.first ⊔ Z.second) ≤ b)
    (ky : loss Y.second (E.first ⊔ G.second) ≤ b)
    (kz : loss Z.second (D.first ⊔ G.second) ≤ b) :
    loss G.first (one D E ⊔ G.second) ≤ 7*a+5*b := by
  let W := (D.first ⊔ E.first) ⊔ F.first
  let A := W ⊔ shared X.first Y.first Z.first
  let B := (W ⊔ Y.second) ⊔ Z.second
  have h : loss G.first A ≤ a+a+(a+a)+(a+a) :=
    (core_bound _ _ _ _ _ _ _ s).trans
      (add_le_add (add_le_add
        (add_le_add ((first_leak G D Z).trans hg1) ((first_leak D X Y).trans hd))
        (add_le_add ((first_leak G E Y).trans hg2) ((first_leak E X Z).trans he)))
        (add_le_add ((first_leak G F X).trans hg3) ((first_leak F Y Z).trans hf)))
  have ha : loss A B ≤ 3*b := drop_pairs X Y Z D E F kd ke kf
  have hb : loss B (one D E ⊔ G.second) ≤ a+b+b :=
    drop_singles D E F Y Z G ((first_leak F D E).trans hf') ky kz
  have r := (tri G.first A _).trans
    (add_le_add h ((tri A B _).trans (add_le_add ha hb)))
  exact r.trans (le_of_eq (by ring))

/-- The vacancy is the dimension of the simultaneous low bin in a
common splitting. -/
def vacancy (A B C : Space) := wt (⊤ : Space) - wt ((A ⊔ B) ⊔ C)

theorem survivor (D E G : Band V) :
    loss G.first (one D E ⊔ G.second) =
      vacancy D.first E.first G.second - vacancy D.first E.first G.first := by
  have e : G.first ⊔ (one D E ⊔ G.second) = one D E ⊔ G.first := by
    rw [sup_left_comm, sup_eq_left.mpr G.nested]
  rw [grow,e]
  unfold one vacancy
  ring

/-- For product frame masses a fraction u is at the common minimum
and a fraction v in the first nonconstant band. -/
theorem survivor_product (D E G : Band V) (u v : ℝ)
    (hl : vacancy D.first E.first G.first = wt (⊤ : Space) * u^3)
    (hh : vacancy D.first E.first G.second = wt (⊤ : Space) * u^2 * (u+v)) :
    loss G.first (one D E ⊔ G.second) = wt (⊤ : Space) * u^2 * v := by
  rw [survivor,hl,hh]
  ring

#print axioms survivor_product
theorem band_bound (X Y Z D E F G : Band V) {a b : ℝ}
    (s : Split X.first Y.first Z.first)
    (hd : loss (one D Y) (one X Y) ≤ a)
    (he : loss (one E Z) (one X Z) ≤ a)
    (hf : loss (one F Z) (one Y Z) ≤ a)
    (hg1 : loss (one G Z) (one D Z) ≤ a)
    (hg2 : loss (one G Y) (one E Y) ≤ a)
    (hg3 : loss (one G X) (one F X) ≤ a)
    (hf' : loss (one F E) (one D E) ≤ a)
    (kd : loss (two X Y) (two D Y) ≤ b)
    (ke : loss (two X Z) (two E Z) ≤ b)
    (kf : loss (two Y Z) (two F Z) ≤ b)
    (ky : loss (two Y G) (two E G) ≤ b)
    (kz : loss (two Z G) (two D G) ≤ b) :
    loss G.first (one D E ⊔ G.second) ≤ 7*a+5*b := by
  exact band_core X Y Z D E F G s hd he hf hg1 hg2 hg3 hf'
    ((two_leak X D Y).trans kd) ((two_leak X E Z).trans ke)
    ((two_leak Y F Z).trans kf) ((single_leak Y E G).trans ky)
    ((single_leak Z D G).trans kz)

#print axioms band_bound
end Bands

abbrev Slot (V : Type*) [AddCommGroup V] [Module ℚ V] := Fin (finrank ℚ V)
def cells (b : Basis (Slot V) ℚ V) (s : Set (Slot V)) : Space :=
  Submodule.span ℚ (b '' s)

omit [FiniteDimensional ℚ V] in
theorem cells_mono {b : Basis (Slot V) ℚ V} {s t : Set (Slot V)} (h : s ⊆ t) :
    cells b s ≤ cells b t :=
  Submodule.span_mono (Set.image_mono h)

omit [FiniteDimensional ℚ V] in
theorem cells_join (b : Basis (Slot V) ℚ V) (s t : Set (Slot V)) :
    cells b (s ∪ t) = cells b s ⊔ cells b t := by
  unfold cells
  rw [Set.image_union, Submodule.span_union]

omit [FiniteDimensional ℚ V] in
theorem cells_meet (b : Basis (Slot V) ℚ V) (s t : Set (Slot V)) :
    cells b (s ∩ t) = cells b s ⊓ cells b t := by
  ext m
  simp only [Submodule.mem_inf,cells, Basis.mem_span_image,Set.subset_inter_iff]

omit [FiniteDimensional ℚ V] in
theorem split_cells (b : Basis (Slot V) ℚ V) (s t u : Set (Slot V)) :
    Split (cells b s) (cells b t) (cells b u) := by
  constructor <;> simp only [shared,← cells_join, ←cells_meet] <;> apply cells_mono
  · rintro i ⟨hi,hj|hk⟩
    · exact .inl (.inl ⟨hi,hj⟩)
    · exact .inl (.inr ⟨hi,hk⟩)
  · rintro i ⟨hj,hi|hk⟩
    · exact .inl (.inl ⟨hi,hj⟩)
    · exact .inr ⟨hj,hk⟩

omit [FiniteDimensional ℚ V] in
theorem wt_cells (b : Basis (Slot V) ℚ V) (s : Finset (Slot V)) :
    wt (cells b ↑s) = (s.card : ℝ) := by
  have h := finrank_span_eq_card (b.linearIndependent.comp
    (fun i : (↥s) => i.val) Subtype.val_injective)
  have e : Set.range (b ∘ fun i : (↥s) => i.val) = b '' (s : Set _) := by ext z; simp
  rw [e,Fintype.card_coe] at h
  unfold wt cells
  exact_mod_cast h

def Close (U W : Space) (gap cost : ℝ) : Prop := ∃ (b : Basis (Slot V) ℚ V)
    (x y : Slot V → ℝ) (s t : ℝ),
    U ≤ cells b {i | s ≤ x i} ∧ cells b {i | t < y i} ≤ W ∧
    gap ≤ s-t ∧ ∑ i, (x i-y i)^2 ≤ cost

theorem Close.bound {U W : Space} {gap cost : ℝ} (c : Close U W gap cost) (hg : 0 < gap) :
    loss U W ≤ cost / gap^2 := by
  rcases c with ⟨b,x,y,s,t,hu,hw,hgap,hcost⟩
  let A := Finset.univ.filter (fun i => s ≤ x i ∧ y i ≤ t)
  have h : U ≤ cells b (↑A) ⊔ W := by
    refine hu.trans (le_trans ?_ (sup_le_sup le_rfl hw))
    rw [← cells_join]
    apply cells_mono
    intro i hi
    rcases le_or_gt (y i) t with h'|h'
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, h'⟩)
    · exact .inr h'
  have bound : loss U W ≤ (A.card : ℝ) := by
    refine (left h).trans ((join _ _ _).trans ?_)
    rw [zero (le_refl W), add_zero, loss, wt_cells]
    exact sub_le_self _ (Nat.cast_nonneg _)
  apply (le_div_iff₀ (sq_pos_of_pos hg)).mpr
  refine (mul_le_mul_of_nonneg_right bound (sq_nonneg _)).trans ?_
  calc
    _ = ∑ _ ∈ A, gap^2 := by simp
    _ ≤ ∑ i ∈ A, (x i-y i)^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      exact pow_le_pow_left₀ hg.le (by linarith [hi'.1,hi'.2]) 2
    _ ≤ ∑ i, (x i-y i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _
    _ ≤ cost := hcost

/-- Only three cuts of a one-point flag are required. Subtract the common
minimum before taking the cuts. The lower block ends at a. The next block runs from h to k. -/
structure Point (V : Type*) [AddCommGroup V] [Module ℚ V] where
  pos : Submodule ℚ V
  upper : Submodule ℚ V
  strict : Submodule ℚ V
  upper_le : upper ≤ pos
  strict_le : strict ≤ pos

def Point.wide (A : Point V) : Band V := ⟨A.pos,A.upper,A.upper_le⟩
def Point.narrow (A : Point V) : Band V := ⟨A.pos,A.strict,A.strict_le⟩

structure Reads (A : Point V) (b : Basis (Slot V) ℚ V) (x : Slot V → ℝ) (a h k : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  gap : ∀ i, x i ≤ a ∨ h ≤ x i
  pos : A.pos = cells b {i | h ≤ x i}
  upper : A.upper = cells b {i | (2*h+k)/2 ≤ x i}
  strict : A.strict = cells b {i | k < x i}

/-- Pair sums in a basis adapted to the two point flags. -/
structure Pair (A C : Point V) (a h k : ℝ) where
  b : Basis (Slot V) ℚ V
  x : Slot V → ℝ
  y : Slot V → ℝ
  leftRead : Reads A b x a h k
  rightRead : Reads C b y a h k

def Pair.cut {A C : Point V} {a h k : ℝ} (p : Pair A C a h k) (s : ℝ) :=
  cells p.b {i | s ≤ p.x i + p.y i}

def Pair.above {A C : Point V} {a h k : ℝ} (p : Pair A C a h k) (t : ℝ) :=
  cells p.b {i | t < p.x i + p.y i}

/-- The pair sums AC and BC are read in a common adapted basis.
Cost is the unnormalised sum of squared score differences. -/
def Near (A B C : Point V) (a h k cost : ℝ) : Prop :=
  ∃ (p : Pair A C a h k) (q : Pair B C a h k) (b : Basis (Slot V) ℚ V)
    (x y : Slot V → ℝ), (∀ s, p.cut s = cells b {i | s ≤ x i}) ∧
    (∀ t, q.above t = cells b {i | t < y i}) ∧
    (∀ s, q.cut s = cells b {i | s ≤ y i}) ∧
    (∀ t, p.above t = cells b {i | t < x i}) ∧ ∑ i, (x i - y i)^2 ≤ cost

section Translate
omit [FiniteDimensional ℚ V]
variable {A B C : Point V} {a h k cost : ℝ}

theorem Near.low (e : Near A B C a h k cost) (hk : h ≤ k) :
    Close (A.pos ⊔ C.pos) (B.pos ⊔ C.pos) (2*h-k-2*a) cost := by
  rcases e with ⟨p,q,b,x,y,hx,hy,_,_,hc⟩
  refine ⟨b,x,y,h,2*a,?_,?_,by linarith,hc⟩
  · rw [← hx,p.leftRead.pos,p.rightRead.pos,← cells_join]
    apply cells_mono
    rintro i (hi|hi) <;> change h ≤ p.x i + p.y i
    · change h ≤ p.x i at hi
      linarith [p.rightRead.nonneg i]
    · change h ≤ p.y i at hi
      linarith [p.leftRead.nonneg i]
  · rw [← hy,q.leftRead.pos,q.rightRead.pos,← cells_join]
    apply cells_mono
    intro i hi
    change 2*a < q.x i + q.y i at hi
    rcases q.leftRead.gap i with h'|h'
    · rcases q.rightRead.gap i with h''|h''
      · linarith
      · exact .inr h''
    · exact .inl h'

theorem Near.high (e : Near A B C a h k cost) :
    Close (A.pos ⊓ C.pos) (B.pos ⊔ C.upper) ((2*h-k-2*a)/2) cost := by
  rcases e with ⟨p,q,b,x,y,hx,hy,_,_,hc⟩
  refine ⟨b,x,y,2*h,a+(2*h+k)/2,?_,?_,by linarith,hc⟩
  · rw [← hx,p.leftRead.pos,p.rightRead.pos,← cells_meet]
    apply cells_mono
    intro i hi
    change h ≤ p.x i ∧ h ≤ p.y i at hi
    change 2*h ≤ p.x i + p.y i
    linarith [hi.1,hi.2]
  · rw [← hy,q.leftRead.pos,q.rightRead.upper,← cells_join]
    apply cells_mono
    intro i hi
    change a+(2*h+k)/2 < q.x i + q.y i at hi
    rcases q.leftRead.gap i with h'|h'
    · exact .inr (show (2*h+k)/2 ≤ q.y i by linarith)
    · exact .inl h'

theorem Near.step (e : Near A B C a h k cost) :
    Close A.upper (B.pos ⊔ C.strict) ((2*h-k-2*a)/2) cost := by
  rcases e with ⟨p,q,b,x,y,hx,hy,_,_,hc⟩
  refine ⟨b,x,y,(2*h+k)/2,a+k,?_,?_,by linarith,hc⟩
  · rw [← hx,p.leftRead.upper]
    apply cells_mono
    intro i hi
    change (2*h+k)/2 ≤ p.x i at hi
    change (2*h+k)/2 ≤ p.x i + p.y i
    linarith [p.rightRead.nonneg i]
  · rw [← hy,q.leftRead.pos,q.rightRead.strict,← cells_join]
    apply cells_mono
    intro i hi
    change a+k < q.x i + q.y i at hi
    rcases q.leftRead.gap i with h'|h'
    · exact .inr (show k < q.y i by linarith)
    · exact .inl h'

theorem Near.symm (e : Near A B C a h k cost) : Near B A C a h k cost := by
  rcases e with ⟨p,q,b,x,y,hx,hy,hx',hy',hc⟩
  refine ⟨q,p,b,y,x,hx',hy',hx,hy,?_⟩
  simpa only [sub_sq_comm] using hc

end Translate

/-- Dimension-free first-gap obstruction. X,Y,Z and D,E,G are frames.
In binary labels put D=X+Y, E=X+Z, F=Y+Z, G=X+Y+Z.
d bounds the normalized mean square discrepancy of the nine indicated
line comparisons. Only two exact product masses are required.
The support lies in [0,a] ∪ [h,∞). Take masses u on [0,a] and v on [h,k].
For individual bottom atoms take a=0 and k=h. No upper spacing is assumed. -/
theorem metric_bound (X Y Z D E F G : Point V) {a h k d u v : ℝ}
    (hk : h ≤ k) (hh : 0 < 2*h-k-2*a) (hn : 0 < wt (⊤ : Space))
    (s : Split X.pos Y.pos Z.pos)
    (hl : vacancy D.pos E.pos G.pos = wt (⊤ : Space) * u^3)
    (hu : vacancy D.pos E.pos G.strict = wt (⊤ : Space) * u^2 * (u+v))
    (hd : Near D X Y a h k (wt (⊤ : Space)*d))
    (he : Near E X Z a h k (wt (⊤ : Space)*d))
    (hf : Near F Y Z a h k (wt (⊤ : Space)*d))
    (hg1 : Near G D Z a h k (wt (⊤ : Space)*d))
    (hg2 : Near G E Y a h k (wt (⊤ : Space)*d))
    (hg3 : Near G F X a h k (wt (⊤ : Space)*d))
    (hf' : Near F D E a h k (wt (⊤ : Space)*d))
    (ky : Near Y E G a h k (wt (⊤ : Space)*d))
    (kz : Near Z D G a h k (wt (⊤ : Space)*d)) :
    u^2*v*(2*h-k-2*a)^2 ≤ 27*d := by
  have r := band_core X.wide Y.wide Z.wide D.wide E.wide F.wide G.narrow s
    ((hd.low hk).bound hh) ((he.low hk).bound hh) ((hf.low hk).bound hh)
    ((hg1.low hk).bound hh) ((hg2.low hk).bound hh) ((hg3.low hk).bound hh)
    ((hf'.low hk).bound hh)
    (hd.symm.high.bound (half_pos hh)) (he.symm.high.bound (half_pos hh))
    (hf.symm.high.bound (half_pos hh)) (ky.step.bound (half_pos hh))
    (kz.step.bound (half_pos hh))
  rw [survivor_product D.wide E.wide G.narrow u v hl hu] at r
  have estimate : wt (⊤ : Space)*u^2*v ≤ 27*(wt (⊤ : Space)*d)/(2*h-k-2*a)^2 :=
    r.trans (le_of_eq (by generalize 2*h-k-2*a = t; ring))
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [(le_div_iff₀ (sq_pos_of_pos hh)).mp estimate]


/- Translate the two required vacancies directly from coordinate counts. -/
omit [FiniteDimensional ℚ V] in
theorem vacancy_count (b : Basis (Slot V) ℚ V)
    (p q r : Slot V → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r] :
    vacancy (cells b {i | p i}) (cells b {i | q i}) (cells b {i | r i}) =
      ((Finset.univ.filter fun i => ¬p i ∧ ¬q i ∧ ¬r i).card : ℝ) := by
  let S := Finset.univ.filter fun i => (p i ∨ q i) ∨ r i
  have eq : ({i | p i} ∪ {i | q i}) ∪ {i | r i} = (↑S : Set (Slot V)) := by
    ext i
    simp [S]
  unfold vacancy
  rw [← cells_join, ← cells_join,eq,wt_cells,sub_eq_iff_eq_add]
  have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun i => (p i ∨ q i) ∨ r i)
  simp only [not_or,and_assoc,Finset.card_univ,Slot,Fintype.card_fin] at h
  rw [add_comm]
  unfold wt S
  rw [finrank_top]
  exact_mod_cast h.symm

/-- A three-point common basis. Only the three cuts used above are stored. -/
structure Frame (A B C : Point V) (a h k : ℝ) where
  b : Basis (Slot V) ℚ V
  x : Slot V → ℝ
  y : Slot V → ℝ
  z : Slot V → ℝ
  rx : Reads A b x a h k
  ry : Reads B b y a h k
  rz : Reads C b z a h k

section Frames
omit [FiniteDimensional ℚ V]
variable {A B C : Point V} {a h k : ℝ}

theorem Frame.split (f : Frame A B C a h k) : Split A.pos B.pos C.pos := by
  rw [f.rx.pos, f.ry.pos, f.rz.pos]
  apply split_cells

theorem Frame.low (f : Frame A B C a h k) :
    vacancy A.pos B.pos C.pos =
      ((Finset.univ.filter fun i => f.x i < h ∧ f.y i < h ∧ f.z i < h).card : ℝ) := by
  rw [f.rx.pos, f.ry.pos, f.rz.pos, vacancy_count]
  simp only [not_le]

theorem Frame.high (f : Frame A B C a h k) :
    vacancy A.pos B.pos C.strict =
      ((Finset.univ.filter fun i => f.x i < h ∧ f.y i < h ∧ f.z i ≤ k).card : ℝ) := by
  rw [f.rx.pos, f.ry.pos, f.rz.strict, vacancy_count]
  simp only [not_le,not_lt]
end Frames

/-- Clustered obstruction stated with exact coordinate counts in one frame. -/
theorem frame_metric_bound (X Y Z D E F G : Point V) {a h k d u v : ℝ}
    (hk : h ≤ k) (hh : 0 < 2*h-k-2*a) (hn : 0 < wt (⊤ : Space))
    (xyz : Frame X Y Z a h k) (deg : Frame D E G a h k)
    (hl : ((Finset.univ.filter fun i => deg.x i < h ∧ deg.y i < h ∧ deg.z i < h).card : ℝ) =
      wt (⊤ : Space) * u^3)
    (hu : ((Finset.univ.filter fun i => deg.x i < h ∧ deg.y i < h ∧ deg.z i ≤ k).card : ℝ) =
      wt (⊤ : Space) * u^2 * (u+v))
    (hd : Near D X Y a h k (wt (⊤ : Space)*d))
    (he : Near E X Z a h k (wt (⊤ : Space)*d))
    (hf : Near F Y Z a h k (wt (⊤ : Space)*d))
    (hg1 : Near G D Z a h k (wt (⊤ : Space)*d))
    (hg2 : Near G E Y a h k (wt (⊤ : Space)*d))
    (hg3 : Near G F X a h k (wt (⊤ : Space)*d))
    (hf' : Near F D E a h k (wt (⊤ : Space)*d))
    (ky : Near Y E G a h k (wt (⊤ : Space)*d))
    (kz : Near Z D G a h k (wt (⊤ : Space)*d)) :
    u^2*v*(2*h-k-2*a)^2 ≤ 27*d := by
  exact metric_bound X Y Z D E F G hk hh hn xyz.split (deg.low.trans hl) (deg.high.trans hu)
    hd he hf hg1 hg2 hg3 hf' ky kz

#print axioms split_cells
#print axioms metric_bound
#print axioms frame_metric_bound

end
end Graviterra.RationalBand
