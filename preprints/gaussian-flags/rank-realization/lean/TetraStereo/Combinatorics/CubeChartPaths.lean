import TetraStereo.Combinatorics.CubeChartAction

/-!
An actual value for each uniform path on a fixed binary support, from
the metric and orbit data of a Family. For a common shift the paths need
not be comonotone. This uses the negative shift to invert the contraction.
-/
namespace Graviterra.CubeChart
open Equiv TwoMedians CubeAdapt
noncomputable section

variable {F α : Type*} {n : ℕ} {D : Cone F} {r : Readings}
variable {P Q : ℝ → Setoid α}

def affine (P : ℝ → Setoid α) (c b : ℝ) : ℝ → Setoid α := fun a => P ((a-b)/c)

lemma affine_path (h : Path P) {c : ℝ} (hc : 0 < c) (b : ℝ) : Path (affine P c b) := by
  constructor
  · exact fun _ _ hab => h.chain (div_le_div_of_nonneg_right (sub_le_sub_right hab b) hc.le)
  · exact fun _ => h.uniform _
  · obtain ⟨a,ha⟩ := h.early
    exact ⟨a*c+b, by simpa [affine, hc.ne'] using ha⟩
  · obtain ⟨a,ha⟩ := h.late
    exact ⟨a*c+b, by simpa [affine, hc.ne'] using ha⟩
  · intro a x y he
    obtain ⟨t,ht,ht'⟩ := h.left _ x y he
    exact ⟨t*c+b, lt_sub_iff_add_lt.mp ((lt_div_iff₀ hc).mp ht),
      by simpa [affine, hc.ne'] using ht'⟩

lemma affine_times (h : Path P) {e : α ≃ Word n} (he : ∀ a, Adapted e (P a))
    {c : ℝ} (hc : 0 < c) (b : ℝ) :
    (times (affine P c b) : Fin n → ℝ) = c • (times P) + fun _ => b := by
  funext i
  apply eq_of_forall_le_iff
  intro a
  rw [(affine_path h hc b).cut (e := e) (fun _ => he _), affine,
    ← h.cut he, div_le_iff₀ hc, sub_le_iff_le_add]
  simp [mul_comm]

def transport (P : ℝ → Setoid α) (g : Perm α) : ℝ → Setoid α :=
  fun a => (P a).comap g.symm

lemma transport_path (h : Path P) (g : Perm α) : Path (transport P g) := by
  constructor
  · intro a b hab x y hxy
    exact h.chain hab hxy
  · intro a x y
    have card (z : α) : Nat.card {u // (transport P g a).r u z} =
        Nat.card {u // (P a).r u (g.symm z)} :=
      Nat.card_congr (Equiv.subtypeEquiv g.symm (fun _ => Iff.rfl))
    rw [card,card]
    exact h.uniform a _ _
  · obtain ⟨a,ha⟩ := h.early
    exact ⟨a,fun _ _ hxy => g.symm.injective (ha _ _ hxy)⟩
  · obtain ⟨a,ha⟩ := h.late
    exact ⟨a,fun _ _ => ha _ _⟩
  exact fun a x y ha => h.left a (g.symm x) (g.symm y) ha

lemma transport_adapt {e : α ≃ Word n} (he : ∀ a, Adapted e (P a)) (g : Perm α) :
    ∀ a, Adapted (g.symm.trans e) (transport P g a) := by
  intro a
  obtain ⟨j,hj,eq⟩ := he a
  exact ⟨j,hj,fun x y => eq (g.symm x) (g.symm y)⟩

lemma transport_times {e : α ≃ Word n} (he : ∀ a, Adapted e (P a)) (g : Perm α) :
    (times (transport P g) : Fin n → ℝ) = times P := by
  have w (a : ℝ) : width (transport P g a) = width (P a) := by
    have ad := (he a).canonical
    have card := numCells (R := transport P g a) (e := g.symm.trans e)
      ad.1 (fun x y => ad.2.2 (g.symm x) (g.symm y))
    exact (congrArg (Nat.log 2) card).trans (Nat.log_pow (by decide) _)
  funext i
  simp only [times, w]

namespace Family

variable [Finite α] (A : Family (Fin n) D r) (half : ∀ s, r.overlap s = 1/2)
  (ref : α ≃ Word n)

/-- The occupied value is the unique reading across all labelings. -/
def value (h : Path P) : F :=
  Classical.choose (h.uniqueReading ref A.product half).exists

lemma eval (h : Path P) {e : α ≃ Word n} (he : Reads P e) :
    A.value half ref h = (A.chartAt (e.symm.trans ref)).read (times P) :=
  (h.uniqueReading ref A.product half).unique
    (Classical.choose_spec (h.uniqueReading ref A.product half).exists) ⟨e,he,rfl⟩

theorem euclidean (h : Path P) (g : Path Q)
    (cross : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    D.q (A.value half ref h) (A.value half ref g) =
      ∑ i : Fin n, (times P i - times Q i)^2 := by
  obtain ⟨e,he,ge⟩ := h.common g ((Nat.card_congr ref).trans (cardWord n)) cross
  rw [A.eval half ref h he, A.eval half ref g ge]
  exact (A.chartAt _).euclid _ _

theorem relabel (h : Path P) (g : Perm α) :
    A.value half ref (transport_path h g) =
      A.move (ref.symm.trans (g.trans ref)) (A.value half ref h) := by
  obtain ⟨e,he⟩ := adaptAll P ((Nat.card_congr ref).trans (cardWord n)) h.chain h.uniform
  rw [A.eval half ref _ ((transport_path h g).reads (transport_adapt he g)),
    A.eval half ref _ (h.reads he), transport_times he]
  let p : Perm (Word n) := ref.symm.trans (g.trans ref)
  let q : Perm (Word n) := e.symm.trans ref
  have eq : (g.symm.trans e).symm.trans ref = p * q := by
    ext x : 1
    simp [p,q]
  rw [eq]
  exact A.comp _ _ p.bijective q.bijective _

theorem rescale (h : Path P) {c : ℝ} (hc : 0 < c) :
    A.value half ref (affine_path h hc 0) = D.scale c (A.value half ref h) := by
  obtain ⟨e,he⟩ := adaptAll P ((Nat.card_congr ref).trans (cardWord n)) h.chain h.uniform
  rw [A.eval half ref _ ((affine_path h hc 0).reads (e := e) (fun _ => he _)),
    A.eval half ref _ (h.reads he), affine_times h he hc]
  have zero : (fun _ : Fin n => (0:ℝ)) = 0 := rfl
  rw [zero, add_zero, Flat.smul _ _ hc.le]

theorem lift (h : Path P) (b : ℝ) :
    A.value half ref (affine_path h zero_lt_one b) =
      D.sum (A.read (fun _ => b)) (A.value half ref h) := by
  obtain ⟨e,he⟩ := adaptAll P ((Nat.card_congr ref).trans (cardWord n)) h.chain h.uniform
  rw [A.eval half ref _ ((affine_path h zero_lt_one b).reads (e := e) (fun _ => he _)),
    A.eval half ref _ (h.reads he), affine_times h he zero_lt_one, one_smul,
    Flat.add, A.constant half, D.sum_comm]

/-- Both shift axioms for actual paths. Cross-chart pairs are allowed. -/
theorem shift_isometry (h : Path P) (g : Path Q) (b : ℝ) :
    D.q (A.value half ref (affine_path h zero_lt_one b))
        (A.value half ref (affine_path g zero_lt_one b)) =
      D.q (A.value half ref h) (A.value half ref g) := by
  obtain ⟨e,he⟩ := adaptAll P ((Nat.card_congr ref).trans (cardWord n)) h.chain h.uniform
  obtain ⟨f,hf⟩ := adaptAll Q ((Nat.card_congr ref).trans (cardWord n)) g.chain g.uniform
  rw [A.eval half ref _ ((affine_path h zero_lt_one b).reads (e := e) (fun _ => he _)),
    A.eval half ref _ ((affine_path g zero_lt_one b).reads (e := f) (fun _ => hf _)),
    A.eval half ref _ (h.reads he), A.eval half ref _ (g.reads hf),
    affine_times h he zero_lt_one, affine_times g hf zero_lt_one, one_smul, one_smul]
  exact A.shift half _ _ _ _ b

end Family
#print axioms Family.value
#print axioms Family.euclidean
#print axioms Family.relabel
#print axioms Family.rescale
#print axioms Family.lift
#print axioms Family.shift_isometry
end
end Graviterra.CubeChart
