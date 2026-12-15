import TetraStereo.Combinatorics.EmptySimplexRigidityRecovery
import TetraStereo.Combinatorics.EmptySimplexRigidityResidual

/-! Three distinct projections cannot each take every attained value at
least three times on a set of nine points in characteristic greater than three. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
variable {p : ℕ} [Fact p.Prime] {ι : Type*}

def normal (d : Dir p) : Point p :=
  match d with
  | none => (1, 0)
  | some a => (-a, 1)

theorem normal_ne (d : Dir p) : normal d ≠ 0 := by cases d <;> simp [normal]

theorem normal_ann (d : Dir p) : project d (normal d) = 0 := by
  cases d <;> simp [project, normal]

def coord (d : Dir p) (v : Point p) : ZMod p := read (normal d) v

theorem coord_zero {d : Dir p} {v : Point p} (hv : v ≠ 0) :
    coord d v = 0 ↔ direction v = d := by
  unfold coord
  rw [read_factor, mul_eq_zero, or_iff_right (factor_ne hv)]
  exact ⟨fun h ↦ unique_annihilator (normal_ne _) h (normal_ann d),
    fun h ↦ h.symm ▸ normal_ann d⟩

theorem coord_pair {d e : Dir p} (h : d ≠ e) {u v : Point p}
    (hd : coord d u = coord d v) (he : coord e u = coord e v) : u = v := by
  by_contra hne
  have hsub := sub_ne_zero.mpr hne
  have hz (q : Dir p) (hq : coord q u = coord q v) : coord q (u-v) = 0 := by
    simp only [coord, EmptySimplexUpper.read, Prod.fst_sub, Prod.snd_sub, mul_sub] at hq ⊢
    calc
      _ = (normal q).1 * u.1 + (normal q).2 * u.2 -
        ((normal q).1 * v.1 + (normal q).2 * v.2) := by ring
      _ = 0 := sub_eq_zero.mpr hq
  exact h (((coord_zero hsub).mp (hz d hd)).symm.trans ((coord_zero hsub).mp (hz e he)))

private theorem coord_sum (S : Finset ι) (B : ι → Point p) (d : Dir p) :
    coord d (∑ i ∈ S, B i) = ∑ i ∈ S, coord d (B i) := by
  have hf : (∑ i ∈ S, B i).1 = ∑ i ∈ S, (B i).1 :=
    map_sum (AddMonoidHom.fst _ _) B S
  have hs : (∑ i ∈ S, B i).2 = ∑ i ∈ S, (B i).2 :=
    map_sum (AddMonoidHom.snd _ _) B S
  simp only [coord, EmptySimplexUpper.read, hf, hs, mul_sum, sum_add_distrib]

def many (S : Finset ι) (f : ι → ZMod p) : Prop :=
  ∀ i ∈ S, 3 ≤ (fiber S f (f i)).card

omit [Fact p.Prime] in
private theorem small_image {S : Finset ι} {f : ι → ZMod p}
    (hs : S.card = 9) (hm : many S f) : (S.image f).card ≤ 3 := by
  have h : (S.image f).card * 3 ≤ S.card := by
    calc
      _ = ∑ _ ∈ S.image f, 3 := by simp
      _ ≤ ∑ x ∈ S.image f, (fiber S f x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact hm i hi
      _ = _ := (card_eq_sum_card_image f S).symm
  omega

private theorem same_projection {S : Finset ι} {B : ι → Point p} {d e : Dir p}
    (hs : S.card = 9) (hb : Set.InjOn B S) (hne : d ≠ e)
    (hd : many S (fun i ↦ coord d (B i))) (he : many S (fun i ↦ coord e (B i)))
    {i : ι} (hi : i ∈ S) :
    let A := fiber S (fun j ↦ coord d (B j)) (coord d (B i))
    A.card = 3 ∧ coord e (∑ j ∈ A, B j) = ∑ x ∈ S.image (fun j ↦ coord e (B j)), x := by
  intro A
  let f j := coord e (B j)
  have hsub : A ⊆ S := filter_subset _ _
  have hinj : Set.InjOn f A := by
    intro j hj k hk hjk
    exact hb (hsub hj) (hsub hk)
      (coord_pair hne ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) hjk)
  have hcard : A.card = 3 := by
    have h1 : 3 ≤ A.card := hd i hi
    have h2 := card_le_card (image_mono (f := f) hsub)
    rw [card_image_of_injOn hinj] at h2
    exact le_antisymm (h2.trans (small_image hs he)) h1
  have him : A.image f = S.image f := by
    apply eq_of_subset_of_card_le (image_mono f hsub)
    rw [card_image_of_injOn hinj, hcard]
    exact small_image hs he
  refine ⟨hcard, ?_⟩
  rw [coord_sum, ← him, sum_image hinj]

/-- A sum-of-fibers argument replaces the need to coordinatize a 3 × 3 grid. -/
theorem no_grid {S : Finset ι} {B : ι → Point p} {d e g : Dir p}
    (hp : 3 < p) (hs : S.card = 9) (hb : Set.InjOn B S)
    (de : d ≠ e) (dg : d ≠ g) (eg : e ≠ g)
    (hd : many S (fun i ↦ coord d (B i))) (he : many S (fun i ↦ coord e (B i)))
    (hg : many S (fun i ↦ coord g (B i))) : False := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    have hz := ZMod.val_natCast_of_lt hp
    norm_num at hz
    intro h₀
    rw [h₀, ZMod.val_zero] at hz
    contradiction
  let A i := fiber S (fun j ↦ coord d (B j)) (coord d (B i))
  have hd_sum (i) (hi : i ∈ S) : coord d (∑ j ∈ A i, B j) = 3 * coord d (B i) := by
    have hcard : (A i).card = 3 := (same_projection hs hb de hd he hi).1
    rw [coord_sum]
    calc
      _ = ∑ _j ∈ A i, coord d (B i) := sum_congr rfl fun _ hj ↦ (mem_filter.mp hj).2
      _ = _ := by rw [sum_const, hcard, nsmul_eq_mul]; norm_num
  have constant (i) (hi : i ∈ S) (j) (hj : j ∈ S) : coord d (B i) = coord d (B j) := by
    have same : (∑ k ∈ A i, B k) = ∑ k ∈ A j, B k := coord_pair eg
      ((same_projection hs hb de hd he hi).2.trans (same_projection hs hb de hd he hj).2.symm)
      ((same_projection hs hb dg hd hg hi).2.trans (same_projection hs hb dg hd hg hj).2.symm)
    apply mul_left_cancel₀ h3
    rw [← hd_sum i hi, ← hd_sum j hj, same]
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have hsub : fiber S (fun j ↦ coord e (B j)) (coord e (B i)) ⊆ {i} := by
    intro j hj
    obtain ⟨hj, hje⟩ := mem_filter.mp hj
    exact mem_singleton.mpr (hb hj hi (coord_pair de (constant _ hj _ hi) hje))
  have hle := card_le_card hsub
  rw [card_singleton] at hle
  exact (by decide : ¬ 3 ≤ 1) ((he i hi).trans hle)

assert_kernel_only no_grid
end EmptySimplexRigidity
