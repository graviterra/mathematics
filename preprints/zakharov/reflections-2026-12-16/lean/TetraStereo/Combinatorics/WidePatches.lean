import TetraStereo.Combinatorics.WideProjection

/-!
# Localization by parity

Use maximal supports of nonnegative real barycentric representations of
lattice points. Their number is bounded by the number of parity classes,
without a list of maximal hollow polytopes.
-/
namespace Zakharov.Family
open Filter Finset
open scoped Classical
variable {d n k : ℕ} {b : Fin k → Row (Fin n)} {S T : Finset (Fin n)}
  {z w : Fin k → ℤ}

def Represents (b : Fin k → Row (Fin n)) (S : Finset (Fin n)) (z : Fin k → ℤ) :=
  ∃ θ : Fin n → ℝ, (∀ i, 0 ≤ θ i) ∧ (∀ i, i ∈ S ↔ 0 < θ i) ∧
    ∑ i, θ i = 1 ∧ ∀ l, ∑ i, θ i * (b l i : ℝ) = z l

def Viable (b : Fin k → Row (Fin n)) (S : Finset (Fin n)) := ∃ z, Represents b S z

def Peak (b : Fin k → Row (Fin n)) (S : Finset (Fin n)) :=
  Viable b S ∧ ∀ T, S ⊆ T → Viable b T → T = S

noncomputable def peaks (b : Fin k → Row (Fin n)) := univ.filter (Peak b)

@[simp] theorem mem_peaks : S ∈ peaks b ↔ Peak b S := by simp [peaks]

theorem Viable.extend (h : Viable b S) : ∃ T ∈ peaks b, S ⊆ T := by
  let F := univ.filter (fun T => S ⊆ T ∧ Viable b T)
  have mem (T) : T ∈ F ↔ S ⊆ T ∧ Viable b T := by simp [F]
  obtain ⟨T,ht,hm⟩ := exists_max_image F card ⟨S,(mem S).mpr ⟨Subset.rfl,h⟩⟩
  obtain ⟨hs,hv⟩ := (mem T).mp ht
  refine ⟨T,mem_peaks.mpr ⟨hv,?_⟩,hs⟩
  intro U hu hv'
  exact (eq_of_subset_of_card_le hu (hm U ((mem U).mpr ⟨hs.trans hu,hv'⟩))).symm

def parity (z : Fin k → ℤ) (l : Fin k) : Fin 2 := ⟨(z l % 2).toNat,by omega⟩

theorem Represents.midpoint (h : Represents b S z) (g : Represents b T w)
    (he : parity z = parity w) : Viable b (S ∪ T) := by
  obtain ⟨θ,ht,hs,hu,hz⟩ := h
  obtain ⟨φ,hf,hr,hv,hw⟩ := g
  refine ⟨fun l => (z l + w l) / 2, fun i => (θ i + φ i) / 2,fun i => by
    have := ht i
    have := hf i
    positivity,?_,?_,?_⟩
  · intro i
    rw [mem_union,hs,hr]
    have := ht i
    have := hf i
    constructor
    · rintro (h|h) <;> linarith
    · intro h
      by_cases t : 0 < θ i
      · exact Or.inl t
      · right; linarith
  · simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_add_distrib,hu,hv]
    norm_num
  · intro l
    have hp := congrArg Fin.val (congrFun he l)
    simp only [parity] at hp
    have hi : (z l + w l) / 2 * 2 = z l + w l := by omega
    have he' : (((z l + w l) / 2 : ℤ) : ℝ) * 2 = (z l : ℝ) + w l := by exact_mod_cast hi
    simp_rw [div_mul_eq_mul_div,add_mul]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_add_distrib,hz,hw,← he']
    ring

theorem Peak.unique (hs : Peak b S) (ht : Peak b T)
    (h : Represents b S z) (g : Represents b T w)
    (he : parity z = parity w) : S = T :=
  (hs.2 _ subset_union_left (h.midpoint g he)).symm.trans
    (ht.2 _ subset_union_right (h.midpoint g he))

theorem peak_bound (b : Fin k → Row (Fin n)) : (peaks b).card ≤ 2^k := by
  have all (s : ↥(peaks b)) : Peak b s.val := mem_peaks.mp s.property
  choose z hz using fun s => (all s).1
  have inj : Function.Injective (fun s => parity (z s)) :=
    fun s t h => Subtype.ext ((all s).unique (all t) (hz s) (hz t) h)
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective _ inj

theorem HollowImage.proper (h : HollowImage b) (hs : Viable b S) : S ≠ univ := by
  rintro rfl
  obtain ⟨z,θ,_,hm,ht,hz⟩ := hs
  exact h θ (fun i => (hm i).mp (mem_univ i)) ht z hz

theorem label_peak (b : Fin k → Row (Fin n)) (i : Fin n) : ∃ S ∈ peaks b, i ∈ S := by
  have h : Viable b {i} := by
    refine ⟨fun l => b l i,fun j => if j = i then 1 else 0,?_,?_,?_,?_⟩
    · intro j; by_cases h : j = i <;> simp [h]
    · intro j; by_cases hj : j = i <;> simp [hj]
    · simp
    · intro l; simp
  simpa using h.extend

assert_kernel_only Viable.extend
assert_kernel_only Represents.midpoint
assert_kernel_only peak_bound
assert_kernel_only HollowImage.proper
assert_kernel_only label_peak
end Zakharov.Family
