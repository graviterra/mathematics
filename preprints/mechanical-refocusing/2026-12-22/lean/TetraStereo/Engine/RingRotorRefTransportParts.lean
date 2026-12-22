import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportStep

/-! # The positive and negative parts of divided differences -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

def parity (n b : ℕ) := (Finset.range (n+1)).filter (fun j => (n-j)%2 = b)

theorem parity_card (n b : ℕ) : (parity n b).card ≤ (n+2-b)/2 := by
  rw [← Finset.card_range ((n+2-b)/2)]
  apply Finset.card_le_card_of_injOn (fun j => (n-j)/2)
  · intro j hj
    change j ∈ parity n b at hj
    obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj
    change (n-j)/2 ∈ Finset.range ((n+2-b)/2)
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj e
    change j ∈ parity n b at hj
    change i ∈ parity n b at hi
    obtain ⟨hi,bi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,bj⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hi hj
    change (n-i)/2 = (n-j)/2 at e
    omega

variable {x : ℕ → ℝ} {n : ℕ} {R : ℝ}

def part (hx : StrictMono x) (hbox : ∀ i ≤ n, 0 ≤ x i ∧ x i ≤ R) (b : ℕ) : Atoms R where
  s := (parity n b).image x
  f := fun z => (-1:ℝ)^b * weight x 0 n (Function.invFun x z)
  pos := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj
    rw [Function.leftInverse_invFun hx.injective j]
    have e := weight_pos hx 0 n j (by omega) (by omega)
    rw [Nat.zero_add,show n-j = 2*((n-j)/2)+b by omega,pow_add,pow_mul] at e
    simpa using e
  box := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact hbox _ (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))

theorem part_sum (hx : StrictMono x) (hbox : ∀ i ≤ n, 0 ≤ x i ∧ x i ≤ R)
    (b : ℕ) (g : ℝ → ℝ) :
    (part hx hbox b).val g = (-1:ℝ)^b * ∑ i ∈ parity n b, weight x 0 n i * g (x i) := by
  unfold Atoms.val part
  have he : ∀ j, Function.invFun x (x j) = j := Function.leftInverse_invFun hx.injective
  simp only [Finset.sum_image hx.injective.injOn,he,
    Finset.mul_sum,mul_assoc]

theorem part_difference (hx : StrictMono x) (hbox : ∀ i ≤ n, 0 ≤ x i ∧ x i ≤ R)
    (g : ℝ → ℝ) :
    (part hx hbox 0).val g - (part hx hbox 1).val g = dd x 0 n (fun i => g (x i)) := by
  rw [part_sum,part_sum,pow_zero,one_mul,pow_one,neg_one_mul,sub_neg_eq_add]
  have eq : parity n 1 = (Finset.range (n+1)).filter (fun j => ¬(n-j)%2 = 0) := by
    ext j
    simp only [parity,Finset.mem_filter]
    have e : (n-j)%2 = 1 ↔ ¬ (n-j)%2 = 0 := by omega
    rw [e]
  rw [eq,parity,Finset.sum_filter_add_sum_filter_not]
  exact weights_sum x 0 n (fun i => g (x i)) _ fun j _ hj => Finset.mem_range.mpr (by omega)

def Atoms.unit (a : Atoms R) (ha : 0 < a.mass) : Atoms R where
  s := a.s
  f := fun x => a.f x / a.mass
  pos := fun x hx => div_pos (a.pos x hx) ha
  box := a.box

theorem Atoms.unit_val (a : Atoms R) (ha : 0 < a.mass) (g : ℝ → ℝ) :
    (a.unit ha).val g = a.val g / a.mass := by
  simp only [Atoms.val,unit,Finset.sum_div,div_mul_eq_mul_div]

theorem Atoms.unit_mass (a : Atoms R) (ha : 0 < a.mass) : (a.unit ha).mass = 1 := by
  rw [mass,unit_val]
  exact div_self ha.ne'

theorem normalized {d : ℕ} (hx : StrictMono x)
    (hbox : ∀ i ≤ d+1, 0 ≤ x i ∧ x i ≤ R) :
    ∃ μ ν : Atoms R, μ.mass = 1 ∧ ν.mass = 1 ∧
      μ.s.card ≤ (d+2)/2 ∧ ν.s.card ≤ (d+3)/2 ∧
      (∀ a ∈ μ.s ∪ ν.s, ∃ i ≤ d+1, a = x i) ∧
      0 < gap μ ν (d+1) ∧ (∀ i < d+1, gap μ ν i = 0) ∧
      ∀ g, ν.val g - μ.val g = dd x 0 (d+1) (fun i => g (x i)) * gap μ ν (d+1) := by
  let u := part hx hbox 1
  let v := part hx hbox 0
  have he : v.mass = u.mass := by
    apply sub_eq_zero.mp
    rw [Atoms.mass,Atoms.mass,part_difference]
    exact dd_const _ _ _ _ 1 (fun _ _ _ => rfl)
  have hv : 0 < v.mass := by
    apply v.pos_mass
    exact ⟨x (d+1),Finset.mem_image.mpr ⟨d+1,by simp [parity],rfl⟩⟩
  have hu : 0 < u.mass := he ▸ hv
  let μ := u.unit hu
  let ν := v.unit hv
  have e (g : ℝ → ℝ) : ν.val g - μ.val g = dd x 0 (d+1) (fun i => g (x i)) / u.mass := by
    rw [Atoms.unit_val,Atoms.unit_val,he,← sub_div,part_difference]
  have top : gap μ ν (d+1) = 1 / u.mass := by
    rw [gap,e,dd_monomial hx _ _ _ le_rfl,if_pos rfl]
  refine ⟨μ,ν,u.unit_mass hu,v.unit_mass hv,?_,?_,?_,?_,?_,?_⟩
  · exact Finset.card_image_le.trans ((parity_card (d+1) 1).trans (by omega))
  · exact Finset.card_image_le.trans ((parity_card (d+1) 0).trans (by omega))
  · intro a ha
    rcases Finset.mem_union.mp ha with hi | hi
    all_goals
      obtain ⟨i,hi2,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi2).1),rfl⟩
  · rw [top]; exact one_div_pos.mpr hu
  · intro i hi; rw [gap,e,dd_monomial hx _ _ _ hi.le,if_neg hi.ne,zero_div]
  · intro g; rw [top,e]; ring

assert_kernel_only normalized
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
