import TetraStereo.Combinatorics.GeoTenModels
import TetraStereo.Combinatorics.GeoTenNines

/-!
# Transporting the three-site certificate to every generated row

Choose one model index per label. The selected indices are distinct because
unit configurations are injective. The signed linear identity with zero total
coefficient survives two rational affine changes, from the model to the
configuration and from the configuration to the requested row.
-/
namespace Zakharov.Ten
open Finset
open scoped Classical
variable {P : Sites} {X Y : Configuration (Fin 9) 3}

def Balanced (a b c : Fin 9) (r : Row (Fin 9)) :=
  ∑ i, r i = 3 * (r a + r b + r c)

theorem balanced_gen {a b c : Fin 9}
    (h : ∀ k, Balanced a b c (fun i => X i k))
    {r : Row (Fin 9)} (hr : Generated X (fun _ => True) r) :
    Balanced a b c r := by
  obtain ⟨m,t,hm,w,e⟩ := hr
  unfold Balanced at *
  apply mul_left_cancel₀ hm
  have eq : ∑ i, m * r i = 9*t + ∑ k, w k * (3 * (X a k + X b k + X c k)) := by
    simp only [fun i => e i trivial,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum,h]
    norm_num
  rw [mul_sum,eq,mul_left_comm m 3,mul_add m,mul_add m,e a trivial,e b trivial,e c trivial]
  simp only [mul_add,sum_add_distrib,mul_left_comm (w _) (3:ℤ),← mul_sum]
  ring

private theorem bits (t : Finset ℕ) :
    ∃ s : ℕ, ∀ i, s.testBit i = true ↔ i ∈ t := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨2^a ||| s,fun i => ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,h,mem_insert]
    rw [eq_comm (a:=a) (b:=i)]

private theorem exact_selection (h : UnitConfig Y) (mem : ∀ i, Y i ∈ P) :
    ∃ (s : ℕ) (f : Fin 9 → ℕ), s < 2^P.length ∧ (∀ i, Y i = P[f i]?.getD 0) ∧
      Function.Injective f ∧ (sel P.length s).toFinset = univ.image f := by
  have hchoose (j : Fin 9) : ∃ i : ℕ, i < P.length ∧ Y j = P[i]?.getD 0 := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (mem j)
    exact ⟨i,hi,by simp [List.getElem?_eq_getElem hi,e]⟩
  choose f hf he using hchoose
  have hi : Function.Injective f := by
    intro i j eq
    apply unit_inj h
    rw [he i,he j,eq]
  obtain ⟨m,hm⟩ := bits (univ.image f)
  let s := m % 2^P.length
  have iffbit (i : ℕ) : s.testBit i = true ↔ i < P.length ∧ i ∈ univ.image f := by
    simp [s,Nat.testBit_mod_two_pow,hm,and_comm]
  refine ⟨s,f,Nat.mod_lt _ (by positivity),he,hi,?_⟩
  ext i
  simp only [sel,List.mem_toFinset,List.mem_filter,List.mem_range,iffbit]
  constructor
  · exact fun hit => hit.2.2
  · intro hit
    obtain ⟨j,_,rfl⟩ := mem_image.mp hit
    exact ⟨hf j,hf j,hit⟩

theorem balanced_sites (h : UnitConfig Y) (mem : ∀ i, Y i ∈ P)
    (cert : ∀ s, s < 2^P.length → Valid P s Y → Count P.length s = 9 → NineSum P s) :
    ∃ a b c, ∀ k, Balanced a b c (fun i => Y i k) := by
  obtain ⟨s,f,hf,he,hi,eq⟩ := exact_selection h mem
  let l := sel P.length s
  have nodup : l.Nodup := List.nodup_range.filter _
  have get (i : ℕ) (hi : i ∈ l) : ∃ j, Y j = P[i]?.getD 0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp (eq ▸ List.mem_toFinset.mpr hi : i ∈ univ.image f)
    exact ⟨j,he j⟩
  have valid : Valid P s Y :=
    fun i h₁ h₂ => get i (List.mem_filter.mpr ⟨List.mem_range.mpr h₁,h₂⟩)
  have count : Count P.length s = 9 := by
    change (sel P.length s).length = 9
    rw [← List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ hi,
      card_univ,Fintype.card_fin]
  obtain ⟨u,hu,v,hv,w,hw,key⟩ := cert s hf valid count
  obtain ⟨a,ha⟩ := get u hu
  obtain ⟨b,hb⟩ := get v hv
  obtain ⟨c,hc⟩ := get w hw
  refine ⟨a,b,c,?_⟩
  intro k
  have hk := key k
  rw [← List.sum_toFinset _ nodup,eq,sum_image hi.injOn] at hk
  rw [← ha,← hb,← hc] at hk
  unfold Balanced
  simpa only [he] using hk

def Thirds (P : Sites) := ∀ {X : Configuration (Fin 9) 3}, UnitConfig X → Fits X P →
  ∃ a b c, ∀ r, Generated X (fun _ => True) r → Balanced a b c r

theorem certify_thirds (P : Sites) (blocks : List ℕ)
    (cert : ∀ {s : ℕ}, s < 2^P.length → (∀ e ∈ blocks, s &&& e ≠ e) →
      Count P.length s = 9 → NineSum P s)
    (avoid : ∀ {n : ℕ} {X : Configuration (Fin n) 3}, UnitConfig X →
      ∀ s : ℕ, (∀ i : ℕ, i < P.length → s.testBit i → ∃ j, X j = P[i]?.getD 0) →
        ∀ e ∈ blocks, s &&& e ≠ e) : Thirds P := by
  rintro X hx ⟨Y,mem,gen⟩
  have hy : UnitConfig Y := fun w hw => hx w fun l =>
    (gen l).agrees (fun _ => trivial) hw
  obtain ⟨a,b,c,eq⟩ := balanced_sites hy mem fun s hs ok => cert hs (avoid hy s ok)
  exact ⟨a,b,c,fun _ hr => balanced_gen (fun j => balanced_gen eq (gen j)) hr⟩

theorem all_thirds : ∀ sites ∈ models, Thirds sites := by
  intro sites h
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certify_thirds model0 blocks0 (@nine0) (@avoid0)
  · exact certify_thirds model1 blocks1 (@nine1) (@avoid1)
  · exact certify_thirds model2 blocks2 (@nine2) (@avoid2)
  · exact certify_thirds model3 blocks3 (@nine3) (@avoid3)
  · exact certify_thirds model4 blocks4 (@nine4) (@avoid4)
  · exact certify_thirds model5 blocks5 (@nine5) (@avoid5)
  · exact certify_thirds model6 blocks6 (@nine6) (@avoid6)
  · exact certify_thirds model7 blocks7 (@nine7) (@avoid7)
  · exact certify_thirds model8 blocks8 (@nine8) (@avoid8)
  · exact certify_thirds model9 blocks9 (@nine9) (@avoid9)
  · exact certify_thirds model10 blocks10 (@nine10) (@avoid10)
  · exact certify_thirds model11 blocks11 (@nine11) (@avoid11)

/-- The same three labels work simultaneously for every generated row. -/
theorem common_triple (hx : UnitConfig X) (hc : Covered X) :
    ∃ a b c, ∀ r, Generated X (fun _ => True) r → Balanced a b c r := by
  obtain ⟨sites,mem,fit⟩ := hc
  exact all_thirds sites mem hx fit

theorem third (hx : UnitConfig X) (hc : Covered X) {r : Row (Fin 9)}
    (hr : Generated X (fun _ => True) r) : (3 : ℤ) ∣ ∑ i, r i := by
  obtain ⟨a,b,c,h⟩ := common_triple hx hc
  exact ⟨r a + r b + r c,h r hr⟩

assert_kernel_only balanced_gen
assert_kernel_only balanced_sites
assert_kernel_only certify_thirds
assert_kernel_only all_thirds
assert_kernel_only common_triple
assert_kernel_only third
end Zakharov.Ten
