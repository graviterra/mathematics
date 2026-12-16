import TetraStereo.Combinatorics.ShortExactLayerFrame

/-!
# The weak side with two binary layers

On a support meeting both layers, the number of ones is strictly
between zero and the prime. A projection nonzero on one preserves
this detector. Inside a layer use the two aligned directions.
-/
namespace Zakharov.Transport.Trio
open Specialize.Triple Finset
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

def Split (B : ι → Fin 2 → ZMod p) (X : ι → E K) (S : Finset ι) :=
  ∃ (d : E K) (b : ι → ZMod p) (c : K) (v : Fin 2 → K),
    (∀ i ∈ S, b i = 0 ∨ b i = 1) ∧
    (∀ i ∈ S, algebraMap (ZMod p) K (b i) = c +
      (∑ j, v j * algebraMap (ZMod p) K (B i j)) + test d (X i)) ∧
    ∀ a : ZMod p, a = 0 ∨ a = 1 → ∃ x, Indep d x ∧ On B X (S.filter (fun i => b i = a)) x

theorem binary_sum {b : Fin p → ZMod p} (bit : ∀ i, b i = 0 ∨ b i = 1)
    (hz : ∑ i, b i = 0) : (∀ i, b i = 0) ∨ (∀ i, b i = 1) := by
  let S := univ.filter (fun i => b i = 1)
  have div : p ∣ S.card := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have eq (i) : b i = if b i = 1 then 1 else 0 := by
      rcases bit i with e|e <;> simp [e]
    simpa only [S,sum_boole] using (sum_congr rfl (fun i _ => eq i)).symm.trans hz
  by_cases hs : S.card = 0
  · left
    intro i
    exact (bit i).resolve_right fun e => (card_pos.mpr
      (show S.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩)).ne' hs
  · have all : S = univ := eq_of_subset_of_card_le (subset_univ S)
      (by simpa using Nat.le_of_dvd (Nat.pos_of_ne_zero hs) div)
    exact .inr fun i => (mem_filter.mp (show i ∈ S by rw [all]; exact mem_univ _)).2

variable {B : ι → Fin 2 → ZMod p} {X : ι → E K} [DecidableEq ι] {T : Finset ι}

theorem Split.handles [Finite K] (h : Split B X T) :
    ∃ U : Fin 3 → E K, Frame (U 0) (U 1) (U 2) ∧
      ∀ S ⊆ T, Handles p U (Sums B X S) := by
  obtain ⟨d,b,c,v,bit,aff,layers⟩ := h
  obtain ⟨x,hx,onx⟩ := layers 0 (.inl rfl)
  obtain ⟨y,hy,ony⟩ := layers 1 (.inr rfl)
  obtain ⟨U,hd,f,ax,ay⟩ := layer_frame p hx hy
  refine ⟨U,f,fun S sub => ?_⟩
  have rd := (on_of_affine (v:=v) (c:=c) (r:=b) aff).reads sub
  by_cases h₀ : S ⊆ T.filter (fun i => b i = 0)
  · exact .inl ⟨d,x,ax,rd,onx.reads h₀⟩
  by_cases h₁ : S ⊆ T.filter (fun i => b i = 1)
  · exact .inl ⟨d,y,ay,rd,ony.reads h₁⟩
  refine .inr ⟨1,one_ne_zero,?_⟩
  rintro φ hφ _ ⟨g,hg,hs,_,rfl⟩ bad
  have inT (i) : g i ∈ T := sub (hg ▸ mem_image_of_mem _ (mem_univ i))
  have eq := read (v:=v) (c:=c) (x:=d) (r:=b ∘ g) g hs (fun i => aff _ (inT i))
  have eq' : test d (total X g) = (∑ i, (b ∘ g) i) • (1 : K) := by
    rw [Algebra.smul_def,mul_one,eq]
  have hz := bad 0
  rw [hd,eq',map_smul,smul_eq_mul] at hz
  have lift (a : ZMod p) (ha : ∀ i, (b ∘ g) i = a) : S ⊆ T.filter (fun i => b i = a) := by
    rw [← hg]
    exact image_subset_iff.mpr fun i _ => mem_filter.mpr ⟨inT i,ha i⟩
  exact (binary_sum (b:=b ∘ g) (fun i => bit _ (inT i))
    ((mul_eq_zero.mp hz).resolve_right hφ)).elim (fun e => h₀ (lift 0 e)) (fun e => h₁ (lift 1 e))

assert_kernel_only binary_sum
assert_kernel_only Split.handles
end Zakharov.Transport.Trio
