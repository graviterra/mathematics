import TetraStereo.Gaussian.ScalarNegativeNoise
import TetraStereo.Gaussian.ScalarNegativeFinite
import TetraStereo.Gaussian.ScalarNegativeScore

/-!
# Graviterra — exact annihilators on arithmetic hats

Independent sampling turns each balanced stage pairing into a pairing
of arithmetic spaces. A generic readout of a label exhausts that label
at each large stage. If the paired matrix disappears, differences between
rows of equal colour annihilate differences between columns of equal
colour. These two sets of differences generate the needed subgroups.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative.Grid

open Set Function Hat Filter
open scoped Topology

variable {S : Hat.System} {G : ℕ → Type} [∀ n, AddCommGroup (G n)] {I : Type} [Fintype I]
  (b : Biform S S G)

def polar (P : Label S I) : Label S I := fun n => annihilator (b n) (P n)

theorem dimension (hb : ∀ n, Balanced (b n)) (P : Label S I) :
    dim P + dim (polar b P) = (Fintype.card I : ℝ) := by
  have h := (dim_tendsto P).add (dim_tendsto (polar b P))
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' (Eventually.of_forall ?_)
  intro n
  change (Fintype.card I : ℝ) = size (S.V n) (P n) + size (S.V n) (annihilator (b n) (P n))
  rw [← size_power (S.V n) I,← size_prod]
  unfold size
  rw [Nat.card_prod,hb n (P n)]

def table (f g : Bundle S I) : Matrix S S G :=
  fun n x y => dot (b n) (f n x) (g n y)

theorem table_apply (f g : Bundle S I) :
    (∑ i, lift b (vector S I f i) (vector S I g i)) = quotient S S G (table b f g) := by
  have h : table b f g = ∑ i, raw b (fun n x => f n x i) (fun n y => g n y i) := by
    funext n x y
    simp only [Finset.sum_apply,table,dot]
    rfl
  rw [h,map_sum]
  rfl

theorem polar_subset (P : Label S I) : hat (polar b P) ⊆ perp (lift b) (hat P) := by
  rintro _ ⟨g,hg,rfl⟩ _ ⟨f,hf,rfl⟩
  rw [table_apply]
  have e : table b f g = 0 := funext fun n => funext fun x => funext fun y => hg n y _ (hf n x)
  rw [e,map_zero]

def refineLabel (P : Label S I) (g : Bundle S I) (c : Matrix S S G) : Label S I :=
  fun n => {
    carrier := {u | u ∈ P n ∧ ∀ y y' : Ω S n, flip c n y = flip c n y' →
      dot (b n) u (g n y - g n y') = 0}
    zero_mem' := ⟨(P n).zero_mem,by simp [dot]⟩
    add_mem' := by
      intro u v hu hv
      refine ⟨(P n).add_mem hu.1 hv.1,fun y y' e => ?_⟩
      simp only [dot,Pi.add_apply,map_add,AddMonoidHom.add_apply,Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (hu.2 y y' e) (hv.2 y y' e)).trans (add_zero _)
    neg_mem' := by
      intro u hu
      refine ⟨(P n).neg_mem hu.1,fun y y' e => ?_⟩
      simp only [dot,Pi.neg_apply,map_neg,AddMonoidHom.neg_apply,Finset.sum_neg_distrib]
      exact (congrArg Neg.neg (hu.2 y y' e)).trans neg_zero }

theorem row_difference (P : Label S I) (f g : Bundle S I) (hf : ∀ n x, f n x ∈ P n)
    (a c : Matrix S S G) (e : a + c = table b f g)
    (n : ℕ) (x x' : Ω S n) (h : a n x = a n x') :
    residue (refineLabel b P g c) f n x = residue (refineLabel b P g c) f n x' := by
  refine (residue_eq ..).mpr ⟨(P n).sub_mem (hf _ _) (hf _ _),fun y y' k => ?_⟩
  have r := rectangle a c n h k
  rw [e] at r
  have d (w : I → S.V n) : dot (b n) (f n x - f n x') w =
      dot (b n) (f n x) w - dot (b n) (f n x') w := by
    simp only [dot,Pi.sub_apply,map_sub,AddMonoidHom.sub_apply,Finset.sum_sub_distrib]
  have l (u : I → S.V n) : dot (b n) u (g n y - g n y') =
      dot (b n) u (g n y) - dot (b n) u (g n y') := by
    simp only [dot,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
  rw [l,d,d]
  exact sub_eq_zero.mpr r

theorem polar_eq (hb : ∀ n, Balanced (b n)) (P : Label S I) :
    perp (lift b) (hat P) = hat (polar b P) := by
  apply Subset.antisymm _ (polar_subset b P)
  intro w hw
  obtain ⟨g,rfl⟩ := vector_onto S I w
  obtain ⟨f,hf,hs⟩ := enumerate P
  have e := hw _ ⟨f,hf,rfl⟩
  rw [table_apply] at e
  obtain ⟨a,c,ha,hc,r⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
  let R := refineLabel b P g c
  have h : vector S I f ∈ hat R :=
    (mem_hat _ _).mpr (follow ha (row_difference b P f g hf a c r))
  have j : R ≤ P := fun _ _ hu => hu.1
  have eq : dim P = dim R := by
    have t := cover_inclusion P R hs h
    rwa [inf_eq_right.mpr j] at t
  have z : vector S I g ∈ hat (polar b R) := by
    apply (mem_hat _ _).mpr
    apply follow hc
    intro n y y' hy
    exact (residue_eq ..).mpr (fun _ hu => hu.2 y y' hy)
  have inc : hat (polar b P) ⊆ hat (polar b R) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,fun n x v hv => hu n x v (j n hv),rfl⟩
  have id : hat (polar b P) = hat (polar b R) := by
    by_contra ne
    exact (dim_strict inc ne).ne (add_left_cancel
      (show dim R + dim (polar b P) = dim R + dim (polar b R) by
        rw [← eq,dimension b hb,eq,dimension b hb]))
  rw [id]
  exact z

theorem perfect (hb : ∀ n, Balanced (b n)) : Perfect (lift b) := by
  constructor
  · rintro I _ _ ⟨P,rfl⟩
    exact ⟨_,(polar_eq b hb P).symm⟩
  rintro I _ _ ⟨P,rfl⟩
  rw [polar_eq b hb,rank_hat,rank_hat]
  exact dimension b hb P

#print axioms dimension
#print axioms table_apply
#print axioms polar_subset
#print axioms row_difference
#print axioms polar_eq
#print axioms perfect

end Graviterra.ScalarIteration.Negative.Grid
end
