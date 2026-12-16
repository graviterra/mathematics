import TetraStereo.Combinatorics.GeoClassPosition
import TetraStereo.Combinatorics.GeoClassTri

/-!
# Passing between integral test rows and coefficient vectors

On a support I, we work modulo the fixed base rows B. A test is attached
to its three coefficients of the modular height rows. Two successive
bounded gains force linearly independent coefficient vectors. A change
of their basis preserves the augmented span on every smaller support.
-/
namespace Zakharov.Specialize.Triple
open Finset
open scoped Classical
variable {ι κ : Type} [Fintype κ] {p : ℕ}
variable {B : κ → ι → ℤ} {I J : ι → Prop} {T U F : ι → ℤ}
variable {y : Fin 3 → ι → ZMod p} {x z w A C D : E (ZMod p)}

def ev (y : Fin 3 → ι → ZMod p) (x : E (ZMod p)) (i : ι) := ∑ k, x k * y k i

def Rep (B : κ → ι → ℤ) (I : ι → Prop) (y : Fin 3 → ι → ZMod p)
    (x : E (ZMod p)) (T : ι → ℤ) :=
  ∃ a : κ → ZMod p, ∀ i, I i → (T i : ZMod p) = ev y x i + ∑ k, a k * B k i

def Mix (B : κ → ι → ℤ) (I : ι → Prop) (X Y F : ι → ZMod p) :=
  ∃ a b : ZMod p, ∃ c : κ → ZMod p, ∀ i, I i → F i = a*X i + b*Y i + ∑ k, c k * B k i

theorem ev_pair (y : Fin 3 → ι → ZMod p) (x z : E (ZMod p)) (a b : ZMod p) (i : ι) :
    ev y (a • x + b • z) i = a * ev y x i + b * ev y z i := by
  simp [ev,add_mul,sum_add_distrib,mul_sum,mul_assoc]

variable [Fact p.Prime]

theorem Shape.line {Y : Fin 3 → E (ZMod p)} {c : Fin 3 → ZMod p}
    (h : Shape Y c x) (y : Fin 3 → ι → ZMod p) (I : ι → Prop) (s : ZMod p) :
    OnLines I (fun k => ev y (Y k)) c (fun i => s * ev y x i) := by
  rcases h with ⟨k,a,rfl⟩ | ⟨a,rfl⟩
  · exact Or.inl ⟨k,s*a,fun i _ => by simp [ev,mul_sum,mul_assoc]⟩
  · refine Or.inr ⟨s*a,fun i _ => ?_⟩
    simp only [ev,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Fin.sum_univ_three]
    ring

theorem Shape.line_one {Y : Fin 3 → E (ZMod p)} {c : Fin 3 → ZMod p}
    (h : Shape Y c x) (y : Fin 3 → ι → ZMod p) (I : ι → Prop) :
    OnLines I (fun k => ev y (Y k)) c (ev y x) := by
  simpa using h.line y I 1

theorem Rep.indep (ht : Rep B I y x T) (hu : Rep B I y z U)
    (nt : ¬ModSpan p B I T) (nu : ¬ModSpan p (extra B T) I U) : Indep x z := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hu
  constructor
  · intro hx
    exact nt ⟨a,fun i hi => by simpa [ev,hx] using ha i hi⟩
  · intro t he
    apply nu
    refine ⟨fun j => j.elim t (fun k => b k-t*a k),fun i hi => ?_⟩
    simp only [Fintype.sum_option,extra,Option.elim,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    rw [hb i hi,ha i hi,he]
    simp only [ev,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    ring

omit [Fact p.Prime] in
theorem Rep.down (ht : Rep B I y x T) (h : ∀ i, J i → I i) : Rep B J y x T := by
  obtain ⟨a,ha⟩ := ht
  exact ⟨a,fun i hi => ha i (h i hi)⟩

theorem Rep.mix (ht : Rep B I y x T) (hx : Pair A C x) :
    Mix B I (ev y A) (ev y C) (fun i => (T i : ZMod p)) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,hc⟩ := ht
  exact ⟨a,b,c,fun i hi => by dsimp only; rw [hc i hi,ev_pair]⟩

theorem Rep.invert (ht : Rep B I y x T) (hu : Rep B I y z U) (hx : Pair x z A) :
    Mix B I (fun i => (T i : ZMod p)) (fun i => (U i : ZMod p)) (ev y A) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,hc⟩ := ht
  obtain ⟨d,hd⟩ := hu
  refine ⟨a,b,fun k => -(a*c k + b*d k),fun i hi => ?_⟩
  dsimp only
  rw [ev_pair,hc i hi,hd i hi]
  simp only [neg_mul,add_mul,sum_neg_distrib,sum_add_distrib,mul_assoc,←mul_sum]
  ring

omit [Fintype κ] in
theorem Pair.one (x y : E (ZMod p)) : Pair x y x := ⟨1,0,by simp⟩
omit [Fintype κ] in
theorem Pair.two (x y : E (ZMod p)) : Pair x y y := ⟨0,1,by simp⟩

theorem Rep.remaining (ht : Rep B I y x T) (hu : Rep B I y z U)
    (hf : Rep B I y w F)
    (fr : Frame A C D) (h : ∀ t, Pair x z t ↔ Pair A C t) :
    Via (extra (extra B T) U) (ev y D) I F := by
  obtain ⟨a,b,c,hw⟩ := fr w
  obtain ⟨s,t,hs⟩ := (h _).mpr (show Pair A C (a • A + b • C) from ⟨a,b,rfl⟩)
  rw [hs] at hw
  obtain ⟨m,hm⟩ := hf
  obtain ⟨k,hk⟩ := ht
  obtain ⟨l,hl⟩ := hu
  refine ⟨c,fun j => j.elim t (fun i => i.elim s (fun r => m r-s*k r-t*l r)),fun i hi => ?_⟩
  simp only [Fintype.sum_option,extra,Option.elim,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
  rw [hm i hi,hk i hi,hl i hi,hw]
  have he : ev y (s • x + t • z + c • D) i =
      (s * ev y x i + t * ev y z i) + c * ev y D i := by
    simp only [ev,Pi.smul_apply,Pi.add_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  rw [he]
  ring

assert_kernel_only Rep.indep
assert_kernel_only Rep.remaining
end Zakharov.Specialize.Triple
