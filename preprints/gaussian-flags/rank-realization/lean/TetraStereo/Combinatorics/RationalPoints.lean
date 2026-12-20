import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Module.BigOperators

/-! Rational vector spaces of formal expressions modulo the expressions
that vanish on a filter of tests. -/
namespace Graviterra.RationalPoints
open Filter
noncomputable section

abbrev Rel (W : Type*) [AddCommGroup W] [Module ℚ W] (n : ℕ) :=
  Submodule ℚ (Fin n → W)

variable {V W Ω : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {m n : ℕ}

def mat (W : Type*) [AddCommGroup W] [Module ℚ W] (t : Fin m → Fin n → ℚ) :
    (Fin n → W) →ₗ[ℚ] (Fin m → W) where
  toFun x i := ∑ j, t i j • x j
  map_add' := by intros; ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x; ext
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem natural (L : V →ₗ[ℚ] W) (t : Fin m → Fin n → ℚ) (x : Fin n → V) :
    L ∘ mat V t x = mat W t (L ∘ x) := by
  ext i
  simp [mat,map_sum]

structure Points (V W Ω : Type*) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] where
  F : Filter Ω
  ev : Ω → V →ₗ[ℚ] W

namespace Points
variable (p : Points V W Ω)

def null : Submodule ℚ V where
  carrier := {x | ∀ᶠ w in p.F, p.ev w x = 0}
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  add_mem' := by
    intro a b ha hb
    change ∀ᶠ w in p.F, p.ev w a = 0 at ha
    change ∀ᶠ w in p.F, p.ev w b = 0 at hb
    exact (ha.and hb).mono fun w h => by simp [h.1,h.2]
  smul_mem' := by
    intro r a ha
    change ∀ᶠ w in p.F, p.ev w a = 0 at ha
    exact ha.mono fun w h => by simp [h]

abbrev Space := V ⧸ p.null
def read (x : Fin n → V) : Fin n → p.Space := p.null.mkQ ∘ x

theorem onto (y : Fin n → p.Space) : ∃ x, p.read x = y := by
  choose x hx using fun i => p.null.mkQ_surjective (y i)
  exact ⟨x,funext hx⟩

theorem eq_iff (x y : Fin n → V) : p.read x = p.read y ↔
    ∀ᶠ w in p.F, p.ev w ∘ x = p.ev w ∘ y := by
  simp only [read, funext_iff, Function.comp_apply, eventually_all]
  apply forall_congr'
  intro i
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (∀ᶠ w in p.F, p.ev w (x i - y i) = 0) ↔ _
  simp only [map_sub,sub_eq_zero]

def realize (A : Rel W n) : Rel p.Space n where
  carrier := {y | ∃ x, p.read x = y ∧ ∀ᶠ w in p.F, p.ev w ∘ x ∈ A}
  zero_mem' := ⟨0, by ext; simp [read], Eventually.of_forall fun w => by
    rw [show p.ev w ∘ (0 : Fin n → V) = 0 by ext; simp]; exact A.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl,h⟩ ⟨y,rfl,k⟩
    refine ⟨x+y,by ext; simp [read], (h.and k).mono fun w hw => ?_⟩
    rw [show p.ev w ∘ (x+y) = p.ev w ∘ x + p.ev w ∘ y by ext; simp]
    exact A.add_mem hw.1 hw.2
  smul_mem' := by
    rintro r _ ⟨x,rfl,h⟩
    refine ⟨r • x,by ext; simp [read], h.mono fun w hw => ?_⟩
    rw [show p.ev w ∘ (r • x) = r • (p.ev w ∘ x) by ext; simp]
    exact A.smul_mem _ hw

theorem mem (x : Fin n → V) (A : Rel W n) :
    p.read x ∈ p.realize A ↔ ∀ᶠ w in p.F, p.ev w ∘ x ∈ A := by
  constructor
  · rintro ⟨y,e,h⟩
    exact (h.and ((p.eq_iff y x).mp e)).mono fun w k => k.2 ▸ k.1
  · exact fun h => ⟨x,rfl,h⟩

theorem top : p.realize (⊤ : Rel W n) = ⊤ := by
  ext y
  obtain ⟨x,rfl⟩ := p.onto y
  simp [p.mem]

theorem bot : p.realize (⊥ : Rel W n) = ⊥ := by
  ext y
  obtain ⟨x,rfl⟩ := p.onto y
  have z : p.read (0 : Fin n → V) = 0 := by ext; simp [read]
  simpa [p.mem,z,Submodule.mem_bot,
    show ∀ w, p.ev w ∘ (0 : Fin n → V) = (0 : Fin n → W) by intro; ext; simp]
    using (p.eq_iff x 0).symm

theorem inf (A B : Rel W n) : p.realize (A ⊓ B) = p.realize A ⊓ p.realize B := by
  ext y
  obtain ⟨x,rfl⟩ := p.onto y
  simp only [p.mem,Submodule.mem_inf,eventually_and]

theorem mono {A B : Rel W n} (h : A ≤ B) : p.realize A ≤ p.realize B := by
  intro y hy
  obtain ⟨x,rfl⟩ := p.onto y
  exact (p.mem _ _).mpr (((p.mem _ _).mp hy).mono fun _ e => h e)


theorem comap (t : Fin m → Fin n → ℚ) (A : Rel W m) :
    p.realize (A.comap (mat W t)) = (p.realize A).comap (mat p.Space t) := by
  ext y
  obtain ⟨x,rfl⟩ := p.onto y
  rw [p.mem, Submodule.mem_comap, show mat p.Space t (p.read x) = p.read (mat V t x)
    from (natural p.null.mkQ t x).symm, p.mem]
  simp only [Submodule.mem_comap,natural]

/-- Witnesses need only hold on a set in the filter. -/
def HasImages (t : Fin m → Fin n → ℚ) (A : Rel W n) :=
  ∀ x : Fin m → V, (∀ᶠ w in p.F, p.ev w ∘ x ∈ A.map (mat W t)) →
    ∃ y : Fin n → V, ∀ᶠ w in p.F,
      p.ev w ∘ y ∈ A ∧ mat W t (p.ev w ∘ y) = p.ev w ∘ x

theorem image (t : Fin m → Fin n → ℚ) (A : Rel W n) (h : p.HasImages t A) :
    p.realize (A.map (mat W t)) = (p.realize A).map (mat p.Space t) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x,rfl⟩ := p.onto v
    obtain ⟨y,hy⟩ := h x ((p.mem _ _).mp hv)
    refine Submodule.mem_map.mpr ⟨p.read y,(p.mem _ _).mpr (hy.mono fun _ e => e.1),?_⟩
    rw [show mat p.Space t (p.read y) = p.read (mat V t y)
        from (natural p.null.mkQ t y).symm,p.eq_iff]
    exact hy.mono fun w e => (natural (p.ev w) t y).trans e.2
  · rintro v ⟨u,hu,rfl⟩
    obtain ⟨y,rfl⟩ := p.onto u
    rw [show mat p.Space t (p.read y) = p.read (mat V t y)
        from (natural p.null.mkQ t y).symm,p.mem]
    exact ((p.mem _ _).mp hu).mono fun w e =>
      Submodule.mem_map.mpr ⟨p.ev w ∘ y,e,(natural (p.ev w) t y).symm⟩

theorem sup (A B : Rel W n)
    (h : ∀ x : Fin n → V, (∀ᶠ w in p.F, p.ev w ∘ x ∈ A ⊔ B) →
       ∃ y : Fin n → V, ∀ᶠ w in p.F, p.ev w ∘ y ∈ A ∧ p.ev w ∘ (x-y) ∈ B) :
    p.realize (A ⊔ B) = p.realize A ⊔ p.realize B := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x,rfl⟩ := p.onto v
    obtain ⟨y,hy⟩ := h x ((p.mem _ _).mp hv)
    refine Submodule.mem_sup.mpr ⟨p.read y,(p.mem _ _).mpr (hy.mono fun _ e => e.1),
      p.read (x-y),(p.mem _ _).mpr (hy.mono fun _ e => e.2),?_⟩
    ext; simp [read]
  · exact sup_le (p.mono le_sup_left) (p.mono le_sup_right)

#print axioms Points.mem
#print axioms Points.image
#print axioms Points.sup
end Points
end
end Graviterra.RationalPoints
