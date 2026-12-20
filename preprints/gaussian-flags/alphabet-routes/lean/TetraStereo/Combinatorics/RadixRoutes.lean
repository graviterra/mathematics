import TetraStereo.Combinatorics.RadixView

/-! # Exact coherence through arbitrary changes of presentation

All routes factor through the same reference cube and its genuine
permutation action. The composition law includes every unused bit string.
-/
namespace Graviterra.Radix.View
open Filter Topology Fintype Equiv
open scoped Classical
noncomputable section
variable {c : Clock} {A : Type} [Fintype A] (u v w : View c A) (k : ℕ)

theorem alignment : ∃ e : u.bits k ≃ c.Bits A k,
    ∀ x ∈ u.good k, x ∈ c.saved A k → e (u.encode k x) = c.send A k x := by
  let X := ↥(u.good k ∩ c.saved A k : Finset _)
  let a : X ↪ u.bits k :=
    ⟨fun x => u.encode k x.val, fun x y h =>
      Subtype.ext (u.inj k (Finset.mem_inter.mp x.property).1
        (Finset.mem_inter.mp y.property).1 h)⟩
  let b : X ↪ c.Bits A k :=
    ⟨fun x => c.send A k x.val, fun x y h =>
      Subtype.ext (c.sends A k (Finset.mem_inter.mp x.property).2
        (Finset.mem_inter.mp y.property).2 h)⟩
  obtain ⟨e,he⟩ := Alphabet.Rectangle.extend ((u.size k).trans (c.bits_card A k).symm) a b
  exact ⟨e,fun x hx hy => he ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩⟩

def link := (u.alignment k).choose

def route (g : Perm A) : u.bits k ≃ v.bits k :=
  ((u.link k).trans ((c.code A k).act g)).trans (v.link k).symm

theorem id_route : u.route u k 1 = Equiv.refl _ := by
  ext x
  simp [route]

theorem chain (g h : Perm A) :
    (u.route v k g).trans (v.route w k h) = u.route w k (h*g) := by
  ext x
  simp [route]

theorem reverse (g : Perm A) : (u.route v k g).symm = v.route u k g⁻¹ := by
  ext x
  simp [route]

theorem correct (g : Perm A) (x : c.Words A k) (hu : x ∈ u.good k)
    (hr : x ∈ c.saved A k) (hv : (g ∘ x) ∈ v.good k) :
    u.route v k g (u.encode k x) = v.encode k (g ∘ x) := by
  have h := (c.code A k).stable g x hr
  change (g ∘ x) ∈ c.saved A k at h
  apply (v.link k).injective
  have src : u.link k (u.encode k x) = _ := (u.alignment k).choose_spec x hu hr
  have dst : v.link k (v.encode k (g ∘ x)) = _ := (v.alignment k).choose_spec _ hv h
  rw [route,trans_apply,trans_apply,apply_symm_apply,src,dst,
      c.send_eq A k hr,c.send_eq A k h]
  exact c.equivariant A k g ⟨x,hr⟩

#print axioms alignment
#print axioms id_route
#print axioms chain
#print axioms reverse
#print axioms correct
end
end Graviterra.Radix.View
