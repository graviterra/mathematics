import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Clipped subadditivity without a linear score representation

d is squared distance. The midpoint hypothesis is the nonpositive
curvature inequality. The four vertices have opposite edges with
equal cost and two diagonals with equal cost. No joint splitting of
the four vertices is required.
-/
namespace Graviterra.OrbitCost

variable {A I : Type*}

structure Curvature (d : A → A → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ d a b
  symm : ∀ a b, d a b = d b a
  mid : ∀ a b, ∃ m, ∀ z, 4 * d z m ≤ 2 * d z a + 2 * d z b - d a b

theorem quad {d : A → A → ℝ} (h : Curvature d) (a b c e : A) :
    d a c + d b e ≤ d a b + d b c + d c e + d e a := by
  obtain ⟨m,hm⟩ := h.mid a c
  obtain ⟨n,hn⟩ := h.mid b e
  linarith [hm b,hm e,hn m,h.nonneg m n,h.symm m b,h.symm m e,
            h.symm b a,h.symm e c]

abbrev Vec (I : Type*) := I → ℕ
def clip (m e f : Vec I) : Vec I := fun i => min (m i) (e i + f i)
def Fits (m e : Vec I) := ∀ i, e i ≤ m i

def Squares (d : A → A → ℝ) (m : Vec I) (cost : Vec I → ℝ) : Prop :=
  ∀ e f, Fits m e → Fits m f → ∃ a b c y,
    d a b = cost e ∧ d b c = cost f ∧ d c y = cost e ∧ d y a = cost f ∧
    d a c = cost (clip m e f) ∧ d b y = cost (clip m e f)

theorem clipped {d : A → A → ℝ} {m : Vec I} {cost : Vec I → ℝ}
    (h : Curvature d) (s : Squares d m cost)
    (e f : Vec I) (he : Fits m e) (hf : Fits m f) :
    cost (clip m e f) ≤ cost e + cost f := by
  obtain ⟨a,b,c,y,u,v,w,z,r,t⟩ := s e f he hf
  have sq := quad h a b c y
  rw [u,v,w,z,r,t] at sq
  linarith

/-- The clipped cost pays for the entire independent displacement.
The slots need not have the same dimension. -/
theorem lower {d : A → A → ℝ} {m : Vec I} {cost : Vec I → ℝ}
    (h : Curvature d) (s : Squares d m cost) (full : cost m = 2)
    (a b c e : Vec I) (ha : Fits m a) (hb : Fits m b) (hc : Fits m c) (he : Fits m e)
    (cover : ∀ i, m i ≤ a i + b i + c i + e i)
    (D : ℝ) (a' : cost a ≤ D) (b' : cost b ≤ D) (c' : cost c ≤ D) (e' : cost e ≤ D) :
    1/2 ≤ D := by
  have hf (u v : Vec I) : Fits m (clip m u v) := fun _ => min_le_left _ _
  have all : clip m (clip m a b) (clip m c e) = m := by
    funext i
    specialize cover i
    unfold clip
    omega
  have hh := clipped h s _ _ (hf a b) (hf c e)
  rw [all,full] at hh
  linarith [clipped h s a b ha hb,clipped h s c e hc he]

/-- The scalar coordinates of the four supports in each row.
The coefficient on q is the vertex label. That on v is a masked label. -/
def slope (a b : Bool) (i : ℕ) := (if a then i % 2 else 0) +
    (if b then 2 * (i / 2) else 0)

theorem row (a b : Bool) :
    ((slope a b 0 ≠ slope a b 1) ↔ a = true) ∧
    ((slope a b 2 ≠ slope a b 3) ↔ a = true) ∧
    ((slope a b 0 ≠ slope a b 2) ↔ b = true) ∧
    ((slope a b 1 ≠ slope a b 3) ↔ b = true) ∧
    ((slope a b 0 ≠ slope a b 3) ↔ a = true ∨ b = true) ∧
    ((slope a b 1 ≠ slope a b 2) ↔ a = true ∨ b = true) := by
  cases a <;> cases b <;> decide +kernel


#print axioms row

/-- A robust form. c is the maximum in each class. δ bounds the spread
within any one class. For combining costs we need only the two diagonal
lower bounds and edge upper bounds in each quadrilateral. -/
def Approx (d : A → A → ℝ) (m : Vec I) (c : Vec I → ℝ) (δ : ℝ) : Prop :=
  ∀ e f, Fits m e → Fits m f → ∃ a b y z,
    d a b ≤ c e ∧ d b y ≤ c f ∧ d y z ≤ c e ∧ d z a ≤ c f ∧
    c (clip m e f) ≤ d a y + δ ∧ c (clip m e f) ≤ d b z + δ

theorem robust {d : A → A → ℝ} {m : Vec I} {cost : Vec I → ℝ} {δ D : ℝ}
    (h : Curvature d) (s : Approx d m cost δ) (full : 2 ≤ cost m)
    (a b c e : Vec I) (ha : Fits m a) (hb : Fits m b) (hc : Fits m c) (he : Fits m e)
    (cover : ∀ i, m i ≤ a i + b i + c i + e i)
    (u : cost a ≤ D + δ) (v : cost b ≤ D + δ)
    (w : cost c ≤ D + δ) (z : cost e ≤ D + δ) :
    2 ≤ 4*D + 7*δ := by
  have sub (i j : Vec I) (hi : Fits m i) (hj : Fits m j) :
      cost (clip m i j) ≤ cost i + cost j + δ := by
    obtain ⟨p,q,r,t,h₁,h₂,h₃,h₄,h₅,h₆⟩ := s i j hi hj
    linarith only [quad h p q r t,h₁,h₂,h₃,h₄,h₅,h₆]
  have hf (i j : Vec I) : Fits m (clip m i j) := fun _ => min_le_left _ _
  have all : clip m (clip m a b) (clip m c e) = m := by
    funext i
    specialize cover i
    unfold clip
    omega
  have hh := sub _ _ (hf a b) (hf c e)
  rw [all] at hh
  linarith only [hh,full,u,v,w,z,sub a b ha hb,sub c e hc he]

#print axioms robust
#print axioms lower

/-- A four-by-four grid gives a better robust bound. List each square
    in cyclic order. Its opposite pairs are (i0,i2) and (i1,i3). -/
inductive Corner | i0 | i1 | i2 | i3
open Corner
def Edges (d : A → A → ℝ) (f : Corner → A) (u : ℝ) :=
  d (f i0) (f i1) ≤ u ∧ d (f i1) (f i2) ≤ u ∧
  d (f i2) (f i3) ≤ u ∧ d (f i3) (f i0) ≤ u

def Diags (d : A → A → ℝ) (f : Corner → A) :=
  d (f i0) (f i2) + d (f i1) (f i3)

def Cross (d : A → A → ℝ) (f : Corner → Corner → A) (r s u v : Corner) :=
  d (f r u) (f s v) + d (f s u) (f r v)

/-- No orbit condition on intermediate distances. -/
theorem cube {d : A → A → ℝ} (h : Curvature d) (f : Corner → Corner → A)
    (D δ : ℝ) (rows : ∀ r, Edges d (f r) (D+δ))
    (cols : ∀ c, Edges d (fun r => f r c) (D+δ))
    (h00 : 4-2*δ ≤ Cross d f i0 i2 i0 i2)
    (h01 : 4-2*δ ≤ Cross d f i0 i2 i1 i3)
    (h10 : 4-2*δ ≤ Cross d f i1 i3 i0 i2)
    (h11 : 4-2*δ ≤ Cross d f i1 i3 i1 i3) :
    2 ≤ 4*D + 5*δ := by
  have diag (g : Corner → A) (hg : Edges d g (D+δ)) : Diags d g ≤ 4*(D+δ) := by
    obtain ⟨a,b,c,e⟩ := hg
    unfold Diags
    linarith only [a,b,c,e,quad h (g i0) (g i1) (g i2) (g i3)]
  have rect (r s u v : Corner) :
      Cross d f r s u v ≤ d (f r u) (f s u) + d (f s u) (f s v) +
        d (f r v) (f s v) + d (f r u) (f r v) := by
    have eq := quad h (f r u) (f s u) (f s v) (f r v)
    rw [h.symm (f s v) (f r v),h.symm (f r v) (f r u)] at eq
    exact eq
  have rr (r) := diag _ (rows r)
  have cc (c) := diag _ (cols c)
  unfold Diags at rr cc
  linarith only [rr i0,rr i1,rr i2,rr i3,cc i0,cc i1,cc i2,cc i3,
    h00.trans (rect i0 i2 i0 i2),h01.trans (rect i0 i2 i1 i3),
    h10.trans (rect i1 i3 i0 i2),h11.trans (rect i1 i3 i1 i3)]

#print axioms cube
end Graviterra.OrbitCost
