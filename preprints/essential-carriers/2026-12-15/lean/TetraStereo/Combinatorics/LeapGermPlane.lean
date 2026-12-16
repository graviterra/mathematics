import TetraStereo.Combinatorics.LeapGermGraph
import TetraStereo.Combinatorics.LeapGermArc

/-! # Projection of each eight-site block to one fixed planar drawing -/
namespace TetraStereo.Combinatorics.Universal.LeapGerm.Drawing
noncomputable section
variable {n : ℕ}

abbrev P := Fin 3 → ℝ
def pt (v : ℚ) (x : Atom n) : P := fun i => pose n v x.1 x.2 i
def interp (p q : P) (t : ℝ) : P := fun i => (1-t)*p i + t*q i
def X : Fin 8 → ℝ := ![0,2,3,2,0,-1,-1,3]
def Y : Fin 8 → ℝ := ![0,0,2,4,4,2,-2,-2]
def mix (f : Fin 8 → ℝ) (e : Fin 8) (t : ℝ) := (1-t)*f (src e)+t*f (dst e)

def linX : Block n → P → ℝ
  | none => fun p => -2 * p 2
  | some i => fun p => 19/104 * (gx (param i)*p 1-gy (param i)*p 0)

def linY : Block n → P → ℝ
  | none => fun p => 30/13 * p 1
  | some i => fun p => -4/19 * (gx (param i)*p 0+gy (param i)*p 1)

@[local simp] private theorem v32 {α : Type} (a b c : α) : ![a,b,c] (2 : Fin 3) = c := rfl
@[local simp] private theorem v82 {α : Type} (a b c d e f g h : α) : ![a,b,c,d,e,f,g,h] (2 : Fin 8) = c := rfl
@[local simp] private theorem v83 {α : Type} (a b c d e f g h : α) : ![a,b,c,d,e,f,g,h] (3 : Fin 8) = d := rfl
@[local simp] private theorem v84 {α : Type} (a b c d e f g h : α) : ![a,b,c,d,e,f,g,h] (4 : Fin 8) = e := rfl
@[local simp] private theorem v85 {α : Type} (a b c d e f g h : α) : ![a,b,c,d,e,f,g,h] (5 : Fin 8) = f := rfl
@[local simp] private theorem v86 {α : Type} (a b c d e f g h : α) : ![a,b,c,d,e,f,g,h] (6 : Fin 8) = g := rfl
@[local simp] private theorem v87 {α : Type} (a b c d e f g h : α) : ![a,b,c,d,e,f,g,h] (7 : Fin 8) = h := rfl

set_option maxHeartbeats 1500000 in
theorem projected (v : ℚ) (b : Block n) (j : Fin 8) :
    linX b (pt v (b,j)) - linX b (pt v (b,0)) = X j ∧
    linY b (pt v (b,j)) - linY b (pt v (b,0)) = Y j := by
  cases b with
  | none => fin_cases j <;> norm_num [linX,linY,pt,pose,anchor,localPose,Z,X,Y]
  | some i =>
    have circ := circle (param i)
    fin_cases j <;> constructor <;>
      norm_num [linX,linY,pt,pose,grid,localPose,Z,X,Y,axis,side,gx_cast,gy_cast,pq_eq] <;>
      ring_nf <;> linarith only [circ]

def edgePt (v : ℚ) (b : Block n) (e : Fin 8) (t : ℝ) :=
  interp (pt v (b,src e)) (pt v (b,dst e)) t

theorem project_edge (v : ℚ) (b : Block n) (e : Fin 8) (t : ℝ) :
    linX b (edgePt v b e t) - linX b (pt v (b,0)) = mix X e t ∧
    linY b (edgePt v b e t) - linY b (pt v (b,0)) = mix Y e t := by
  obtain ⟨hx,hy⟩ := projected v b (src e)
  obtain ⟨hx',hy'⟩ := projected v b (dst e)
  rw [mix,mix,← hx,← hx',← hy,← hy']
  cases b <;> constructor <;> simp only [linX,linY,edgePt,interp] <;> ring

def meet (x y a b : Fin 8) : Prop := x = a ∨ x = b ∨ y = a ∨ y = b

set_option maxHeartbeats 1500000 in
theorem planar (e f : Fin 8) {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hx : mix X e t = mix X f u) (hy : mix Y e t = mix Y f u) :
    meet (src e) (dst e) (src f) (dst f) := by
  obtain ⟨t₀,t₁⟩ := ht
  obtain ⟨u₀,u₁⟩ := hu
  fin_cases e <;> fin_cases f <;>
    norm_num [meet,mix,X,Y,src,dst] at hx hy ⊢ <;> linarith

theorem same_block (v : ℚ) (b : Block n) (e f : Fin 8) {t u : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (h : edgePt v b e t = edgePt v b f u) : meet (src e) (dst e) (src f) (dst f) := by
  obtain ⟨hx,hy⟩ := project_edge v b e t
  obtain ⟨ax,ay⟩ := project_edge v b f u
  rw [h] at hx hy
  exact planar _ _ ht hu (hx.symm.trans ax) (hy.symm.trans ay)

set_option maxHeartbeats 1500000 in
theorem at_vertex (e j : Fin 8) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : mix X e t = X j) (hy : mix Y e t = Y j) : src e = j ∨ dst e = j := by
  obtain ⟨t₀,t₁⟩ := ht
  fin_cases e <;> fin_cases j <;>
    first | decide | (exfalso; norm_num [mix,X,Y,src,dst] at hx hy <;> linarith)

assert_kernel_only same_block
assert_kernel_only at_vertex
end
end TetraStereo.Combinatorics.Universal.LeapGerm.Drawing
