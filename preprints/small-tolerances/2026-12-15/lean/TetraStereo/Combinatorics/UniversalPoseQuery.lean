import TetraStereo.Combinatorics.UniversalPoseCompile
import TetraStereo.Combinatorics.UniversalPoseHelly

/-! # Correlated pose classes and shared orientations at ordered sites

Every selector names actual atoms, including carriers shared with other
constraints. A group asks for one orientation across all selected sites
in all admitted poses. Singleton groups keep different sites independent.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip UniversalStereo UniversalCarbon Twist

structure Probe (I : Type) where
  site : Site I
  order : Geometry
  deriving DecidableEq, Repr

structure Group (I : Type) where
  probes : List (Probe I)
  margin : ℚ
  deriving DecidableEq, Repr

variable {I α : Type}

def Probe.Fit (x : Probe I) (p : I → V) (t : ℝ) (m : V) :=
  Fits (p x.site.b - p x.site.a) (x.site.normals x.order p) t m

def Group.Stable (g : Group I) (D : (I → V) → Prop) : Prop :=
  ∃ m, ∀ p, D p → ∀ x ∈ g.probes, x.Fit p g.margin m

def Group.Local (g : Group I) (p : Fin 3 → I → V) : Prop :=
  ∀ x ∈ g.probes, ∀ y ∈ g.probes, ∀ z ∈ g.probes, ∃ m,
    x.Fit (p 0) g.margin m ∧ y.Fit (p 1) g.margin m ∧ z.Fit (p 2) g.margin m

theorem Group.three_poses (g : Group I) (D : (I → V) → Prop) (h : 0 < g.margin) :
    g.Stable D ↔ ∀ p : Fin 3 → I → V, (∀ i, D (p i)) → g.Local p := by
  constructor
  · rintro ⟨m,f⟩ p hp x hx y hy z hz
    exact ⟨m,f _ (hp 0) x hx,f _ (hp 1) y hy,f _ (hp 2) z hz⟩
  intro f
  let P := {p : I → V // D p} × {x // x ∈ g.probes}
  let a (k : P) := k.1.val k.2.val.site.b - k.1.val k.2.val.site.a
  let r (k : P) := k.2.val.site.normals k.2.val.order k.1.val
  have e : TripleFit a r g.margin := by
    intro i j k
    have ok (l : Fin 3) : D (![i.1.val,j.1.val,k.1.val] l) := by
      fin_cases l
      · exact i.1.property
      · exact j.1.property
      exact k.1.property
    exact f _ ok _ i.2.property _ j.2.property _ k.2.property
  obtain ⟨m,s⟩ := (three (a := a) (r := r)
    (fun _ _ => transverse _ _) (by exact_mod_cast h : 0 < (g.margin : ℝ))).mpr e
  exact ⟨m,fun p hp x hx => s (⟨p,hp⟩,⟨x,hx⟩)⟩

def inspectThree (v : Fin 3 → I → Vec α) (xs : Fin 3 → Probe I) (t : ℚ) : Formula α :=
  block (List.finRange 3) 0
    (fun i => minus (v i (xs i).site.b) (v i (xs i).site.a))
    (fun i => (xs i).site.expressions (xs i).order (v i)) t

theorem inspectThree_iff (ρ : α → ℝ) (v : Fin 3 → I → Vec α)
    (xs : Fin 3 → Probe I) (t : ℚ) :
    (inspectThree v xs t).Holds ρ ↔
      ∃ m, ∀ i, (xs i).Fit (fun j => Vec.realize ρ (v i j)) t m := by
  unfold inspectThree
  rw [block_iff ρ _ (fun i => List.mem_finRange i)]
  · simp only [Common,Probe.Fit,realize_minus,Site.normal_eval]
  intro i j
  rw [Site.normal_eval,realize_minus]
  exact transverse _ _

def Group.test (g : Group I) (v : Fin 3 → I → Vec α) : Formula α :=
  .all g.probes fun x => .all g.probes fun y => .all g.probes fun z =>
    inspectThree v ![x,y,z] g.margin

theorem Group.test_iff (g : Group I) (ρ : α → ℝ) (v : Fin 3 → I → Vec α) :
    (g.test v).Holds ρ ↔ g.Local (fun i j => Vec.realize ρ (v i j)) := by
  simp only [test,Formula.holds_all,inspectThree_iff,Local]
  repeat' (apply forall_congr'; intro)
  apply exists_congr
  intro m
  constructor
  · exact fun h => ⟨h 0,h 1,h 2⟩
  rintro ⟨x,y,z⟩ k
  fin_cases k <;> assumption

assert_kernel_only Group.three_poses
assert_kernel_only inspectThree_iff
assert_kernel_only Group.test_iff
end TetraStereo.Combinatorics.Universal.Pose
