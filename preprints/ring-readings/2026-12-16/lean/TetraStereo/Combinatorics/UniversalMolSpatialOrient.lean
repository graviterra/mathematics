import TetraStereo.Combinatorics.UniversalMolSpatialRoute
import TetraStereo.Combinatorics.UniversalMolSpatialParityPlane
import TetraStereo.Combinatorics.UniversalPlaneGeometryBasis

/-! # A normal form for arbitrary hinged spatial assemblies

Pick a direct extension on each planar chart. The sign of every relative
motion is then determined by the two endpoint signs. Every original
placement is recovered up to a single proper motion, even if its charts
have different ranks or have extra overlaps outside the chosen routes.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Net
open HexagonStrip HexagonCage Path
open scoped InnerProductSpace

def Oriented (T : Motion) (s : Bool) :=
  ∀ w x y z, det (T x-T w) (T y-T w) (T z-T w) =
    if s then -det (x-w) (y-w) (z-w) else det (x-w) (y-w) (z-w)

variable {I B J : Type} (N : Net I B J)
def Planar (b : B) :=
  ∃ n o : V, n ≠ 0 ∧ ∀ i, N.atSite b i → ⟪n,N.point b i-o⟫_ℝ = 0

def Normal (s : B → Bool) := ∀ b, N.Planar b → s b = false

theorem oriented_cover {q : I → V} (h : N.Fits q) :
    ∃ (T : B → Motion) (s : B → Bool), Gluing.Places N.atSite N.point T q ∧
      (∀ b, Oriented (T b) (s b)) ∧ N.Normal s := by
  obtain ⟨U,hU⟩ := Gluing.local_iff.mp h
  have each (b : B) : ∃ (T : Motion) (s : Bool),
      (∀ i, N.atSite b i → T (N.point b i) = q i) ∧ Oriented T s ∧
      (N.Planar b → s = false) := by
    by_cases p : N.Planar b
    · obtain ⟨n,o,nz,plane⟩ := p
      obtain ⟨T,agree,direct⟩ := Motion.orient_plane (U b) n o nz
      exact ⟨T,false,fun i hi => (agree _ (plane i hi)).trans (hU b i hi),direct,fun _ => rfl⟩
    rcases Motion.det_cases (U b) with pos|neg
    · exact ⟨U b,false,hU b,pos,fun _ => rfl⟩
    exact ⟨U b,true,hU b,neg,fun x => absurd x p⟩
  choose T s places direct normal using each
  exact ⟨T,s,places,direct,normal⟩

theorem forced (ok : N.Well) {T : B → Motion} {s : B → Bool}
    (direct : ∀ b, Oriented (T b) (s b)) {bit : J → Bool} {t : J → ℝ}
    (tr : N.Tracks T bit t) : bit = N.branch s := by
  funext j
  obtain ⟨w,x,y,z,h⟩ := Motion.unit_det
  let F := (N.port j).act (bit j) (t j)
  have e := direct (N.link j).parent (F w) (F x) (F y) (F z)
  dsimp only [F] at e
  rw [tr,tr,tr,tr,direct (N.link j).child,(N.port j).act_det (ok.ready j),h] at e
  unfold branch Port.flip
  unfold Port.flip at e
  cases hp : s (N.link j).parent <;> cases hc : s (N.link j).child <;>
    cases hb : bit j <;> cases hd : decide ((N.port j).u = (N.port j).d) <;>
    first | rfl | norm_num [hp,hc,hb,hd] at e

private theorem proper_root (U : Motion) (s : Bool) (h : Oriented U s) (p : I → V) :
    Proper (if s then -p else p) (fun i => U (p i)) := by
  let v := fun x : V => if s then -x else x
  have shape : SameShape 0 v U := by
    constructor
    · intro i j
      rw [← dist_eq_norm,← dist_eq_norm,U.dist_eq]
      cases s <;> simp [v]
    intro i j k
    rw [volumeAt,volumeAt,h]
    cases s <;> simp [v,det]
    ring
  obtain ⟨R,b,direct,eq⟩ := (sameShape_iff _ _ _).mp shape
  refine ⟨R,b,direct,fun i => ?_⟩
  have e := eq (p i)
  dsimp only [v] at e
  cases s <;> exact e

theorem normal_form (ok : N.Well) {q : I → V} (h : N.Fits q) :
    ∃ s t, N.Normal s ∧ Bounded t ∧ N.Closed (N.branch s) t ∧ Proper (N.pose s t) q := by
  obtain ⟨T,s,places,direct,normal⟩ := N.oriented_cover h
  obtain ⟨bit,t,ht,tr⟩ := N.register ok places
  rw [N.forced ok direct tr] at tr
  obtain ⟨closed,eq⟩ := N.transported ok places tr
  refine ⟨s,t,normal,ht,closed,?_⟩
  have m := proper_root _ _ (direct N.root) (N.world (N.branch s) t)
  rwa [show (fun i => T N.root (N.world (N.branch s) t i)) = q from funext eq] at m

def Possible (cs : List (Constraint I)) := ∃ q, N.Fits q ∧ Realizes cs q

theorem possible_iff (ok : N.Well) (cs : List (Constraint I)) :
    N.Possible cs ↔ ∃ s t, N.Normal s ∧ N.Accept cs s t := by
  constructor
  · rintro ⟨q,h,r⟩
    obtain ⟨s,t,n,b,c,m⟩ := N.normal_form ok h
    exact ⟨s,t,n,b,c,(Plane.proper_realizes m cs).mpr r⟩
  rintro ⟨s,t,_,a⟩
  exact ⟨_,N.sound a⟩

theorem planar_iff (ok : N.Well) (flat : ∀ b, N.Planar b) (cs : List (Constraint I)) :
    N.Possible cs ↔ ∃ t, N.Accept cs (fun _ => false) t := by
  rw [N.possible_iff ok]
  constructor
  · rintro ⟨s,t,n,h⟩
    rw [show s = fun _ => false from funext fun b => n b (flat b)] at h
    exact ⟨t,h⟩
  rintro ⟨t,h⟩
  exact ⟨_,t,fun _ _ => rfl,h⟩

assert_kernel_only oriented_cover
assert_kernel_only forced
assert_kernel_only normal_form
assert_kernel_only possible_iff
assert_kernel_only planar_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Net
