import TetraStereo.Combinatorics.UniversalMolSpatialPort
import TetraStereo.Combinatorics.UniversalPathGluing

/-! # One joint setting shared across every occurrence on every route

Only the selected transport links need a common directed bond. The
remaining overlaps can be arbitrary. A route goes from the root to the
local chart. Its transformations transport coordinates back to the root.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open Universal HexagonStrip Five Path

structure Link (I B : Type) where
  parent : B
  child : B
  first : I
  second : I

structure Net (I B J : Type) where
  chart : B → I → Point
  sites : B → List I
  root : B
  owner : I → B
  link : J → Link I B
  route : B → List J

namespace Net
variable {I B J : Type} (N : Net I B J)

def port (j : J) : Port :=
  let e := N.link j
  let fromPt := N.chart e.child e.first
  let toPt := N.chart e.parent e.first
  ⟨fromPt,toPt,N.chart e.child e.second - fromPt,N.chart e.parent e.second - toPt⟩

def Walk : B → List J → B → Prop
  | a,[],b => a = b
  | a,j::js,b => a = (N.link j).parent ∧ Walk (N.link j).child js b

def atSite (b : B) (i : I) := i ∈ N.sites b
noncomputable def point (b : B) (i : I) := xyz (N.chart b i)
def Fits (q : I → V) := Gluing.Local N.atSite N.point q

structure Well : Prop where
  owned : ∀ i, N.atSite (N.owner i) i
  shared : ∀ j, let e := N.link j
                N.atSite e.parent e.first ∧ N.atSite e.child e.first ∧
                N.atSite e.parent e.second ∧ N.atSite e.child e.second
  path : ∀ b, N.Walk N.root (N.route b) b
  ready : ∀ j, (N.port j).Ready

noncomputable def along (bit : J → Bool) (t : J → ℝ) (js : List J) (x : V) :=
  js.foldr (fun j z => (N.port j).act (bit j) (t j) z) x

noncomputable def place (bit : J → Bool) (t : J → ℝ) (b : B) (i : I) :=
  N.along bit t (N.route b) (N.point b i)

noncomputable def world (bit : J → Bool) (t : J → ℝ) (i : I) :=
  N.place bit t (N.owner i) i

def Closed (bit : J → Bool) (t : J → ℝ) :=
  ∀ b i, N.atSite b i → N.place bit t b i = N.world bit t i

theorem along_dist (bit : J → Bool) (t : J → ℝ) (js : List J) (x y : V) :
    ‖N.along bit t js x - N.along bit t js y‖^2 = ‖x-y‖^2 := by
  induction js with
  | nil => rfl
  | cons j js ih => simpa only [along,List.foldr_cons,Port.act_dist] using ih

theorem fits {bit : J → Bool} {t : J → ℝ} (closed : N.Closed bit t) :
    N.Fits (N.world bit t) := by
  intro b i k hi hk
  rw [← closed b i hi,← closed b k hk,place,place,along_dist]

def Bounded (t : J → ℝ) := ∀ j, t j ∈ Set.Ico (-1:ℝ) 1

def Tracks (T : B → Motion) (bit : J → Bool) (t : J → ℝ) :=
  ∀ j x, T (N.link j).parent ((N.port j).act (bit j) (t j) x) = T (N.link j).child x

theorem register (ok : N.Well) {q : I → V} {T : B → Motion}
    (h : Gluing.Places N.atSite N.point T q) :
    ∃ bit t, Bounded t ∧ N.Tracks T bit t := by
  have each (j : J) : ∃ t : ℝ, t ∈ Set.Ico (-1:ℝ) 1 ∧ ∃ bit : Bool, ∀ x,
      T (N.link j).parent ((N.port j).act bit t x) = T (N.link j).child x := by
    let e := N.link j
    let F := fun x => (T e.parent).symm (T e.child x)
    have iso (x y : V) : ‖F x - F y‖^2 = ‖x-y‖^2 := by
      rw [← dist_eq_norm,← dist_eq_norm]
      simp only [F,IsometryEquiv.dist_eq]
    have maps (i : I) (a : N.atSite e.parent i) (b : N.atSite e.child i) :
        F (N.point e.child i) = N.point e.parent i := by
      dsimp only [F]
      rw [h _ _ b,← h _ _ a,IsometryEquiv.symm_apply_apply]
    obtain ⟨pa,ca,pb,cb⟩ := ok.shared j
    have anchor : F (xyz (N.port j).u + xyz (N.port j).src) =
        xyz (N.port j).d + xyz (N.port j).dst := by
      simp only [port,xyz_sub,sub_add_cancel]
      exact maps e.second pb cb
    obtain ⟨t,ht,bit,eq⟩ := (N.port j).complete (ok.ready j) F iso
      (maps e.first pa ca) anchor
    refine ⟨t,ht,bit,fun x => ?_⟩
    rw [← eq x]
    exact (T e.parent).apply_symm_apply _
  choose t ht bit eq using each
  exact ⟨bit,t,ht,eq⟩

theorem follow {T : B → Motion} {bit : J → Bool} {t : J → ℝ}
    (h : N.Tracks T bit t) {a b : B} {js : List J} (path : N.Walk a js b) (x : V) :
    T a (N.along bit t js x) = T b x := by
  induction js generalizing a with
  | nil => rw [show a = b from path]; rfl
  | cons j js ih =>
    obtain ⟨rfl,tail⟩ := path
    rw [along,List.foldr_cons,h j]
    exact ih tail

theorem transported (ok : N.Well) {q : I → V} {T : B → Motion}
    (h : Gluing.Places N.atSite N.point T q) {bit : J → Bool} {t : J → ℝ}
    (tr : N.Tracks T bit t) :
    N.Closed bit t ∧ ∀ i, T N.root (N.world bit t i) = q i := by
  have every (b : B) (i : I) (a : N.atSite b i) : T N.root (N.place bit t b i) = q i :=
    (N.follow tr (ok.path b) _).trans (h _ _ a)
  have own (i : I) := every _ _ (ok.owned i)
  exact ⟨fun b i a => (T N.root).injective ((every b i a).trans (own i).symm),own⟩

theorem recover (ok : N.Well) {q : I → V} (h : N.Fits q) :
    ∃ bit t, Bounded t ∧ N.Closed bit t ∧ ∃ U : Motion, ∀ i, U (N.world bit t i) = q i := by
  obtain ⟨T,places⟩ := Gluing.local_iff.mp h
  obtain ⟨bit,t,ht,tr⟩ := N.register ok places
  obtain ⟨closed,eq⟩ := N.transported ok places tr
  exact ⟨bit,t,ht,closed,T N.root,eq⟩

assert_kernel_only fits
assert_kernel_only register
assert_kernel_only follow
assert_kernel_only transported
assert_kernel_only recover
end Net
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
