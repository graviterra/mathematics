import TetraStereo.Combinatorics.GeoFaceChart

/-!
# Local restrictions on a nine-label face with a double center

Only the three lines through the center and the coordinate sums of the
nine labels are used. The populations on the six directed edge sites
are at most two. If all corners together contribute one label, the two
edges at the marked corner have just three possible joint profiles.
-/
namespace Zakharov.Small
open Face Finset

def Coord (x y u v c : ℕ) : Prop := 3 ∣ 2*x+y+2*u+v+c

structure Good (F : Facet) : Prop where
  cap : F.mass ≤ 9
  l1 : F.BA + F.CA + F.O ≤ 4
  l2 : F.AB + F.CB + F.O ≤ 4
  l3 : F.AC + F.BC + F.O ≤ 4
  total : F.mass = 9 → Coord F.AB F.BA F.AC F.CA F.O ∧ Coord F.BA F.AB F.BC F.CB F.O

def Pair (x y u v r s : ℕ) :=
  (x=0 ∧ y=0 ∧ u=1 ∧ v=2 ∧ r=1 ∧ s=2) ∨
  (x=1 ∧ y=2 ∧ u=0 ∧ v=0 ∧ r=2 ∧ s=1) ∨
  (x=2 ∧ y=1 ∧ u=2 ∧ v=1 ∧ r=0 ∧ s=0)

set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 5000 in
private theorem patterns (x y u v r s : ℕ)
    (hy : y+v ≤ 2) (hx : x+s ≤ 2) (hu : u+r ≤ 2)
    (h1 : Coord x y u v 2) (h2 : Coord y x r s 2) :
    (x+y+u+v+r+s = 6 → Pair x y u v r s) ∧
    (x+y+u+v+r+s = 5 → 1 ≤ u+v ∧ u+v ≤ 2) := by
  have cert : ∀ a b c d e f : Fin 3,
      b.val+d.val ≤ 2 → a.val+f.val ≤ 2 → c.val+e.val ≤ 2 →
      3 ∣ 2*a.val+b.val+2*c.val+d.val+2 →
      3 ∣ 2*b.val+a.val+2*e.val+f.val+2 →
      (a.val+b.val+c.val+d.val+e.val+f.val = 6 →
        ((a.val=0 ∧ b.val=0 ∧ c.val=1 ∧ d.val=2 ∧ e.val=1 ∧ f.val=2) ∨
         (a.val=1 ∧ b.val=2 ∧ c.val=0 ∧ d.val=0 ∧ e.val=2 ∧ f.val=1) ∨
         (a.val=2 ∧ b.val=1 ∧ c.val=2 ∧ d.val=1 ∧ e.val=0 ∧ f.val=0))) ∧
      (a.val+b.val+c.val+d.val+e.val+f.val = 5 → 1 ≤ c.val+d.val ∧ c.val+d.val ≤ 2) := by
    set_option maxHeartbeats 1200000 in decide +kernel
  exact cert ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨u,by omega⟩ ⟨v,by omega⟩
    ⟨r,by omega⟩ ⟨s,by omega⟩ hy hx hu h1 h2

theorem Good.edge {F : Facet} (h : Good F) (m : F.mass = 9) (c : F.O = 2) :
    (F.A+F.B+F.C=1 → Pair F.AB F.BA F.AC F.CA F.BC F.CB) ∧
    (F.A+F.B+F.C=2 → 1 ≤ F.AC+F.CA ∧ F.AC+F.CA ≤ 2) := by
  obtain ⟨ha,hb⟩ := h.total m
  rw [c] at ha hb
  have := h.l1
  have := h.l2
  have := h.l3
  have p := patterns _ _ _ _ _ _ (by omega) (by omega) (by omega) ha hb
  unfold Facet.mass at m
  exact ⟨fun _ => p.1 (by omega),fun _ => p.2 (by omega)⟩

theorem Good.linear {F : Facet} (h : Good F) : F.mass + 2*F.O ≤ 12 + (F.A+F.B+F.C) := by
  have := h.l1
  have := h.l2
  have := h.l3
  unfold Facet.mass
  omega

assert_kernel_only Good.edge
assert_kernel_only Good.linear
end Zakharov.Small
