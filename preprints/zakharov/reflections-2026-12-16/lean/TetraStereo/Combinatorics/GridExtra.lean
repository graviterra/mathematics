import TetraStereo.Combinatorics.GridTree

/-! The two possible additional band positions lie one unit beyond a side
of the interior triangle. Each band index is -1, 0, or 1. -/
namespace Zakharov.Slice.Spatial.Grid
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

theorem extra {x y u v s t k : ℤ} (ho : HollowImage b)
    (hw : Wall b (x,y,0)) (hp : Wall b (u,v,0)) (hq : Wall b (s,t,k))
    (X : u+s = 2*x) (Y : v+t = 2*y) : -1 ≤ k ∧ k ≤ 1 := by
  obtain ⟨α,pos,A⟩ := hp.1
  obtain ⟨β,pβ,B⟩ := hq.1
  obtain ⟨l,h⟩ := mix_bounds hw (p:=(u,v,0)) (q:=(s,t,k)) (r:=(s,t,k))
    (a:=1) (c:=1) (d:=0) ⟨by decide,by decide,le_rfl,by dsimp;omega,by dsimp;omega⟩ A B B
  have a := hp.strict ho A pos
  have b' := hq.strict ho B pβ
  norm_num at a b' l h
  have l' : (-2:ℝ) < k := by linarith only [l,a.2,b'.2]
  have h' : (k:ℝ) < 2 := by linarith only [h,a.1,b'.1]
  have aa : -2 < k := by exact_mod_cast l'
  have bb : k < 2 := by exact_mod_cast h'
  omega

def BaseWalls (b : Fin 3 → Row (Fin m)) :=
  Wall b (0,0,0) ∧ Wall b (1,0,0) ∧ Wall b (0,1,0)

def Normal (s e : List (ℤ × ℤ)) :=
  ∀ {n : ℕ} (b : Fin 3 → Row (Fin n)), Full b → HollowImage b →
    (∀ i, (b 0 i,b 1 i) ∈ s) → BaseWalls b →
    (∀ p ∈ e, Interior b p.1 p.2) → solved b

theorem normalize {s e : List (ℤ × ℤ)} (test : Normal s e)
    (hf : Full b) (ho : HollowImage b) (inside : ∀ i, (b 0 i,b 1 i) ∈ s)
    (A : Interior b 0 0) (B : Interior b 1 0) (C : Interior b 0 1)
    (ext : ∀ p ∈ e, Interior b p.1 p.2) : solved b := by
  obtain ⟨a,ha⟩ := wall_at ho A
  obtain ⟨u,hu⟩ := wall_at ho B
  obtain ⟨v,hv⟩ := wall_at ho C
  let M := adjust (u-a) (v-a) (-a)
  have ok : M.ok := adjust_ok _ _ _
  refine M.pull ok (test _ (M.full ok hf) (M.hollow ok ho) (fun i => ?_) ⟨?_,?_,?_⟩ ?_)
  · unfold M
    rw [xy]
    exact inside i
  · simpa [M] using ha.shear (u-a) (v-a) (-a)
  · simpa [M] using hu.shear (u-a) (v-a) (-a)
  · simpa [M] using hv.shear (u-a) (v-a) (-a)
  · intro p h
    obtain ⟨θ,pos,col⟩ := ext p h
    exact ⟨θ,pos,(column_adjust _ _ _).mpr col⟩

theorem Wall.list {W : List ℕ} {n : ℕ} (w : Wall b (decode n)) (rest : Walls b W) :
    Walls b (n::W) := by
  intro i h
  rcases List.mem_cons.mp h with rfl|h
  · exact w
  · exact rest _ h

theorem BaseWalls.list {W : List ℕ} (a : BaseWalls b) (ws : Walls b W) :
    Walls b (334::434::344::W) :=
  Wall.list a.1 (Wall.list a.2.1 (Wall.list a.2.2 ws))

theorem empty : Walls b [] := by simp [Walls]

assert_kernel_only extra
assert_kernel_only normalize
end Zakharov.Slice.Spatial.Grid
