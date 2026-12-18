import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-! Four complementary frames detect every vector of one support.
    The partition works on an arbitrary prescribed basis, not just on
    vectors chosen after taking quotients. -/
namespace Graviterra.FrameCover
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
local notation "Space" => Submodule ℚ V

private theorem separate {A B : Space} (h : Disjoint A B) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (hs : u - v ∈ B) : u = v :=
  sub_eq_zero.mp (Submodule.disjoint_def.mp h _ (A.sub_mem hu hv) hs)

private theorem strip {A B C : Space} (h : Disjoint A (B ⊔ C))
    {g : V} (hg : g ∈ C) (ht : g ∈ (B ⊔ A : Space)) : g ∈ B := by
  obtain ⟨b,hb,a,ha,eq⟩ := Submodule.mem_sup.mp ht
  have z : a = 0 := by
    apply Submodule.disjoint_def.mp h _ ha
    exact Submodule.mem_sup.mpr ⟨-b,B.neg_mem hb,g,hg,by rw [← eq]; abel⟩
  rw [← eq,z,add_zero]
  exact hb

/-- For x,y,z a binary basis put d=x+y, e=x+z, f=y+z, g=x+y+z.
The four frames in this order have labels xyz, dzx, eyx, fxy. -/
def frames (X Y Z D E F : Space) : Fin 4 → Space
  | 0 => (X ⊔ Y) ⊔ Z
  | 1 => (D ⊔ Z) ⊔ X
  | 2 => (E ⊔ Y) ⊔ X
  | 3 => (F ⊔ X) ⊔ Y

structure Outside (X Y Z D E F G : Space) : Prop where
  xd : Disjoint X ((D ⊔ Z) ⊔ G)
  xe : Disjoint X ((E ⊔ Y) ⊔ G)
  yf : Disjoint Y ((F ⊔ X) ⊔ G)
  zd : Disjoint Z ((X ⊔ Y) ⊔ D)
  ye : Disjoint Y ((X ⊔ Z) ⊔ E)
  xf : Disjoint X ((Y ⊔ Z) ⊔ F)
  gout : Disjoint G ((D ⊔ E) ⊔ F)

theorem cover {X Y Z D E F G : Space} (h : Outside X Y Z D E F G)
    {g : V} (hg : g ∈ G) (all : ∀ i, g ∈ frames X Y Z D E F i) : g = 0 := by
  obtain ⟨xy,hxy,z,mz,heq⟩ := Submodule.mem_sup.mp
    (show g ∈ (X ⊔ Y) ⊔ Z from all 0)
  obtain ⟨x,mx,y,my,hxy'⟩ := Submodule.mem_sup.mp hxy
  obtain ⟨d,md,z',mz',hdz⟩ := Submodule.mem_sup.mp (strip h.xd hg (all 1))
  obtain ⟨e,me,y',my',hey⟩ := Submodule.mem_sup.mp (strip h.xe hg (all 2))
  obtain ⟨f,mf,x',mx',hfx⟩ := Submodule.mem_sup.mp (strip h.yf hg (all 3))
  have zz : z' = z := by
    apply separate h.zd mz' mz
    refine Submodule.mem_sup.mpr ⟨xy,hxy,-d,D.neg_mem md,?_⟩
    have eq : z' = g - d := by rw [←hdz]; abel
    rw [eq,←heq]
    abel
  have yy : y' = y := by
    apply separate h.ye my' my
    refine Submodule.mem_sup.mpr ⟨x+z,Submodule.mem_sup.mpr ⟨x,mx,z,mz,rfl⟩,-e,E.neg_mem me,?_⟩
    have eq : y' = g - e := by rw [←hey]; abel
    rw [eq,←heq,←hxy']
    abel
  have xx : x' = x := by
    apply separate h.xf mx' mx
    refine Submodule.mem_sup.mpr ⟨y+z,Submodule.mem_sup.mpr ⟨y,my,z,mz,rfl⟩,-f,F.neg_mem mf,?_⟩
    have eq : x' = g - f := by rw [←hfx]; abel
    rw [eq,←heq,←hxy']
    abel
  have sum : d + e + f = g + g := by
    have d' : d = g - z := by rw [← hdz,zz]; abel
    have e' : e = g - y := by rw [← hey,yy]; abel
    have f' : f = g - x := by rw [← hfx,xx]; abel
    rw [d',e',f',←heq,←hxy']
    abel
  have eq : (2:ℚ) • g = 0 := by
    rw [two_smul]
    exact Submodule.disjoint_def.mp h.gout _ (G.add_mem hg hg)
      (Submodule.mem_sup.mpr ⟨d+e,Submodule.mem_sup.mpr ⟨d,md,e,me,rfl⟩,f,mf,sum⟩)
  exact (smul_eq_zero.mp eq).resolve_left (by decide)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Replace each vector of an independent family by one of its
    summands, preserving linear independence of the entire family. -/
theorem select (f : ι → κ → V) (hi : LinearIndependent ℚ (fun i => ∑ j, f i j)) :
    ∃ u : ι → κ, LinearIndependent ℚ (fun i => f i (u i)) := by
  classical
  by_cases em : Nonempty κ
  · let v (s : Finset ι) (u : ι → κ) (i : ι) := if i ∈ s then f i (u i) else ∑ j, f i j
    have go (s : Finset ι) : ∃ u, LinearIndependent ℚ (v s u) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => Classical.choice em,by simpa [v] using hi⟩
      | @insert a s ha ih =>
        obtain ⟨u,hu⟩ := ih
        let t := {i : ι | i ≠ a}
        have hat : a ∉ t := by simp [t]
        have all : insert a t = Set.univ := by ext i; simp [t,Classical.em]
        have ind := hu.linearIndepOn
        rw [← all,linearIndepOn_insert hat] at ind
        let U := Submodule.span ℚ (v s u '' t)
        obtain ⟨j,hj⟩ : ∃ j, f a j ∉ U := by
          by_contra! no
          apply ind.2
          simp only [v,if_neg ha]
          exact Submodule.sum_mem U (fun i _ => no i)
        let w := Function.update u a j
        have same : Set.EqOn (v s u) (v (insert a s) w) t := by
          intro i hi'
          have ne : i ≠ a := hi'
          simp [v,ne,w]
        refine ⟨w,linearIndepOn_univ.mp ?_⟩
        rw [← all,linearIndepOn_insert hat]
        refine ⟨ind.1.congr same,?_⟩
        rw [← same.image_eq]
        simpa [v,w,U] using hj
    obtain ⟨u,hu⟩ := go Finset.univ
    exact ⟨u,by simpa [v] using hu⟩
  · haveI : IsEmpty κ := not_nonempty_iff.mp em
    haveI : IsEmpty ι := ⟨fun i => hi.ne_zero i (by simp)⟩
    exact ⟨isEmptyElim,by simp⟩

/-- A prescribed independent list can be partitioned between the four
quotients so that each part projects independently to its assigned one. -/
theorem pivots {X Y Z D E F G : Space} (h : Outside X Y Z D E F G)
    (v : ι → G) (hv : LinearIndependent ℚ v) :
    ∃ u : ι → Fin 4, ∀ j : Fin 4,
      LinearIndepOn ℚ (fun i => (frames X Y Z D E F j).mkQ (v i : V)) {i | u i = j} := by
  let H := frames X Y Z D E F
  let L : G →ₗ[ℚ] (∀ j, V ⧸ H j) := LinearMap.pi fun j => (H j).mkQ.comp G.subtype
  have hin : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    apply cover h g.property
    intro j
    have eq : (H j).mkQ (g : V) = 0 := congrFun hg j
    exact (Submodule.Quotient.mk_eq_zero _).mp eq
  let f (i : ι) (j : Fin 4) : ∀ k, V ⧸ H k := Pi.single j (L (v i) j)
  have add : (fun i => ∑ j, f i j) = L ∘ v := by
    funext i
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp [f]
    · intro a _ ha
      exact Pi.single_eq_of_ne (Ne.symm ha) _
    · simp
  obtain ⟨u,hu⟩ := select f (by rw [add]; exact hv.map' L hin)
  refine ⟨u,?_⟩
  intro j
  let ins : (V ⧸ H j) →ₗ[ℚ] (∀ k, V ⧸ H k) := LinearMap.single ℚ (fun k => V ⧸ H k) j
  let t := {i | u i = j}
  have hs : LinearIndepOn ℚ (fun i => ins (L (v i) j)) t := by
    apply (hu.linearIndepOn.mono (Set.subset_univ t)).congr
    intro i hi
    change u i = j at hi
    change f i (u i) = _
    rw [hi]
    rfl
  have sub : LinearIndependent ℚ (fun i : t => L (v i.val) j) :=
    LinearIndependent.of_comp ins hs
  exact sub

#print axioms cover
#print axioms select
#print axioms pivots
end
end Graviterra.FrameCover
