import TetraStereo.Combinatorics.Faithful

/-! Realize all finite relations of a rational linear language together,
including sums and images. The inputs are on raw, possibly non-strict
ranks. Theorems below produce actual equality and inclusion of subspaces. -/
namespace Graviterra.RankForcing
noncomputable section
open Filter RationalPoints
variable {U : ℕ → Type} {J : Type} {C W : Type*} [Lattice C] [OrderTop C]
    [AddCommGroup W] [Module ℚ W] {m n : ℕ}
    {K : Cylinders C (Values J W)} {L : Language U K}

structure Operators (L : Language U K) where
  bot : ∀ n, U n
  botOk : ∀ n, L.raw (bot n) = ⊥
  add : ∀ {n}, U n → U n → U n
  addOk : ∀ {n} (A B : U n), L.raw (add A B) = L.raw A ⊔ L.raw B
  img : ∀ {n m}, (Fin m → Fin n → ℚ) → U n → U m
  imgOk : ∀ {n m} t (A : U n), L.raw (img (m := m) t A) = (L.raw A).map (mat W t)

structure Rule (L : Language U K) where
  a : ℕ
  b : ℕ
  pre : (Fin a → W) → Prop
  post : (Fin a → W) → (Fin b → W) → Prop
  proj : ∀ x, pre x ↔ ∃ y, post x y
  test : (Fin a → Vars J) → C
  relation : (Fin a → Vars J) → (Fin b → Vars J) → C
  testOK : ∀ x w, w ∈ K.sub (test x) ↔ pre (ev w ∘ x)
  relOK : ∀ x y w, w ∈ K.sub (relation x y) ↔ post (ev w ∘ x) (ev w ∘ y)

namespace Operators
variable (O : Operators L)
def sumRule (A B : U n) : Rule L where
  a := n
  b := n
  pre x := x ∈ L.raw A ⊔ L.raw B
  post x y := y ∈ L.raw A ∧ x-y ∈ L.raw B
  proj := by
    intro x
    constructor
    · intro h0; obtain ⟨y,h,z,k,rfl⟩ := Submodule.mem_sup.mp h0
      exact ⟨y,h,by simpa using k⟩
    · rintro ⟨y,h,k⟩
      exact Submodule.mem_sup.mpr ⟨y,h,x-y,k,add_sub_cancel _ _⟩
  test := L.cyl (O.add A B)
  relation x y := L.cyl A y ⊓ L.cyl B (x-y)
  testOK := by intros; rw [L.mem,O.addOk]
  relOK := by
    intro x y w
    rw [K.inf,Submodule.mem_inf,L.mem,L.mem]
    rw [show ev w ∘ (x-y) = ev w ∘ x - ev w ∘ y by ext; simp]

def imageRule (A : U n) (t : Fin m → Fin n → ℚ) : Rule L where
  a := m
  b := n
  pre x := x ∈ (L.raw A).map (mat W t)
  post x y := y ∈ L.raw A ∧ mat W t y = x
  proj := fun _ => Submodule.mem_map
  test := L.cyl (O.img t A)
  relation x y := L.cyl A y ⊓ L.cyl (O.bot m) (mat (Vars J) t y - x)
  testOK := by intros; rw [L.mem,O.imgOk]
  relOK := by
    intro x y w
    rw [K.inf,Submodule.mem_inf,L.mem,L.mem,O.botOk,Submodule.mem_bot,
        show ev w ∘ (mat (Vars J) t y - x) = ev w ∘ mat (Vars J) t y - ev w ∘ x
          by ext; simp, natural, sub_eq_zero]

abbrev Kinds (U : ℕ → Type) :=
  (Σ n, U n × U n) ⊕ (Σ n, Σ m, U n × (Fin m → Fin n → ℚ))

def kind : Kinds U → Rule L
  | .inl ⟨_,A,B⟩ => O.sumRule A B
  | .inr ⟨_,_,A,t⟩ => O.imageRule A t

abbrev Codes := (Σ i, Fin (O.kind i).a → Vars J) ↪ J

def requests (f : O.Codes) : Requests (Kinds U) J K where
  a i := (O.kind i).a
  b i := (O.kind i).b
  pre i := (O.kind i).pre
  post i := (O.kind i).post
  proj i := (O.kind i).proj
  test i := (O.kind i).test
  relation i := (O.kind i).relation
  testOK i := (O.kind i).testOK
  relOK i := (O.kind i).relOK
  code := f

variable (f : O.Codes)

def points := L.model (O.requests f)

theorem sums (A B : U n) :
    (O.points f).realize (L.raw (O.add A B)) =
      (O.points f).realize (L.raw A) ⊔ (O.points f).realize (L.raw B) := by
  rw [O.addOk]
  apply Points.sup
  intro x hx
  obtain ⟨y,hy⟩ := (O.requests f).witnesses L.start (.inl ⟨n,A,B⟩) x hx
  change Fin n → Vars J at y
  refine ⟨y,hy.mono fun w h => ⟨h.1,?_⟩⟩
  rw [show (O.points f).ev w ∘ (x-y) = (O.points f).ev w ∘ x - (O.points f).ev w ∘ y
       by ext; simp]
  exact h.2

theorem images (A : U n) (t : Fin m → Fin n → ℚ) :
    (O.points f).realize (L.raw (O.img t A)) =
      ((O.points f).realize (L.raw A)).map (mat (O.points f).Space t) := by
  rw [O.imgOk]
  apply Points.image
  intro x hx
  exact (O.requests f).witnesses L.start (.inr ⟨n,m,A,t⟩) x hx

theorem inclusion (A B : U n) :
    (O.points f).realize (L.raw A) ≤ (O.points f).realize (L.raw B) ↔
      L.rank A - L.rank (L.meet A B) = 0 := L.reflects _ _ _

end Operators


#print axioms Operators.inclusion
#print axioms Operators.images
#print axioms Operators.sums
end
end Graviterra.RankForcing
