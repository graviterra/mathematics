import TetraStereo.Gaussian.HatEnd
import TetraStereo.Gaussian.HatLabel

/-!
# Graviterra — the pairing on independent arithmetic samples

Evaluate a stage pairing on two independently chosen samples. Matrices
with negligible row entropy and matrices with negligible column entropy
generate the subgroup discarded from the target. This makes the pairing
well defined on both function quotients. The rectangular difference
criterion will recover the annihilator of every arithmetic label.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative.Grid

open Set Function Hat

variable {S T : Hat.System} {G : ℕ → Type} [∀ n, AddCommGroup (G n)]

abbrev Matrix (S T : Hat.System) (G : ℕ → Type) :=
  (n : ℕ) → Ω S n → Ω T n → G n

def flip (m : Matrix S T G) : Matrix T S G := fun n y x => m n x y

def small (S T : Hat.System) (G : ℕ → Type) [∀ n, AddCommGroup (G n)] :
    AddSubgroup (Matrix S T G) where
  carrier := {m | ∃ a c : Matrix S T G, Tiny S a ∧ Tiny T (flip c) ∧ a + c = m}
  zero_mem' := ⟨0,0,tiny_const S (fun _ => 0),tiny_const T (fun _ => 0),add_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a,c,ha,hc,rfl⟩ ⟨d,e,hd,he,rfl⟩
    refine ⟨a+d,c+e,ha.pair hd ?_,hc.pair he ?_,add_add_add_comm ..⟩
    · exact fun _ _ _ h k => congrArg₂ (· + ·) h k
    exact fun _ _ _ h k => congrArg₂ (· + ·) h k
  neg_mem' := by
    rintro _ ⟨a,c,ha,hc,rfl⟩
    exact ⟨-a,-c,ha.pair ha (fun _ _ _ h _ => congrArg Neg.neg h),
      hc.pair hc (fun _ _ _ h _ => congrArg Neg.neg h),(neg_add a c).symm⟩

abbrev Target (S T : Hat.System) (G : ℕ → Type) [∀ n, AddCommGroup (G n)] :=
  Matrix S T G ⧸ small S T G

abbrev Biform (S T : Hat.System) (G : ℕ → Type) [∀ n, AddCommGroup (G n)] :=
  (n : ℕ) → S.V n →+ T.V n →+ G n

variable (b : Biform S T G)

def raw (f : Raw S) : Raw T →+ Matrix S T G where
  toFun g n x y := b n (f n x) (g n y)
  map_zero' := by ext n x y; exact map_zero _
  map_add' g h := by ext n x y; exact map_add _ _ _

abbrev quotient (S T : Hat.System) (G : ℕ → Type) [∀ n, AddCommGroup (G n)] :=
  QuotientAddGroup.mk' (small S T G)

def right (f : Raw S) : Space T →+ Target S T G :=
  QuotientAddGroup.lift (noise T) ((quotient S T G).comp (raw b f)) (by
    intro g hg
    change quotient S T G (raw b f g) = 0
    refine (QuotientAddGroup.eq_zero_iff _).mpr
      ⟨0,_,tiny_const S (fun _ => 0),?_,zero_add _⟩
    apply Tiny.observe hg
    exact fun n _ _ h => funext fun x => congrArg (b n (f n x)) h)

def rows : Raw S →+ Space T →+ Target S T G where
  toFun := right b
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨g,rfl⟩ := onto T y
    have h : raw b 0 g = 0 := by
      funext n x z
      change b n 0 (g n z) = 0
      rw [map_zero]; rfl
    exact (congrArg (quotient S T G) h).trans (map_zero _)
  map_add' f h := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨g,rfl⟩ := onto T y
    have e : raw b (f+h) g = raw b f g + raw b h g := by
      funext n x z
      change b n (f n x + h n x) (g n z) = _
      rw [map_add]; rfl
    exact (congrArg (quotient S T G) e).trans (map_add _ _ _)

def lift : Space S →+ Space T →+ Target S T G :=
  QuotientAddGroup.lift (noise S) (rows b) (by
    intro f hf
    apply AddMonoidHom.ext
    intro y
    obtain ⟨g,rfl⟩ := onto T y
    change quotient S T G (raw b f g) = 0
    refine (QuotientAddGroup.eq_zero_iff _).mpr
      ⟨_,0,?_,tiny_const T (fun _ => 0),add_zero _⟩
    apply Tiny.observe hf
    exact fun n _ _ h => funext fun y => congrArg (fun x => b n x (g n y)) h)

theorem realize_apply (f : Raw S) (g : Raw T) :
    lift b (realize S f) (realize T g) = quotient S T G (raw b f g) := rfl

theorem lifted_adjoint (X : Operators S) (Y : Operators T)
    (h : ∀ n u w, b n (X n u) w = b n u (Y n w)) (x : Space S) (y : Space T) :
    lift b (liftEnd S X x) y = lift b x (liftEnd T Y y) := by
  obtain ⟨f,rfl⟩ := onto S x
  obtain ⟨g,rfl⟩ := onto T y
  rw [liftEnd_apply,liftEnd_apply,realize_apply,realize_apply]
  exact congrArg (quotient S T G) (funext fun n => funext fun _ => funext fun _ => h n _ _)

theorem follow {A B : ℕ → Type} {a : (n : ℕ) → Ω S n → A n} {d : (n : ℕ) → Ω S n → B n}
    (ha : Tiny S a) (h : ∀ n x y, a n x = a n y → d n x = d n y) : Tiny S d :=
  ha.pair ha fun n x y e _ => h n x y e

theorem rectangle (a c : Matrix S T G) (n : ℕ) {x x' : Ω S n} {y y' : Ω T n}
    (h : a n x = a n x') (k : flip c n y = flip c n y') :
    (a+c) n x y - (a+c) n x' y = (a+c) n x y' - (a+c) n x' y' := by
  simp only [Pi.add_apply,h]
  rw [show c n x y = c n x y' from congrFun k x,show c n x' y = c n x' y' from congrFun k x',
    add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]

#print axioms realize_apply
#print axioms lifted_adjoint
#print axioms follow
#print axioms rectangle

end Graviterra.ScalarIteration.Negative.Grid
end
