import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-!
# Lattice simplices in homogeneous integer coordinates

The vertices are D e_i. The ambient lattice consists of the integer vectors whose
residue modulo D lies in H. The coordinate sum on that lattice is a multiple of D.
The degree-one slice is the affine lattice of the simplex.
-/
namespace EmptySimplex

variable {n a p D : ℕ}

structure Simplex (n : ℕ) where
  D : ℕ
  pos : 0 < D
  H : AddSubgroup (Fin n → ZMod D)
  degree : ∀ c ∈ H, ∑ i, c i = 0

instance (S : Simplex n) : NeZero S.D := ⟨S.pos.ne'⟩

/-- Nonnegative integer coordinates on the slice of degree j. -/
def Point (S : Simplex n) (j : ℕ) (x : Fin n → ℕ) : Prop :=
  (∑ i, x i) = j * S.D ∧ (fun i ↦ (x i : ZMod S.D)) ∈ S.H

/-- Exactly a sum of j vertices, with repetitions. -/
def VertexSum (S : Simplex n) (j : ℕ) (x : Fin n → ℕ) : Prop :=
  ∃ w : Fin n → ℕ, (∑ i, w i) = j ∧ ∀ i, x i = S.D * w i

/-- The integer-point condition includes the boundary of each dilation. -/
def Clear (S : Simplex n) (a : ℕ) : Prop :=
  ∀ j < a, ∀ x, Point S j x → VertexSum S j x

/-- The quotient contains two independent elements of order p for prime p. -/
def Plane (S : Simplex n) (p : ℕ) : Prop :=
  ∃ f : ZMod p × ZMod p →+ (Fin n → ZMod S.D),
    Function.Injective f ∧ ∀ z, f z ∈ S.H

def High {n D : ℕ} (H : AddSubgroup (Fin n → ZMod D)) (a : ℕ) : Prop :=
  ∀ c ∈ H, c ≠ 0 → a * D ≤ ∑ i, (c i).val

theorem vertexSum_point {S : Simplex n} {j : ℕ} {x : Fin n → ℕ} (h : VertexSum S j x) :
    Point S j x := by
  obtain ⟨w, hw, hx⟩ := h
  constructor
  · simp_rw [hx]
    rw [← Finset.mul_sum, hw, Nat.mul_comm]
  · have he : (fun i ↦ (x i : ZMod S.D)) = 0 := by
      funext i
      exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨w i, hx i⟩
    rw [he]
    exact S.H.zero_mem

theorem height_integral [NeZero D] {c : Fin n → ZMod D} (hs : ∑ i, c i = 0) :
    D ∣ ∑ i, (c i).val := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa using hs

theorem clear_iff (S : Simplex n) (a : ℕ) : Clear S a ↔ High S.H a := by
  constructor
  · intro h c hc hn
    by_contra! bad
    obtain ⟨j,hj⟩ := height_integral (S.degree c hc)
    rw [hj, Nat.mul_comm S.D] at bad
    have hja := Nat.lt_of_mul_lt_mul_right bad
    have pt : Point S j (fun i ↦ (c i).val) := by
      refine ⟨hj.trans (Nat.mul_comm _ _), ?_⟩
      simpa using hc
    obtain ⟨w, _, hw⟩ := h j hja _ pt
    apply hn
    funext i
    simpa using (ZMod.natCast_eq_zero_iff (c i).val S.D).mpr ⟨w i, hw i⟩
  · intro h j hj x hx
    let c : Fin n → ZMod S.D := fun i ↦ x i
    have hz : c = 0 := by
      by_contra hn
      have le := h c hx.2 hn
      have small : (∑ i, (c i).val) ≤ ∑ i, x i :=
        Finset.sum_le_sum fun i _ ↦ by
          simp only [c, ZMod.val_natCast]
          exact Nat.mod_le _ _
      have := lt_of_le_of_lt (le.trans small)
        (hx.1.trans_lt (Nat.mul_lt_mul_of_pos_right hj S.pos))
      exact (lt_irrefl _ this)
    have hd (i) : S.D ∣ x i :=
      (ZMod.natCast_eq_zero_iff _ _).mp (congrFun hz i)
    choose w hw using hd
    refine ⟨w, ?_, hw⟩
    apply Nat.eq_of_mul_eq_mul_left S.pos
    rw [Finset.mul_sum, ← Nat.mul_comm j, ← hx.1]
    exact Finset.sum_congr rfl fun i _ ↦ (hw i).symm

assert_kernel_only clear_iff
assert_kernel_only vertexSum_point


/-- Change denominator from D to p on a residue killed by p. -/
def scaled (p : ℕ) (x : ZMod D) : ZMod p := ↑(p * x.val / D)

theorem scaled_val [NeZero D] [NeZero p] {x : ZMod D} (h : p • x = 0) :
    D * (scaled p x).val = p * x.val := by
  have hd : D ∣ p * x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, h]
  have hlt : p * x.val / D < p :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos D)).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (NeZero.pos p))
  rw [scaled, ZMod.val_cast_of_lt hlt, Nat.mul_div_cancel' hd]

theorem scaled_add [NeZero D] [NeZero p] {x y : ZMod D}
    (hx : p • x = 0) (hy : p • y = 0) :
    scaled p (x + y) = scaled p x + scaled p y := by
  apply ZMod.val_injective
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos D)
  rw [scaled_val (by rw [smul_add, hx, hy, add_zero]), ZMod.val_add, ZMod.val_add,
      ← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left, Nat.mul_add, Nat.mul_add,
      scaled_val hx, scaled_val hy, Nat.mul_comm p D]

variable {A : Type*} [AddCommGroup A]

def descend [NeZero D] [NeZero p] (f : A →+ (Fin n → ZMod D)) (hp : ∀ x : A, p • x = 0) :
    A →+ (Fin n → ZMod p) where
  toFun x i := scaled p (f x i)
  map_zero' := by ext; simp [scaled]
  map_add' x y := by
    have hk (z : A) (i : Fin n) : p • f z i = 0 := by
      have hh := congrArg f (hp z)
      rw [map_nsmul, map_zero] at hh
      exact congrFun hh i
    funext i
    simp only [map_add, Pi.add_apply]
    exact scaled_add (hk x i) (hk y i)

theorem descend_sum [NeZero D] [NeZero p] (f : A →+ (Fin n → ZMod D))
    (hp : ∀ x : A, p • x = 0) (z : A) :
    D * (∑ i, (descend f hp z i).val) = p * (∑ i, (f z i).val) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh := congrArg f (hp z)
  rw [map_nsmul, map_zero] at hh
  exact scaled_val (congrFun hh i)

theorem descend_high [NeZero p] {S : Simplex n} (h : Clear S a)
    (f : A →+ (Fin n → ZMod S.D)) (hp : ∀ x : A, p • x = 0)
    (hf : Function.Injective f) (hm : ∀ x, f x ∈ S.H) {z : A} (hz : z ≠ 0) :
    a*p ≤ ∑ i, (descend f hp z i).val := by
  have hne : f z ≠ 0 := fun hzero ↦ hz (hf (hzero.trans (map_zero f).symm))
  have hgt := (clear_iff _ _).mp h (f z) (hm z) hne
  apply Nat.le_of_mul_le_mul_left _ S.pos
  rw [descend_sum]
  exact (show S.D*(a*p)=p*(a*S.D) by ring).trans_le (Nat.mul_le_mul_left p hgt)

theorem descend_degree [NeZero p] {S : Simplex n}
    (f : A →+ (Fin n → ZMod S.D)) (hp : ∀ x : A, p • x = 0)
    (hm : ∀ x, f x ∈ S.H) (z : A) : ∑ i, descend f hp z i = 0 := by
  have hd := height_integral (S.degree _ (hm z))
  obtain ⟨k, hk⟩ := hd
  have he : (∑ i, (descend f hp z i).val) = p*k := by
    apply Nat.eq_of_mul_eq_mul_left S.pos
    rw [descend_sum, hk]; ring
  simpa using (ZMod.natCast_eq_zero_iff _ p).mpr (show p ∣ ∑ i, (descend f hp z i).val from ⟨k, he⟩)

/-- The columns of the two chosen generators. -/
def Code (p n a : ℕ) : Prop :=
  ∃ G : Fin n → ZMod p × ZMod p,
    (∀ x y : ZMod p, x ≠ 0 ∨ y ≠ 0 → a*p ≤ ∑ i, (x*(G i).1 + y*(G i).2).val) ∧
    (∀ x y : ZMod p, (∑ i, (x*(G i).1 + y*(G i).2)) = 0)

theorem extract [NeZero p] {S : Simplex n} (h : Clear S a) (hp : Plane S p) :
    Code p n a := by
  obtain ⟨f,hf,hm⟩ := hp
  have kill (z : ZMod p × ZMod p) : p • z = 0 := by
    ext <;> simp [nsmul_eq_mul]
  let g := descend f kill
  let G := fun i ↦ (g (1,0) i, g (0,1) i)
  have dot (x y : ZMod p) (i : Fin n) : g (x,y) i = x*(G i).1 + y*(G i).2 := by
    have hz : (x,y) = x.val • ((1,0) : ZMod p × ZMod p) +
        y.val • ((0,1) : ZMod p × ZMod p) := by
      ext <;> simp [nsmul_eq_mul]
    rw [hz, map_add, map_nsmul, map_nsmul]
    simp [G, nsmul_eq_mul]
  refine ⟨G, ?_, ?_⟩
  · intro x y hn
    have hxy : (x,y) ≠ (0 : ZMod p × ZMod p) := by
      intro he
      exact hn.elim (fun hx ↦ hx (congrArg Prod.fst he)) (fun hy ↦ hy (congrArg Prod.snd he))
    simp_rw [← dot]
    exact descend_high h f kill hf hm hxy
  · intro x y
    simp_rw [← dot]
    exact descend_degree f kill hm (x,y)

def encode (G : Fin n → ZMod p × ZMod p) :
    ZMod p × ZMod p →+ (Fin n → ZMod p) where
  toFun z i := z.1 * (G i).1 + z.2 * (G i).2
  map_zero' := by ext; simp
  map_add' := by intros; funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem realize [NeZero p] (ha : 0 < a) (h : Code p n a) :
    ∃ S : Simplex n, Clear S a ∧ Plane S p := by
  obtain ⟨G,high,tot⟩ := h
  let f := encode G
  have fg (z : ZMod p × ZMod p) (hz : z ≠ 0) : a*p ≤ ∑ i, (f z i).val :=
    high z.1 z.2 (by
      by_contra! hh
      exact hz (Prod.ext hh.1 hh.2))
  let S : Simplex n :=
    { D := p
      pos := NeZero.pos p
      H := f.range
      degree := by
        intro c hc
        obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp hc
        exact tot z.1 z.2 }
  refine ⟨S, (clear_iff _ _).mpr ?_, f, ?_, fun z ↦ ⟨z,rfl⟩⟩
  · intro c hc hn
    obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp (show c ∈ f.range from hc)
    exact fg z (fun he ↦ hn (he ▸ map_zero f))
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    by_contra hn
    have hh := fg z hn
    rw [hz] at hh
    have h0 : a*p ≤ 0 := by simpa using hh
    exact (Nat.not_le_of_lt (Nat.mul_pos ha (NeZero.pos p))) h0

theorem plane_iff_code [NeZero p] (ha : 0 < a) :
    (∃ S : Simplex n, Clear S a ∧ Plane S p) ↔ Code p n a := by
  exact ⟨fun ⟨_,hc,hp⟩ ↦ extract hc hp, realize ha⟩

assert_kernel_only descend_sum
assert_kernel_only descend_high
assert_kernel_only descend_degree
assert_kernel_only extract
assert_kernel_only realize
assert_kernel_only plane_iff_code

end EmptySimplex
