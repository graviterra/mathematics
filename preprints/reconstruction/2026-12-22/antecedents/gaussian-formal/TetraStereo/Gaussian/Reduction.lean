import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Matrix defects and recovery at growing primes

A directed comparison may be infinite. We use its real upper bounds, rather
than assigning a finite real to every pair of local spaces. All arithmetic
hypotheses concern one fixed presentation, after clearing denominators.
The ambient additive groups below are viewed as integer modules. -/

noncomputable section
open Filter Topology
namespace Gaussian.Reduction

def weight (p : Nat.Primes) := Real.log (p.val : ℝ)

theorem weight_pos (p : Nat.Primes) : 0 < weight p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

/-- A uniform bound over finite sets of primes. -/
structure Budget (d : Nat.Primes → ℝ) (K : ℝ) : Prop where
  nn : ∀ p, 0 ≤ d p
  bound : ∀ s : Finset Nat.Primes, ∑ p ∈ s, weight p * d p ≤ K

namespace Budget
variable {d e : Nat.Primes → ℝ} {K L : ℝ}

theorem total (h : Budget d K) :
    Summable (fun p => weight p * d p) ∧ ∑' p, weight p * d p ≤ K := by
  have nn : 0 ≤ fun p => weight p * d p := fun p => mul_nonneg (weight_pos p).le (h.nn p)
  exact ⟨summable_of_sum_le nn h.bound, Real.tsum_le_of_sum_le nn h.bound⟩

theorem single (h : Budget d K) (p : Nat.Primes) : d p ≤ K / weight p := by
  rw [le_div_iff₀ (weight_pos p), mul_comm]
  simpa using h.bound {p}

theorem smaller (h : Budget d K) (nn : ∀ p, 0 ≤ e p) (he : ∀ p, e p ≤ d p) :
    Budget e K := by
  refine ⟨nn, fun s => le_trans ?_ (h.bound s)⟩
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (he p) (weight_pos p).le

theorem add (h : Budget d K) (g : Budget e L) : Budget (fun p => d p + e p) (K + L) := by
  refine ⟨fun p => add_nonneg (h.nn p) (g.nn p), fun s => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (h.bound s) (g.bound s)

theorem valuation (q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Budget (fun p => (q.factorization p.val : ℝ) * r) (Real.log q * r) := by
  refine ⟨fun p => mul_nonneg (Nat.cast_nonneg _) hr, fun s => ?_⟩
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hr
  let f := fun p : ℕ => (q.factorization p : ℝ) * Real.log p
  let t := s.image (fun p : Nat.Primes => p.val)
  have eq : (∑ p ∈ s, weight p * (q.factorization p.val : ℝ)) = ∑ p ∈ t, f p := by
    rw [show t = _ from rfl, Finset.sum_image Nat.Primes.coe_nat_injective.injOn]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq, Real.log_nat_eq_sum_factorization]
  have f0 : ∀ p, 0 ≤ f p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  calc
    _ ≤ ∑ p ∈ t ∪ q.factorization.support, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun p _ _ => f0 p)
    _ = ∑ p ∈ q.factorization.support, f p := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro p _ hp
      simp [f, Finsupp.notMem_support_iff.mp hp]
end Budget

/-- Fragment of the directed relative dimension calculus (D1)–(D3). -/
structure Directed (α : Type*) [Lattice α] where
  leCost : α → α → ℝ → Prop
  refl : ∀ X, leCost X X 0
  enlarge : ∀ {X Y Z a}, leCost X Y a → Y ≤ Z → leCost X Z a
  triangle : ∀ {X Y Z a b}, leCost X Y a → leCost Y Z b → leCost X Z (a+b)
 
/-- Only intersection with the distinguished coordinate kernel is used.
One may extend the relation beyond distinguished subgroups by allowing a
distinguished upper witness for X and lower witness for Y, or X ≤ Y. -/
def Restricts {α : Type*} [Lattice α] (A : Directed α) (Z : α) : Prop :=
  ∀ {X Y a}, A.leCost X Y a → A.leCost (X ⊓ Z) (Y ⊓ Z) a

section Modules
variable {E F G H : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]

abbrev Subs (E : Type*) [AddCommGroup E] := Submodule ℤ E

def Contracts (A : Directed (Subs E)) (B : Directed (Subs F)) (v : E →ₗ[ℤ] F) : Prop :=
  ∀ {X Y c}, A.leCost X Y c → B.leCost (X.map v) (Y.map v) c

/-- The kernel-column prefix of the A5 datum. A step records the local
column space K and the cost of adjoining it before specialization. -/
inductive Columns (A : Directed (Subs E)) (v : E →ₗ[ℤ] F) (C : Subs E) :
    Subs E → ℝ → Prop
| start : Columns A v C C 0
| step {X J} (prev : Columns A v C X J) (K Y : Subs E) (k : ℝ)
    (hk : K ≤ LinearMap.ker v) (charge : A.leCost Y (X ⊔ K) k) :
    Columns A v C Y (k + J)

theorem columns_cost {A : Directed (Subs E)} {B : Directed (Subs F)} {v : E →ₗ[ℤ] F}
    {C X : Subs E} {J : ℝ} (h : Columns A v C X J) (hv : Contracts A B v) :
    B.leCost (X.map v) (C.map v) J := by
  induction h with
  | start => exact B.refl _
  | step prev K Y k hk charge ih =>
    have h' := hv charge
    rw [Submodule.map_sup, LinearMap.le_ker_iff_map.mp hk, sup_bot_eq] at h'
    exact B.triangle h' ih

/-- The rational identity, after clearing denominators, suffices on the
global module. Neither surjectivity nor injectivity of v is needed. -/
theorem inverse_image (v : E →ₗ[ℤ] F) (b : F →ₗ[ℤ] E) (q : ℕ)
    (inv : ∀ x, v (b (v x)) = q • v x) (C : Subs E) :
    (C.map v).map b ≤ C ⊔ LinearMap.ker v := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine Submodule.mem_sup.mpr ⟨q • x, C.toAddSubmonoid.nsmul_mem hx q,
    b (v x) - q • x, ?_, add_sub_cancel _ _⟩
  rw [LinearMap.mem_ker, map_sub, map_nsmul, inv, sub_self]

/-- Specialization of the two inclusions needed in §6.1, obtained from
the A4 image and kernel rules for b and vb − q id. -/
theorem scale_image (v : E →ₗ[ℤ] F) (b : F →ₗ[ℤ] E)
    (v' : G →ₗ[ℤ] H) (b' : H →ₗ[ℤ] G) (q : ℕ)
    (inv : ∀ x, v (b (v x)) = q • v x) (C : Subs E)
    (sp : Subs E → Subs G) (sp' : Subs F → Subs H)
    (image : (C.map v).map b ≤ C ⊔ LinearMap.ker v →
      (sp' (C.map v)).map b' ≤ sp (C ⊔ LinearMap.ker v))
    (kernel : (∀ y ∈ C.map v, v (b y) = q • y) →
      ∀ y ∈ sp' (C.map v), v' (b' y) = q • y) :
    (sp' (C.map v)).map (q • LinearMap.id) ≤ (sp (C ⊔ LinearMap.ker v)).map v' := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨b' y, image (inverse_image v b q inv C) (Submodule.mem_map_of_mem hy), ?_⟩
  apply kernel _ y hy
  rintro _ ⟨x, _, rfl⟩
  exact inv x

/-- Local form of (12). The last input is the purity/typicality cost of
multiplication by q. The inclusion is the conclusion of scale_image. -/
theorem product_cost {A : Directed (Subs E)} {B : Directed (Subs F)} {v : E →ₗ[ℤ] F}
    {C X : Subs E} {P : Subs F} {J : ℝ} (h : Columns A v C X J) (hv : Contracts A B v)
    (q : ℕ) (p : Nat.Primes) (r : ℝ)
    (inc : P.map (q • LinearMap.id) ≤ X.map v)
    (pure : B.leCost P (P.map (q • LinearMap.id)) ((q.factorization p.val : ℝ) * r)) :
    B.leCost P (C.map v) (J + (q.factorization p.val : ℝ) * r) := by
  rw [add_comm]
  exact B.triangle (B.enlarge pure inc) (columns_cost h hv)

end Modules

theorem entropy_le {x : ℝ} (hx : 0 ≤ x) : -x * Real.log x ≤ Real.exp (-1) := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, neg_zero, zero_mul]
    exact (Real.exp_pos _).le
  have h := Real.add_one_le_exp (-1 - Real.log x)
  rw [Real.exp_sub, Real.exp_log hx] at h
  linarith [(le_div_iff₀ hx).mp h]

/-- Index the m row terms and N nonzero matrix entries together, assigning
coefficient 1 to a row term and |c| to each nonzero entry. The last columns
can complete the datum because their costs (the remainder R) are nonnegative. -/
theorem a5_prefix {ι : Type*} [Fintype ι] (c : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (J R : Nat.Primes → ℝ)
    (hj : ∀ p, 0 ≤ J p) (hr : ∀ p, 0 ≤ R p)
    (a5 : ∀ s : Finset Nat.Primes, ∑ p ∈ s, weight p * (J p + R p) ≤
      ∑ i, (-w i * Real.log (w i) + w i * Real.log (c i))) :
    Budget J (Fintype.card ι * Real.exp (-1) + ∑ i, Real.log (c i)) := by
  refine ⟨hj, fun s => le_trans ?_ ((a5 s).trans ?_)⟩
  · exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hr p))
      (weight_pos p).le
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      add_le_add (entropy_le (hw i).1)
        (mul_le_of_le_one_left (Real.log_natCast_nonneg (c i)) (hw i).2))
    simpa [Finset.sum_add_distrib] using h

section Product
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- The local inputs to the product case. The column chain ends at the
specialization of the sum with the global kernel. The proof does not
require ranks of intermediate column spans. -/
structure ProductData (v : E →ₗ[ℤ] F) (b : F →ₗ[ℤ] E) (C : Subs E)
    (q : ℕ) (r : ℝ) (p : Nat.Primes) (J d : ℝ) where
  G : Type
  H : Type
  [groupG : AddCommGroup G]
  [groupH : AddCommGroup H]
  A : Directed (Subs G)
  B : Directed (Subs H)
  v' : G →ₗ[ℤ] H
  b' : H →ₗ[ℤ] G
  sp : Subs E → Subs G
  sp' : Subs F → Subs H
  image : (C.map v).map b ≤ C ⊔ LinearMap.ker v →
      (sp' (C.map v)).map b' ≤ sp (C ⊔ LinearMap.ker v)
  kernel : (∀ y ∈ C.map v, v (b y) = q • y) →
      ∀ y ∈ sp' (C.map v), v' (b' y) = q • y
  columns : Columns A v' (sp C) (sp (C ⊔ LinearMap.ker v)) J
  contract : Contracts A B v'
  pure : B.leCost (sp' (C.map v)) ((sp' (C.map v)).map (q • LinearMap.id))
    ((q.factorization p.val : ℝ) * r)
  cost : ∀ a, B.leCost (sp' (C.map v)) ((sp C).map v') a → d ≤ a

attribute [local instance] ProductData.groupG ProductData.groupH

/-- (12), including the valuation sum. q is the cleared denominator, r
may be either the image dimension or an upper bound on that dimension. -/
theorem product_budget (v : E →ₗ[ℤ] F) (b : F →ₗ[ℤ] E) (C : Subs E)
    {q : ℕ} {r K : ℝ} {J d : Nat.Primes → ℝ}
    (inv : ∀ x, v (b (v x)) = q • v x) (hr : 0 ≤ r)
    (a5 : Budget J K) (nn : ∀ p, 0 ≤ d p)
    (data : ∀ p, ProductData v b C q r p (J p) (d p)) :
    Budget d (K + r * Real.log q) := by
  rw [mul_comm r]
  apply (a5.add (Budget.valuation q hr)).smaller nn
  intro p
  let z := data p
  exact z.cost _ (product_cost z.columns z.contract q p r
    (scale_image v b z.v' z.b' q inv C z.sp z.sp' z.image z.kernel) z.pure)

end Product

section Hidden
variable {E F G H : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]

/-- Stacking the equations with the output and setting the first block
to zero recovers precisely the existential image. -/
theorem stack (C : Subs E) (v : E →ₗ[ℤ] F) (f : E →ₗ[ℤ] G) (u : G →ₗ[ℤ] H) :
    (C.map (v.prod (u.comp f))).comap (LinearMap.inr ℤ F H) =
      ((C ⊓ LinearMap.ker v).map f).map u := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨f x, ⟨x, ⟨hx, congrArg Prod.fst hxy⟩, rfl⟩, congrArg Prod.snd hxy⟩
  · rintro ⟨_, ⟨x, ⟨hx, hv⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, Prod.ext (LinearMap.mem_ker.mp hv) rfl⟩

theorem slice (X : Subs (F × H)) :
    (X ⊓ LinearMap.ker (LinearMap.fst ℤ F H)).map (LinearMap.snd ℤ F H) =
      X.comap (LinearMap.inr ℤ F H) := by
  ext y
  constructor
  · rintro ⟨⟨a,b⟩, ⟨hab,ha⟩, rfl⟩
    change a = 0 at ha
    subst a
    exact hab
  · intro h
    exact ⟨(0,y), ⟨h,rfl⟩,rfl⟩

/-- A4 enters through the exact inverse image under the coordinate
inclusion and the forward image inclusion for f on the constrained domain. -/
theorem hidden_cost (A : Directed (Subs (F × H))) (B : Directed (Subs H))
    (C : Subs E) (v : E →ₗ[ℤ] F) (f : E →ₗ[ℤ] G) (u : G →ₗ[ℤ] H)
    (P : Subs (F × H)) (S : Subs G) (T : Subs H) {c : ℝ}
    (h : A.leCost P (C.map (v.prod (u.comp f))) c)
    (hcut : Restricts A (LinearMap.ker (LinearMap.fst ℤ F H)))
    (hs : Contracts A B (LinearMap.snd ℤ F H))
    (inverse : P.comap (LinearMap.inr ℤ F H) = T)
    (image : (C ⊓ LinearMap.ker v).map f ≤ S) :
    B.leCost T (S.map u) c := by
  have g := hs (hcut h)
  rw [slice, slice, inverse, stack] at g
  exact B.enlarge g (Submodule.map_mono image)

end Hidden
#print axioms a5_prefix
#print axioms product_budget
#print axioms hidden_cost

/-- Inputs for the hidden variable comparison, with the global and local
zero sections identified by A4. The nonnegative numbers d and D are the
defects for the desired image and the stacked product image respectively. -/
structure HiddenData (d D : ℝ) where
  E : Type
  F : Type
  G : Type
  H : Type
  [groupE : AddCommGroup E]
  [groupF : AddCommGroup F]
  [groupG : AddCommGroup G]
  [groupH : AddCommGroup H]
  A : Directed (Subs (F × H))
  B : Directed (Subs H)
  C : Subs E
  v : E →ₗ[ℤ] F
  f : E →ₗ[ℤ] G
  u : G →ₗ[ℤ] H
  P : Subs (F × H)
  S : Subs G
  T : Subs H
  big : A.leCost P (C.map (v.prod (u.comp f))) D
  restrict : Restricts A (LinearMap.ker (LinearMap.fst ℤ F H))
  contract : Contracts A B (LinearMap.snd ℤ F H)
  inverse : P.comap (LinearMap.inr ℤ F H) = T
  image : (C ⊓ LinearMap.ker v).map f ≤ S
  small : ∀ a, B.leCost T (S.map u) a → d ≤ a

theorem hidden_budget {d D : Nat.Primes → ℝ} {K : ℝ}
    (cost : Budget D K) (nn : ∀ p, 0 ≤ d p)
    (data : ∀ p, HiddenData (d p) (D p)) : Budget d K := by
  apply cost.smaller nn
  intro p
  let z := data p
  letI := z.groupE
  letI := z.groupF
  letI := z.groupG
  letI := z.groupH
  exact z.small _ (hidden_cost z.A z.B z.C z.v z.f z.u z.P z.S z.T
    z.big z.restrict z.contract z.inverse z.image)

/-- In a reduction the rank is finite. No compatibility of *different*
presentations in positive characteristic is presumed. -/
def delta {α : Type*} [Lattice α] (r : α → ℝ) (X Y : α) :=
  (r X - r (X ⊓ Y)) + (r Y - r (X ⊓ Y))

/-- redD and redS are reductions of the global constrained domain and
its image. The other two spaces are evaluated directly over the residue
field. The two A6 costs are those on (v,C) and (f,D). -/
structure ReductionAt (dimS evaluated err dv df : ℝ) where
  E : Type
  F : Type
  G : Type
  [groupE : AddCommGroup E]
  [groupF : AddCommGroup F]
  [groupG : AddCommGroup G]
  v : E →ₗ[ℤ] G
  f : E →ₗ[ℤ] F
  C : Subs E
  redD : Subs E
  redS : Subs F
  r : Subs E → ℝ
  s : Subs F → ℝ
  t : Subs G → ℝ
  mono : Monotone s
  dimVC : ℝ
  global_rank : r C = r redD + dimVC
  rank : r C = r (C ⊓ LinearMap.ker v) + t (C.map v)
  cut : redD ≤ C
  killed : redD ≤ LinearMap.ker v
  image : redD.map f ≤ redS
  contract : ∀ X Y, X ≤ Y → s (Y.map f) - s (X.map f) ≤ r Y - r X
  a6v : dimVC - t (C.map v) ≤ dv
  a6f : s redS - s (redD.map f) ≤ df
  preserve : s redS = dimS
  value : s ((C ⊓ LinearMap.ker v).map f) = evaluated
  distance : delta s ((C ⊓ LinearMap.ker v).map f) redS = err

theorem reduction_cost {a b e v f : ℝ} (z : ReductionAt a b e v f) :
    |b - a| ≤ e ∧ e ≤ v + f := by
  letI := z.groupE
  letI := z.groupF
  letI := z.groupG
  let D := z.C ⊓ LinearMap.ker z.v
  have hD : z.redD ≤ D := le_inf z.cut z.killed
  have hn : z.r D - z.r z.redD ≤ v := by
    unfold D
    linarith only [z.global_rank,z.rank,z.a6v]
  have hc := z.contract _ _ hD
  have hi := z.mono (le_inf (Submodule.map_mono (f := z.f) hD) z.image)
  have hz := z.distance
  unfold delta at hz
  constructor
  · have hx := z.mono (inf_le_left : D.map z.f ⊓ z.redS ≤ D.map z.f)
    have hy := z.mono (inf_le_right : D.map z.f ⊓ z.redS ≤ z.redS)
    rw [abs_le]
    constructor <;> linarith only [hx,hy,hz,z.value,z.preserve]
  · linarith only [hn, hc, hi, hz, z.a6f]

theorem reduction_budget {a K L : ℝ} {b e v f : Nat.Primes → ℝ}
    (hv : Budget v K) (hf : Budget f L)
    (data : ∀ p, ReductionAt a (b p) (e p) (v p) (f p)) :
    Budget e (K + L) ∧ Budget (fun p => |b p - a|) (K + L) := by
  have h := fun p => reduction_cost (data p)
  have he := (hv.add hf).smaller (e := e) (fun p => (abs_nonneg _).trans (h p).1)
    (fun p => (h p).2)
  exact ⟨he, he.smaller (fun _ => abs_nonneg _) (fun p => (h p).1)⟩

/-- Weighted summability and convergence along every sequence escaping
to infinity follow from the same finite-set bound. -/
theorem recovery {a K L : ℝ} {b e v f : Nat.Primes → ℝ}
    (hv : Budget v K) (hf : Budget f L)
    (data : ∀ p, ReductionAt a (b p) (e p) (v p) (f p))
    {ι : Type*} {l : Filter ι} (p : ι → Nat.Primes)
    (hp : Tendsto (fun i => (p i).val) l atTop) :
    Summable (fun j => weight j * e j) ∧ (∑' j, weight j * e j) ≤ K + L ∧
      Tendsto (fun i => b (p i)) l (𝓝 a) := by
  obtain ⟨he,hb⟩ := reduction_budget hv hf data
  refine ⟨he.total.1, he.total.2, ?_⟩
  have growth : Tendsto (fun i => weight (p i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hp)
  have decay : Tendsto (fun i => (K+L) / weight (p i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop growth
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.1 decay).2 ε hε] with i hi
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hb.single (p i)) hi

#print axioms hidden_budget
#print axioms recovery

section Depth
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- Exact thickened input suffices to compute an image modulo the target cap. -/
theorem thickened (C L : Subs E) (M : Subs F) (a : E →ₗ[ℤ] F) (integral : L.map a ≤ M) :
    (C ⊔ L).map a ⊔ M = C.map a ⊔ M := by
  rw [Submodule.map_sup, sup_assoc, sup_eq_right.mpr integral]

/-- r measures rank above the depth n cap. The directed bound only needs
to control the loss between the pure and raw images after truncation. -/
theorem at_depth {α : Type*} [Lattice α] (r : α → ℝ) (hr : Monotone r)
    (X P : α) (inc : X ≤ P) {dim n K : ℝ} (hn : 0 < n)
    (pure : r P = n * dim) {d : Nat.Primes → ℝ} (budget : Budget d K)
    (p : Nat.Primes) (loss : r P - r X ≤ d p) :
    0 ≤ dim - r X / n ∧ dim - r X / n ≤ K / (n * weight p) := by
  rw [mul_comm n (weight p), ← div_div]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by rw [mul_comm, ← pure]; exact hr inc))
  · have h := loss.trans (budget.single p)
    rw [pure] at h
    rw [sub_le_comm, le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith

/-- The errors for the two absolute image ranks have the same sign, so
a maximum suffices for their difference. -/
theorem finite_depth {w v rw rv n K L : ℝ} (hn : 0 < n) (p : Nat.Primes)
    (hw : 0 ≤ w - rw ∧ w - rw ≤ K / (n * weight p))
    (hv : 0 ≤ v - rv ∧ v - rv ≤ L / (n * weight p)) :
    |(w - v) - (rw - rv)| ≤ max K L / (n * weight p) := by
  have h := (mul_pos hn (weight_pos p)).le
  have hx := hw.2.trans (div_le_div_of_nonneg_right (le_max_left K L) h)
  have hy := hv.2.trans (div_le_div_of_nonneg_right (le_max_right K L) h)
  rw [abs_le]
  constructor <;> linarith only [hx,hy,hw.1,hv.1]

theorem noisy_depth {dim rw rv sw sv n B ε : ℝ}
    (bound : |dim - (rw - rv)| ≤ B)
    (hw : |rw - sw| ≤ ε / n) (hv : |rv - sv| ≤ ε / n) :
    |dim - (sw - sv)| ≤ B + 2 * (ε / n) := by
  rw [abs_le] at bound hw hv ⊢
  constructor <;> linarith

end Depth
#print axioms thickened
#print axioms at_depth
#print axioms finite_depth
#print axioms noisy_depth

section Matrices
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The denominators used in the column construction may be chosen
independently of the marked cuts and of the place. -/
theorem clear_matrix (a : Matrix m n ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∃ b : Matrix m n ℤ, b.map (Int.cast : ℤ → ℚ) = (q : ℚ) • a := by
  let d := fun ij : m × n => (a ij.1 ij.2).den
  let q := ∏ ij, d ij
  have pos : 0 < q := Finset.prod_pos fun ij _ => (a ij.1 ij.2).den_pos
  have h : ∀ i j, ∃ z : ℤ, (z : ℚ) = q * a i j := by
    intro i j
    have hd : (a i j).den ∣ q := Finset.dvd_prod_of_mem d (Finset.mem_univ (i,j))
    obtain ⟨k,hk⟩ := hd
    refine ⟨(a i j).num * k, ?_⟩
    have hn := (div_eq_iff (Nat.cast_ne_zero.mpr (a i j).den_ne_zero : ((a i j).den : ℚ) ≠ 0)).mp
      (a i j).num_div_den
    rw [Int.cast_mul, Int.cast_natCast, hn, hk, Nat.cast_mul]
    ring
  choose b hb using h
  exact ⟨q,pos,Matrix.of b,Matrix.ext fun i j => hb i j⟩

theorem rational_inverse (a : Matrix m n ℚ) :
    ∃ b : Matrix n m ℚ, a * b * a = a := by
  classical
  let v := a.toLin'
  obtain ⟨s,hs⟩ := v.rangeRestrict.exists_rightInverse_of_surjective v.range_rangeRestrict
  obtain ⟨b,hb⟩ := s.exists_extend
  refine ⟨b.toMatrix', Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  have he : b (v x) = s (v.rangeRestrict x) := LinearMap.congr_fun hb (v.rangeRestrict x)
  change v (b (v x)) = v x
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (v.rangeRestrict x))

theorem integral_inverse (a : Matrix m n ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∃ b : Matrix n m ℤ,
      a * b.map (Int.cast : ℤ → ℚ) * a = (q : ℚ) • a := by
  obtain ⟨b,hb⟩ := rational_inverse a
  obtain ⟨q,hq,c,hc⟩ := clear_matrix b
  refine ⟨q,hq,c,?_⟩
  rw [hc, Matrix.mul_smul, Matrix.smul_mul, hb]

/-- Integral spanning columns are sufficient in A5. They are the columns
of a cleared projection onto the rational kernel, possibly redundant. -/
theorem integral_kernel (a : Matrix m n ℚ) :
    ∃ k : Matrix n n ℤ, LinearMap.ker a.mulVecLin =
      Submodule.span ℚ (Set.range (k.map (Int.cast : ℤ → ℚ)).col) := by
  classical
  obtain ⟨b,hb⟩ := rational_inverse a
  obtain ⟨q,hq,k,hk⟩ := clear_matrix (1 - b * a)
  refine ⟨k,?_⟩
  rw [← Matrix.range_mulVecLin, hk]
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hz : a * ((q : ℚ) • (1 - b * a)) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hb, sub_self, smul_zero]
  apply le_antisymm
  · intro x hx
    change a.toLin' x = 0 at hx
    refine ⟨(q : ℚ)⁻¹ • x, ?_⟩
    change Matrix.toLin' ((q : ℚ) • (1 - b * a)) _ = _
    rw [map_smul Matrix.toLin', map_sub Matrix.toLin', Matrix.toLin'_one, Matrix.toLin'_mul,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, map_smul, hx, smul_zero, map_zero, sub_zero, smul_inv_smul₀ hq']
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
      hz, Matrix.mulVecLin_zero, LinearMap.zero_apply]

end Matrices

#print axioms integral_inverse
#print axioms integral_kernel

end Gaussian.Reduction
