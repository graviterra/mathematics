import TetraStereo.Combinatorics.ZakharovSixSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A direct ratio test on three sign orbits

The positive orbit weights (1/2, 1/4, 1/4) and signed totals (-1, 1, 1)
work simultaneously on all visible axes except one possible pattern.
This test handles axes common to all three orbits without projection.
The passage from coordinate witnesses to a comparison on the actual
labels is an explicit hypothesis.
-/

namespace Zakharov.Six.Signs

/-- Primitive visible amplitudes, expressed by a Bézout identity. -/
def Primitive (a b c : ℕ) : Prop :=
  ∃ i j k : ℤ, i*a + j*b + k*c = 1

theorem primitive_of_gcd {a b c : ℕ} (h : (a.gcd b).gcd c = 1) : Primitive a b c := by
  have p := Nat.gcd_eq_gcd_ab (a.gcd b) c
  rw [h,Nat.cast_one,Nat.gcd_eq_gcd_ab a b] at p
  refine ⟨a.gcdA b * (a.gcd b).gcdA c, a.gcdB b * (a.gcd b).gcdA c,
    (a.gcd b).gcdB c, ?_⟩
  conv_rhs => rw [p]
  ring

/-- A rational probability p for a positive sign, and integer corrections
to the three signed orbit totals by moving mass between opposite signs.
When p is one, no correction is allowed on this coordinate. -/
def LocalWitness (a b c : ℕ) (M : ℚ) (S : ℤ) : Prop :=
  ∃ (p : ℚ) (i j k : ℤ), 0 < p ∧ p ≤ 1 ∧
    (p = 1 → i = 0 ∧ j = 0 ∧ k = 0) ∧
    (2*p-1) * M = ((S + 2*(i*a + j*b + k*c) : ℤ) : ℚ)

theorem witness_strict {a b c : ℕ} {M : ℚ} {S q : ℤ}
    (prim : Primitive a b c) (pos : 0 ≤ q) (lt : (q : ℚ) < M)
    (parity : (S - q) % 2 = 0) : LocalWitness a b c M S := by
  obtain ⟨i,j,k,h⟩ := prim
  let t := (q - S)/2
  have hp : S + 2*(t*i*a + t*j*b + t*k*c) = q := by
    rw [show t*i*a + t*j*b + t*k*c = t*(i*a + j*b + k*c) by ring, h, mul_one]
    unfold t
    omega
  have hq : 0 ≤ (q : ℚ) := by exact_mod_cast pos
  have hm : 0 < M := hq.trans_lt lt
  have h2 : 0 < 2*M := by linarith
  let p := (M+q)/(2*M)
  have ps : p < 1 := (div_lt_iff₀ h2).mpr (by linarith)
  refine ⟨p,t*i,t*j,t*k,div_pos (by linarith) h2,ps.le,
    fun he => (ps.ne he).elim,?_⟩
  rw [hp]
  unfold p
  field_simp
  ring

theorem witness_fixed {a b c : ℕ} {M : ℚ} {S : ℤ}
    (h : M = S) : LocalWitness a b c M S := by
  refine ⟨1,0,0,0,by decide,le_rfl,by simp,?_⟩
  simp [h]
  ring

/-- At least two amplitudes are positive on each visible coordinate.
The sole possible failure has a zero first amplitude and sum three. -/
theorem quarter_witness {a b c : ℕ}
    (ab : 0 < a+b) (ac : 0 < a+c) (bc : 0 < b+c) (prim : Primitive a b c)
    (good : ¬ (a = 0 ∧ b+c = 3)) :
    LocalWitness a b c ((1/2 : ℚ)*a + (1/4 : ℚ)*b + (1/4 : ℚ)*c)
      ((-1 : ℤ)*a + 1*b + 1*c) := by
  by_cases he : ((-1 : ℤ)*a + 1*b + 1*c) % 2 = 0
  · apply witness_strict (q := 0) prim (by decide) _ (by omega)
    have : (0 : ℚ) < b+c := by exact_mod_cast bc
    have : (0 : ℚ) ≤ a := Nat.cast_nonneg _
    push_cast
    linarith
  by_cases hs : 4 < 2*a + b + c
  · apply witness_strict (q := 1) prim (by decide) _ (by omega)
    have : (4 : ℚ) < 2*a + b + c := by exact_mod_cast hs
    push_cast
    linarith
  have ar : a = 1 := by omega
  have br : b+c = 2 := by omega
  have br' : (b : ℚ)+c = 2 := by exact_mod_cast br
  apply witness_fixed
  rw [ar]
  push_cast
  linarith

/-- Only commensurable coordinates enter the test. On each, choose primitive
nonnegative integer amplitudes in its own unit. A common active coordinate
has all three entries positive and is permitted here. -/
structure TripleRows (ι : Type*) where
  a : ι → ℕ
  b : ι → ℕ
  c : ι → ℕ
  visible : ι → Prop
  primitive : ∀ j, visible j → ((a j).gcd (b j)).gcd (c j) = 1

variable {ι K : Type*} [Field K]

structure TwoActive (r : TripleRows ι) : Prop where
  ab : ∀ j, r.visible j → 0 < r.a j + r.b j
  ac : ∀ j, r.visible j → 0 < r.a j + r.c j
  bc : ∀ j, r.visible j → 0 < r.b j + r.c j

/-- Geometric comparison hypothesis for three orbits. Every choice of
positive and signed orbit totals fails to admit coordinate witnesses on
all the visible axes at once. -/
def BlocksComparison (r : TripleRows ι) : Prop :=
  ∀ (x y z : ℚ) (s t u : ℤ), 0 < x → 0 < y → 0 < z →
    x + y + z = 1 → s + t + u = 1 →
    ¬ ∀ j, r.visible j → LocalWitness (r.a j) (r.b j) (r.c j)
      (x*r.a j + y*r.b j + z*r.c j) (s*r.a j + t*r.b j + u*r.c j)

theorem ratio_pattern {r : TripleRows ι} (act : TwoActive r) (block : BlocksComparison r) :
    ∃ j, r.visible j ∧ r.a j = 0 ∧
      ((r.b j = 2 ∧ r.c j = 1) ∨ (r.b j = 1 ∧ r.c j = 2)) := by
  by_contra! hn
  apply block (1/2) (1/4) (1/4) (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  intro j hj
  apply quarter_witness (act.ab j hj) (act.ac j hj) (act.bc j hj)
    (primitive_of_gcd (r.primitive j hj))
  rintro ⟨hz,hs⟩
  have := act.ab j hj
  have := act.ac j hj
  have := hn j hj hz
  omega

/-- The two amplitudes on every visible axis missing from the first
orbit have the indicated primitive scaling, up to signs. In the
three-orbit configuration there is only one such axis. -/
def AxisAmplitudes (r : TripleRows ι) (x y : K) : Prop :=
  ∀ j, r.visible j → r.a j = 0 → ∃ t : K, x^2 = (t*r.b j)^2 ∧ y^2 = (t*r.c j)^2

theorem ratio_of_block {r : TripleRows ι} {x y : K}
    (act : TwoActive r) (block : BlocksComparison r) (axes : AxisAmplitudes r x y) :
    x^2 = 4*y^2 ∨ y^2 = 4*x^2 := by
  obtain ⟨j,hj,hz,hbc⟩ := ratio_pattern act block
  obtain ⟨t,hx,hy⟩ := axes j hj hz
  rw [hx,hy]
  rcases hbc with ⟨hb,hc⟩|⟨hb,hc⟩
  · left;rw [hb,hc];push_cast;ring
  right;rw [hb,hc];push_cast;ring

/-- A second test forces an outgoing arrow from the first orbit. -/
theorem outgoing_pattern {r : TripleRows ι} (act : TwoActive r) (block : BlocksComparison r) :
    ∃ j, r.visible j ∧ r.a j = 2 ∧ r.b j + r.c j = 1 := by
  by_contra! hn
  apply block (1/5) (2/5) (2/5) (-1) 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  intro j hj
  have bc := act.bc j hj
  have prim := primitive_of_gcd (r.primitive j hj)
  have ha : (0 : ℚ) ≤ r.a j := Nat.cast_nonneg _
  have hp : (0 : ℚ) < r.b j + r.c j := by exact_mod_cast bc
  by_cases he : ((-1 : ℤ)*r.a j + 1*r.b j + 1*r.c j) % 2 = 0
  · apply witness_strict (q := 0) prim (by decide) _ (by omega)
    push_cast
    linarith
  by_cases hs : 5 < r.a j + 2*r.b j + 2*r.c j
  · apply witness_strict (q := 1) prim (by decide) _ (by omega)
    have : (5 : ℚ) < r.a j + 2*r.b j + 2*r.c j := by exact_mod_cast hs
    push_cast
    linarith
  have := act.ab j hj
  have := act.ac j hj
  have := hn j hj
  have less : r.a j ≤ 3 := by omega
  have n3 : r.a j ≠ 3 := by intro h;omega
  have ar : r.a j = 1 := by omega
  have br : r.b j + r.c j = 2 := by omega
  have br' : (r.b j : ℚ) + r.c j = 2 := by exact_mod_cast br
  apply witness_fixed
  rw [ar]
  push_cast
  linarith

/-- With signed mass concentrated on the first orbit, the same positive
weights as in the ratio test force an equal pair involving that orbit. -/
theorem equal_pattern {r : TripleRows ι} (act : TwoActive r) (block : BlocksComparison r) :
    ∃ j, r.visible j ∧ r.a j = 1 ∧ r.b j + r.c j = 1 := by
  by_contra! hn
  apply block (1/2) (1/4) (1/4) 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  intro j hj
  have bc := act.bc j hj
  have prim := primitive_of_gcd (r.primitive j hj)
  have ha : (0 : ℚ) ≤ r.a j := Nat.cast_nonneg _
  have hp : (0 : ℚ) < r.b j + r.c j := by exact_mod_cast bc
  by_cases he : (r.a j : ℤ) % 2 = 0
  · apply witness_strict (q := 0) prim (by decide) _ (by omega)
    push_cast
    linarith
  by_cases hs : 4 < 2*r.a j + r.b j + r.c j
  · apply witness_strict (q := 1) prim (by decide) _ (by omega)
    have : (4 : ℚ) < 2*r.a j + r.b j + r.c j := by exact_mod_cast hs
    push_cast
    linarith
  have := hn j hj
  have ar : r.a j = 1 := by omega
  have br : r.b j + r.c j = 2 := by omega
  have br' : (r.b j : ℚ) + r.c j = 2 := by exact_mod_cast br
  apply witness_fixed
  rw [ar]
  push_cast
  linarith

variable {α : Type} [DecidableEq α] {V : Finset α} {F : Finset (Finset α)}

/-- Visible zeros are exactly the prescribed masks. In particular,
coordinates outside all three masks are common active axes. -/
def MatchesMasks (r : TripleRows α) (z : α) (e f : Finset α) : Prop :=
  ∀ j, r.visible j → (r.a j = 0 ↔ j = z) ∧
    (r.b j = 0 ↔ j ∈ e) ∧ (r.c j = 0 ↔ j ∈ f)

theorem active_of_masks {r : TripleRows α} {z : α} {e f : Finset α}
    (h : Rules V F) (hz : {z} ∈ F) (he : e ∈ F.erase {z}) (hf : f ∈ F.erase {z})
    (d : Disjoint e f) (hm : MatchesMasks r z e f) : TwoActive r := by
  have inside := (singleton_cut h hz).inside
  have ze := Finset.notMem_erase z V
  have ne : z ∉ e := fun h => ze (inside e he h)
  have nf : z ∉ f := fun h => ze (inside f hf h)
  constructor
  · intro j hj
    obtain ⟨a,b,_⟩ := hm j hj
    by_contra! hn
    exact ne ((a.mp (by omega)) ▸ (b.mp (by omega)))
  · intro j hj
    obtain ⟨a,_,c⟩ := hm j hj
    by_contra! hn
    exact nf ((a.mp (by omega)) ▸ (c.mp (by omega)))
  intro j hj
  obtain ⟨_,b,c⟩ := hm j hj
  by_contra! hn
  exact Finset.disjoint_left.mp d (b.mp (by omega)) (c.mp (by omega))

/-- Local data for disjoint missing pairs. Invisible axes are omitted
from the coordinate tests. The common scale at z is required only if
that axis is visible. -/
def PairComparisons (F : Finset (Finset α)) (z : α) (u : Finset α → K) : Prop :=
  (∀ e ∈ layer F 2, u e ≠ 0) ∧
  ∀ e ∈ layer F 2, ∀ f ∈ layer F 2, Disjoint e f →
    ∃ r : TripleRows α, MatchesMasks r z e f ∧ BlocksComparison r ∧
      (r.visible z → ∃ t : K, (u e)^2 = (t*r.b z)^2 ∧ (u f)^2 = (t*r.c z)^2)

theorem ratios_of_comparisons {z : α} {u : Finset α → K} (h : Rules V F)
    (hz : {z} ∈ F) (hc : PairComparisons (F.erase {z}) z u) : Ratios (F.erase {z}) u := by
  refine ⟨hc.1, ?_⟩
  intro e he f hf d
  obtain ⟨r,hm,block,scale⟩ := hc.2 e he f hf d
  have act := active_of_masks h hz (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 d hm
  apply ratio_of_block act block
  intro j hj ha
  have eq := (hm j hj).1.mp ha
  subst j
  exact scale hj

theorem six_bound_of_comparisons {K : Type*} [Field K] [CharZero K]
    (h : Rules V F) (hd : V.card = 6) (h4 : ∀ v ∈ V, NoSquare (cut F v))
    (hc : ∀ z, {z} ∈ F → ∃ u : Finset α → K, PairComparisons (F.erase {z}) z u) :
    mass 6 F ≤ 96 := by
  refine six_bound (K := K) h hd h4 ?_
  intro z hz
  obtain ⟨u,hu⟩ := hc z hz
  exact ⟨u,ratios_of_comparisons h hz hu⟩

/-- Rotate the names of the three orbits. -/
def TripleRows.rotate (r : TripleRows ι) : TripleRows ι where
  a := r.b
  b := r.c
  c := r.a
  visible := r.visible
  primitive j hj := by
    rw [Nat.gcd_comm _ (r.a j), ← Nat.gcd_assoc]
    exact r.primitive j hj

theorem TwoActive.rotate {r : TripleRows ι} (h : TwoActive r) : TwoActive r.rotate := by
  refine ⟨h.bc, ?_, ?_⟩
  · intro j hj
    exact (Nat.add_comm _ _).symm ▸ h.ab j hj
  intro j hj
  exact (Nat.add_comm _ _).symm ▸ h.ac j hj

theorem BlocksComparison.rotate {r : TripleRows ι} (h : BlocksComparison r) :
    BlocksComparison r.rotate := by
  intro x y z s t u hx hy hz hsum hmass pass
  apply h z x y u s t hz hx hy (by linarith) (by omega)
  intro j hj
  obtain ⟨p,i,k,l,hp,hp',hfix,eq⟩ := pass j hj
  refine ⟨p,l,i,k,hp,hp',?_,?_⟩
  · intro hp1
    obtain ⟨e,f,g⟩ := hfix hp1
    exact ⟨g,e,f⟩
  simp only [TripleRows.rotate] at eq
  rw [show z*r.a j + x*r.b j + y*r.c j = x*r.b j + y*r.c j + z*r.a j by ring,
    show u*r.a j + s*r.b j + t*r.c j = s*r.b j + t*r.c j + u*r.a j by ring,
    show l*r.a j + i*r.b j + k*r.c j = i*r.b j + k*r.c j + l*r.a j by ring]
  exact eq

/-- A chosen primitive column in the table. -/
def Column (r : TripleRows ι) (j : ι) (a b c : ℕ) : Prop :=
  r.visible j ∧ r.a j = a ∧ r.b j = b ∧ r.c j = c

/-- The complete five-axis table, oriented by the high amplitude at z.
Axes with all three orbits active need not be dropped. -/
theorem oriented_table {r : TripleRows α} {z : α} {e f : Finset α}
    (hm : MatchesMasks r z e f) (he : e.card = 2) (hf : f.card = 2)
    (act : TwoActive r) (block : BlocksComparison r) (hz : Column r z 0 2 1) :
    ∃ x y u v, e = {y,v} ∧ f = {x,u} ∧ Column r x 2 1 0 ∧ Column r y 1 0 2 ∧
      Column r u 1 1 0 ∧ Column r v 1 0 1 := by
  have ha (j) (hj : r.visible j) (neq : r.b j ≠ 2 ∨ r.c j ≠ 1) : r.a j ≠ 0 := by
    intro zero
    have eq := (hm j hj).1.mp zero
    subst j
    exact neq.elim (fun h => h hz.2.2.1) (fun h => h hz.2.2.2)
  obtain ⟨y,hy,cy,sy⟩ := outgoing_pattern act.rotate.rotate block.rotate.rotate
  obtain ⟨v,hv,cv,sv⟩ := equal_pattern act.rotate.rotate block.rotate.rotate
  obtain ⟨u,hu,bu,su⟩ := equal_pattern act.rotate block.rotate
  obtain ⟨x,hx,ax,sx⟩ := outgoing_pattern act block
  simp only [TripleRows.rotate] at hy cy sy hv cv sv hu bu su
  have ay : r.a y ≠ 0 := ha y hy (Or.inr (by omega))
  have av : r.a v ≠ 0 := ha v hv (Or.inl (by omega))
  have au : r.a u ≠ 0 := ha u hu (Or.inl (by omega))
  have ymem : y ∈ e := (hm y hy).2.1.mp (by omega)
  have vmem : v ∈ e := (hm v hv).2.1.mp (by omega)
  have umem : u ∈ f := (hm u hu).2.2.mp (by omega)
  have yv : y ≠ v := by intro h;subst y;omega
  have ee : e = {y,v} := by
    symm
    exact Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ymem (Finset.singleton_subset_iff.mpr vmem)) (by simp [he,yv])
  have bx : r.b x ≠ 0 := by
    intro zero
    have ex := (hm x hx).2.1.mp zero
    rw [ee,Finset.mem_insert,Finset.mem_singleton] at ex
    rcases ex with ex|ex <;> subst x <;> omega
  have xmem : x ∈ f := (hm x hx).2.2.mp (by omega)
  have xu : x ≠ u := by intro h;subst x;omega
  have ff : f = {x,u} := by
    symm
    exact Finset.eq_of_subset_of_card_le
      (Finset.insert_subset xmem (Finset.singleton_subset_iff.mpr umem)) (by simp [hf,xu])
  exact ⟨x,y,u,v,ee,ff,⟨hx,ax,by omega,by omega⟩,⟨hy,by omega,by omega,cy⟩,
    ⟨hu,by omega,bu,by omega⟩,⟨hv,by omega,by omega,cv⟩⟩

def TripleRows.swap (r : TripleRows ι) : TripleRows ι where
  a := r.a
  b := r.c
  c := r.b
  visible := r.visible
  primitive j hj := by
    rw [Nat.gcd_assoc,Nat.gcd_comm (r.c j),← Nat.gcd_assoc]
    exact r.primitive j hj

theorem BlocksComparison.swap {r : TripleRows ι} (h : BlocksComparison r) :
    BlocksComparison r.swap := by
  intro x y z s t u hx hy hz hsum hmass pass
  apply h x z y s u t hx hz hy (by linarith) (by omega)
  intro j hj
  obtain ⟨p,i,k,l,hp,hp',hfix,eq⟩ := pass j hj
  refine ⟨p,i,l,k,hp,hp',?_,?_⟩
  · intro hp1
    obtain ⟨e,f,g⟩ := hfix hp1
    exact ⟨e,g,f⟩
  simp only [TripleRows.swap] at eq
  rw [show x*r.a j + z*r.b j + y*r.c j = x*r.a j + y*r.c j + z*r.b j by ring,
    show s*r.a j + u*r.b j + t*r.c j = s*r.a j + t*r.c j + u*r.b j by ring,
    show i*r.a j + l*r.b j + k*r.c j = i*r.a j + k*r.c j + l*r.b j by ring]
  exact eq

def Table (r : TripleRows α) (z : α) (e f : Finset α) : Prop :=
  Column r z 0 2 1 ∧
  ∃ x y u v, e = {y,v} ∧ f = {x,u} ∧ Column r x 2 1 0 ∧ Column r y 1 0 2 ∧
    Column r u 1 1 0 ∧ Column r v 1 0 1

theorem full_table {r : TripleRows α} {z : α} {e f : Finset α}
    (h : Rules V F) (hz : {z} ∈ F)
    (he : e ∈ layer (F.erase {z}) 2) (hf : f ∈ layer (F.erase {z}) 2)
    (d : Disjoint e f) (hm : MatchesMasks r z e f) (block : BlocksComparison r) :
    Table r z e f ∨ Table r.swap z f e := by
  obtain ⟨he,ce⟩ := Finset.mem_filter.mp he
  obtain ⟨hf,cf⟩ := Finset.mem_filter.mp hf
  have act := active_of_masks h hz he hf d hm
  obtain ⟨j,hj,ha,bc⟩ := ratio_pattern act block
  have eq := (hm j hj).1.mp ha
  subst j
  rcases bc with bc|bc
  · have col : Column r z 0 2 1 := ⟨hj,ha,bc⟩
    exact Or.inl ⟨col,oriented_table hm ce cf act block col⟩
  have col : Column r.swap z 0 2 1 := ⟨hj,ha,bc.2,bc.1⟩
  have hm' : MatchesMasks r.swap z f e := by
    intro j hj
    obtain ⟨a,b,c⟩ := hm j hj
    exact ⟨a,c,b⟩
  have act' := active_of_masks h hz hf he d.symm hm'
  exact Or.inr ⟨col,oriented_table hm' cf ce act' block.swap col⟩

end Zakharov.Six.Signs

assert_kernel_only Zakharov.Six.Signs.full_table
assert_kernel_only Zakharov.Six.Signs.six_bound_of_comparisons
