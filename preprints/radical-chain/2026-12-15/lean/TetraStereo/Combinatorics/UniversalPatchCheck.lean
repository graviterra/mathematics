import TetraStereo.Combinatorics.UniversalPatchSearch
import TetraStereo.Combinatorics.UniversalPatchSign
import TetraStereo.Combinatorics.UniversalPatchRoot

/-! # Rational filtering with a symbolic witness

One test consists of a fixed rational construction, two guards and
one rational sign comparison per original row. The unit-sphere proof
requires both guards, even when no original row remains.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip HexagonCage.Runtime
open scoped InnerProductSpace

def Root.read (z : Root) (r : Row) : Bool :=
  Sign.nonneg (dot r.a z.u) z.A (dot r.a z.v) z.B (dot r.a z.w) z.E z.F (-r.s) r.rad

theorem Root.read_iff (z : Root) (r : Row) (h : r.Valid)
    (a : 0 ≤ z.A) (b : 0 ≤ z.B) (e : 0 ≤ z.delta) :
    z.read r = true ↔ r.face.Pass z.point := by
  rw [read,Sign.nonneg_iff _ _ _ _ _ _ _ _ _ a b h e]
  simp only [Face.Pass,Row.face,Root.point,delta,inner_add_right,real_inner_smul_right,
    lift_dot,Rat.cast_neg,neg_mul,← sub_eq_add_neg,sub_nonneg]
  ring_nf

abbrev Trial := (Row × Row) × ℚ
def trials (L : List Row) : List Trial := (pairs L).product [1,-1]
def trial (x : Trial) := coeff x.1.1 x.1.2 x.2
def gate (x : Trial) : Bool :=
  let w := cross x.1.1.a x.1.2.a
  let z := trial x
  decide (0 < dot w w) && Sign.valid z.A z.B z.E z.F

def inspect (L : List Row) (x : Trial) : Meter Bool :=
  (unitOp (trial x,gate x)).next fun p =>
    (unitOp p.2).and (forAll L fun r => unitOp (p.1.read r))

def Well (z : Root) := 0 ≤ z.A ∧ 0 ≤ z.B ∧ 0 ≤ z.delta
def Valid (L : List Row) := ∀ r ∈ L, r.Valid

theorem gate_iff (x : Trial) (a : x.1.1.Valid) (b : x.1.2.Valid) :
    gate x = true ↔ cp (lift x.1.1.a) (lift x.1.2.a) ≠ 0 ∧ 0 ≤ (trial x).delta := by
  have e (w : Q) : 0 < dot w w ↔ lift w ≠ 0 := by
    rw [← Rat.cast_pos (K := ℝ),lift_dot,real_inner_self_eq_norm_sq,sq_pos_iff,norm_ne_zero_iff]
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq,e,lift_cross]
  exact and_congr_right fun _ => Sign.valid_iff _ _ _ _ a b

theorem inspect_iff (L : List Row) (ok : Valid L) (x : Trial) (mem : x ∈ trials L) :
    (inspect L x).out = true ↔
      cp (lift x.1.1.a) (lift x.1.2.a) ≠ 0 ∧ Well (trial x) ∧
        Feasible (L.map Row.face) (trial x).point := by
  obtain ⟨h,s⟩ := List.mem_product.mp mem
  obtain ⟨a,b⟩ := pair_valid L ok _ h
  simp only [inspect,Meter.next,unitOp,Meter.and,Meter.both,forAll,Bool.and_eq_true,
    gate_iff x a b,List.all_eq_true]
  have f (e : 0 ≤ (trial x).delta) :
      (∀ r ∈ L, (trial x).read r = true) ↔ Pass (L.map Row.face) (trial x).point := by
    simp only [Pass,List.forall_mem_map]
    exact forall_congr' fun r => forall_congr' fun hr =>
      Root.read_iff _ _ (ok r hr) a b e
  constructor
  · rintro ⟨⟨ne,e⟩,g⟩
    exact ⟨ne,⟨a,b,e⟩,unit _ _ a b ne _ s e,(f e).mp g⟩
  rintro ⟨ne,⟨_,_,e⟩,_,g⟩
  exact ⟨⟨ne,e⟩,(f e).mpr g⟩

theorem hit (L : List Row) (ok : Valid L) (yes : ∃ m, Feasible (L.map Row.face) m) :
    ∃ x ∈ trials L, (inspect L x).out = true := by
  obtain ⟨p,hp,m,f,ne,g,k⟩ := choose_pair L yes
  obtain ⟨a,b⟩ := pair_valid L ok p hp
  obtain ⟨s,hs,e,matchPoint⟩ := complete _ _ a b ne m f.1 g k
  have mem : (p,s) ∈ trials L := List.mem_product.mpr ⟨hp,hs⟩
  refine ⟨_,mem,(inspect_iff L ok _ mem).mpr ⟨ne,⟨a,b,e⟩,?_⟩⟩
  exact matchPoint.symm ▸ f

assert_kernel_only Root.read_iff
assert_kernel_only gate_iff
assert_kernel_only inspect_iff
assert_kernel_only hit
end TetraStereo.Combinatorics.Universal.Patch
