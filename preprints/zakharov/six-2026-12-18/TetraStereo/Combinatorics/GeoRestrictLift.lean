import TetraStereo.Combinatorics.GeoRestrictCap

/-!
# Dropping a redundant coordinate preserves every local row space

The coordinate may depend on the prime. A vanishing weighted sum of
projected points with total weight zero is already zero before projection.
This proves both hollowness and preservation of the affine relations on
all supports. Indices where the projection is unavailable are replaced
only outside an ultrafilter-large set.
-/
namespace Zakharov.Family
open Finset Filter Phase EmptySimplexPacking
open scoped Classical
variable {n m k d e p : ℕ}

private theorem restore [Fact p.Prime] {ι : Type} [Fintype ι]
    (X : ι → Fin (d+1) → ZMod p)
    (v : Fin (d+1) → ZMod p) (t : Fin (d+1)) (ht : v t ≠ 0)
    (c : ZMod p) (hc : ∀ i, ∑ l, v l * X i l = c)
    (a : ι → ZMod p) (ha : ∑ i, a i = 0)
    (hp : ∀ j, ∑ i, a i * X i (t.succAbove j) = 0) :
    ∀ l, ∑ i, a i * X i l = 0 := by
  have hz : ∑ l, v l * (∑ i, a i * X i l) = 0 := by
    simp only [mul_sum,mul_left_comm (v _) (a _)]
    rw [sum_comm]
    simp only [← mul_sum,hc,← sum_mul,ha,zero_mul]
  rw [Fin.sum_univ_succAbove _ t] at hz
  simp only [hp,mul_zero,sum_const_zero,add_zero] at hz
  intro l
  by_cases he : l = t
  · subst l
    exact (mul_eq_zero.mp hz).resolve_left ht
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
  exact hp j

private theorem project [Fact p.Prime] (X : Fin n → Fin (d+1) → ZMod p)
    (h : Hollow p X)
    (v : Fin (d+1) → ZMod p) (t : Fin (d+1)) (ht : v t ≠ 0)
    (c : ZMod p) (hc : ∀ i, ∑ l, v l * X i l = c) :
    ∃ Y : Fin n → Fin d → ZMod p, Hollow p Y ∧
      ∀ (J : Support (Fin n)) (r : Row (Fin n)),
      NullRow (fun i : Subtype J => Y i.val) (fun i => r i.val) ↔
      NullRow (fun i : Subtype J => X i.val) (fun i => r i.val) := by
  refine ⟨fun i j => X i (t.succAbove j),?_,?_⟩
  · intro a ha
    apply h a
    have hp (j : Fin d) : ∑ i, (1 : ZMod p) * X (a i) (t.succAbove j) = 0 := by
      simpa only [one_mul,sum_apply,Pi.zero_apply] using congrFun ha j
    have hz := restore (fun i => X (a i)) v t ht c (fun i => hc (a i))
      (fun _ => 1) (by simp [nsmul_eq_mul]) hp
    funext l
    simpa only [one_mul,sum_apply,Pi.zero_apply] using hz l
  · intro J r
    constructor
    · intro hr a
      exact hr ⟨a.val,a.property.1,fun j => a.property.2 (t.succAbove j)⟩
    · intro hr a
      exact hr ⟨a.val,a.property.1,restore (fun i : Subtype J => X i.val)
        v t ht c (fun i => hc i.val) a.val a.property.1 a.property.2⟩

theorem compress (f : Family (d+1) n) (ι : Fin m ↪ Fin n) {b : Row (Fin n)}
    (hb : f.Global b) (free : f.Free (fun _ : Fin 1 => b)) (c : ℤ)
    (hc : ∀ i, b (ι i) = c) :
    ∃ g : Family d m, g.data = (f.subfamily ι).data := by
  let F := f.subfamily ι
  let good (j : ℕ) := ∃ Y : Fin m → Fin d → ZMod (f.p j), Hollow (f.p j) Y ∧
    ∀ (J : Support (Fin m)) (r : Row (Fin m)),
      NullRow (fun i : Subtype J => Y i.val) (fun i => r i.val) ↔ F.test J r j
  have often : ∀ᶠ j in (u : Filter ℕ), good j := by
    refine (free.and ((f.affine _ _).mp hb)).mono ?_
    rintro j ⟨hj,w,v,aff⟩
    letI : Fact (f.p j).Prime := ⟨f.prime j⟩
    have nz : ∃ t, v t ≠ 0 := by
      by_contra! hz
      have hi := hj (-w) (fun _ => 1) (fun i => by simp [aff i trivial,hz])
      exact one_ne_zero (hi.2 0)
    obtain ⟨t,ht⟩ := nz
    refine project (fun i => f.X j (ι i)) (F.hollow j) v t ht ((c:ZMod (f.p j))-w) ?_
    intro i
    rw [← hc i,aff _ trivial]
    exact (add_sub_cancel_left _ _).symm
  have choice (j : ℕ) : ∃ l, j ≤ l ∧ good l ∧ (good j → l = j) := by
    by_cases h : good j
    · exact ⟨j,le_rfl,h,fun _ => rfl⟩
    have ht : ∀ᶠ l in (u : Filter ℕ), j ≤ l :=
      (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
    obtain ⟨l,hl,hg⟩ := (ht.and often).exists
    exact ⟨l,hl,hg,fun h' => False.elim (h h')⟩
  choose q hq hg fixed using choice
  unfold good at hg
  choose Y hy ht using hg
  let g : Family d m := ⟨fun j => f.p (q j),fun j => f.prime (q j),
    fun j => (hq j).trans (f.grows (q j)),Y,hy⟩
  refine ⟨g,?_⟩
  funext J r
  apply propext
  change (∀ᶠ j in (u : Filter ℕ), g.test J r j) ↔ (∀ᶠ j in (u : Filter ℕ), F.test J r j)
  apply eventually_congr
  refine often.mono fun j hj => ?_
  exact (ht j J r).trans (by rw [fixed j hj])

theorem Base.transfer {g : Family d n} {g' : Family e n}
    (P : Base g k) (same : ∀ r, g'.Global r ↔ g.Global r) : Nonempty (Base g' k) := by
  refine ⟨P.b,fun l => (same _).mpr (P.mem l),g'.free_of_integral P.b ?_,
    fun r hr => P.span r ((same _).mp hr)⟩
  intro c a ha
  have zero : ∀ᶠ j in (u : Filter ℕ), (c : ZMod (g.p j)) = 0 ∧
      ∀ l, (a l : ZMod (g.p j)) = 0 := by
    refine P.free.mono fun j hj => hj c (fun k => a k) ?_
    intro i
    simpa only [Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_zero] using
      congrArg (Int.cast (R := ZMod (g.p j))) (ha i)
  constructor
  · by_contra hc
    obtain ⟨_,hz,hne⟩ := (zero.and (g.eventually_ne hc)).exists
    exact hne hz.1
  · intro l
    by_contra hl
    obtain ⟨_,hz,hne⟩ := (zero.and (g.eventually_ne hl)).exists
    exact hne (hz.2 l)

variable {f : Family 5 n} {B : Base f 2} {I : Support (Fin n)} {x : Row (Fin n)}

theorem Thin.compressed_data (s : Thin B I x) :
    ∃ g : Family 4 (mass I), g.data = (f.subfamily (inc I)).data := by
  obtain ⟨_,hv,hf,c,hc⟩ := s.normal
  exact f.compress (inc I) hv hf c (fun i => hc _ (inc_mem I i))

theorem Thin.compressed (s : Thin B I x) :
    ∃ g : Family 4 (mass I), ∀ r : Row (Fin (mass I)), g.Global r ↔
      (f.subfamily (inc I)).Global r := by
  obtain ⟨g,hg⟩ := s.compressed_data
  exact ⟨g,fun r => by unfold Global; rw [hg]; exact Iff.rfl⟩

assert_kernel_only compress
assert_kernel_only Base.transfer
assert_kernel_only Thin.compressed_data
assert_kernel_only Thin.compressed
end Zakharov.Family
