import TetraStereo.Combinatorics.RatioSpan

/-! # The ratio test for a three-dimensional quadratic reading

This is the dimension-three counterpart of RatioSpan through RatioFive.
Projecting onto a plane rules out a deficient evaluation support.
The two-slot contraction makes the ratios act on affine functions
vanishing at the marked point, forcing every two ratios to be distinct
and excluding a marker on any secant.
-/
namespace Zakharov.Lattice.Narrow.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p d : ℕ} [Fact p.Prime]

def Eval (v : ι → Space p 3) (q : Space p 3) (w : ι → ZMod p) : Prop :=
  ∀ l : List (Fin 3), l.length ≤ 2 → ∑ i, w i * mon l (v i) = mon l q

theorem no_projection {v : ι → Space p 3} (hv : Hollow p v)
    {q : Space p 3} (fresh : ∀ i, v i ≠ q)
    (r : Fin 2 → Fin 3) (hr : Hollow p (fun i j => v i (r j)))
    {w : ι → ZMod p} (he : Eval v q w) : False := by
  have mass : ∑ i, w i = 1 := by simpa [mon] using he [] (by simp)
  obtain ⟨a,nz⟩ : ∃ a, w a ≠ 0 := by
    by_contra! none
    simp [none] at mass
  have hk (j) : Kills (fun i l => v i (r l)) (fun i => w i * (v i j - q j)) 2 := by
    intro L hl
    have a1 := he (j :: L.map r) (by simp; omega)
    have a2 := he (L.map r) (by simp; omega)
    simp only [mon,List.map_cons,List.prod_cons,List.map_map,Function.comp_def] at a1 a2
    simp only [mon,mul_sub,sub_mul,mul_assoc,sum_sub_distrib,mul_left_comm _ (q j),←mul_sum]
    rw [a1,a2,sub_self]
  obtain ⟨k,ne⟩ := Function.ne_iff.mp (fresh a)
  let u (j : Fin 3) (i : ι) := w i * (v i j - q j)
  have pivot : u k a ≠ 0 := mul_ne_zero nz (sub_ne_zero.mpr ne)
  have nonzero (i : ι) : w i ≠ 0 := by
    intro h
    exact pivot (Zakharov.Ratio.unique_zero hr (hk k) (a:=i) (by simp [h]) a)
  have line (i : ι) (j : Fin 3) :
      u k a * (v i j - q j) = u j a * (v i k - q k) := by
    have kill : Kills (fun i l => v i (r l))
        (fun x => u k a * u j x - u j a * u k x) 2 := by
      intro l hl
      simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
      simp only [u,hk j l hl,hk k l hl,mul_zero,sub_zero]
    have h := Zakharov.Ratio.unique_zero hr kill (a:=a) (by simp [mul_comm]) i
    apply mul_left_cancel₀ (nonzero i)
    change u k a * (w i * _) - u j a * (w i * _) = 0 at h
    rw [mul_left_comm (w i), mul_left_comm (w i)]
    exact sub_eq_zero.mp h
  have hone : Hollow p (fun i (_ : Fin 1) => v i k) := by
    intro t ht
    apply hv t
    have hz : ∑ b, v (t b) k = 0 := by simpa [sum_apply] using congrFun ht 0
    funext j
    have e := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun b _ => line (t b) j)
    simp only [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,sub_zero,hz,mul_zero] at e
    simpa [sum_apply] using (mul_eq_zero.mp e).resolve_left pivot
  have kill : Kills (fun i (_ : Fin 1) => v i k) (fun i => u k i * (v i k - v a k)) 1 := by
    intro l hl
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have h1 : ∑ i, w i * v i k = q k := by simpa [mon] using he [k] (by simp)
    have h2 : ∑ i, w i * (v i k * v i k) = q k * q k := by
      simpa [mon] using he [k,k] (by simp)
    have h0 : ∑ i, u k i = 0 := by simpa [u,mon] using hk k [] (by simp)
    simp only [mon,List.map_nil,List.prod_nil,mul_one,mul_sub,sum_sub_distrib,←sum_mul,h0,
      zero_mul,sub_zero]
    simp only [u,mul_sub,sub_mul,mul_assoc,mul_left_comm _ (q k),sum_sub_distrib,←mul_sum]
    rw [h2,h1,sub_self]
  have same (i : ι) : v i k = v a k :=
    sub_eq_zero.mp ((mul_eq_zero.mp (Zakharov.Ratio.unique_zero hone kill (a:=a) (by simp) i)).resolve_left
      (fun h => pivot (Zakharov.Ratio.unique_zero hr (hk k) h a)))
  have h : ∑ i, w i * v i k = q k := by simpa [mon] using he [k] (by simp)
  apply ne
  have eq : ∑ i, w i * v i k = ∑ i, w i * v a k := sum_congr rfl fun i _ => congrArg _ (same i)
  rwa [eq,←sum_mul,mass,one_mul] at h

assert_kernel_only no_projection
end Zakharov.Lattice.Narrow.Ratio

namespace Zakharov.Lattice.Narrow.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 3} {q : Space p 3} {w : ι → ZMod p}

def read (b : Space p 3) (x : Space p 3) := ∑ j, b j * x j

theorem Eval.span (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    {b : Space p 3} {c : ZMod p} (zero : ∀ i, w i ≠ 0 → read b (v i) = c) :
    b = 0 := by
  by_contra nz
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
  let S := univ.filter fun i => w i ≠ 0
  let V (i : ↥S) := v i.val
  have hs : Hollow p V := fun a ha i j => Subtype.ext (hv (fun s => (a s).val) ha i j)
  have he : Eval V q (fun i => w i.val) := by
    intro l hl
    refine (sum_attach S (fun i => w i * mon l (v i))).trans ?_
    refine (sum_subset (subset_univ S) ?_).trans (hw l hl)
    intro i _ hi
    rw [show w i = 0 from by simpa [S] using hi,zero_mul]
  apply no_projection hs (fun i => fresh i.val) k.succAbove _ he
  intro a ha
  apply hs a
  have ht (l : Fin 2) : ∑ i, V (a i) (k.succAbove l) = 0 := by
    simpa only [sum_apply,Pi.zero_apply] using congrFun ha l
  have ez (i) : ∑ l, b l * V (a i) l = c :=
    zero _ (mem_filter.mp (a i).property).2
  have hz : ∑ l, b l * (∑ i, V (a i) l) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [ez,nsmul_eq_mul]
  rw [Fin.sum_univ_succAbove _ k] at hz
  simp only [ht,mul_zero,sum_const_zero,add_zero] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left (show b k ≠ 0 from hk)
  funext l
  simp only [sum_apply,Pi.zero_apply]
  by_cases e : l = k
  · exact e.symm ▸ hzero
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
  exact ht j

theorem Eval.sub (hw : Eval v q w) {h : ι → ZMod p} (kill : Kills v h 3)
    (a : ZMod p) : Eval v q (fun i => w i - a * h i) := by
  intro l hl
  simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,hw l hl,kill l (by omega),
    mul_zero,sub_zero]

theorem Eval.ratio_span (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    {h : ι → ZMod p} (kill : Kills v h 3) (a : ZMod p)
    {b : Space p 3} {c : ZMod p}
    (zero : ∀ i, (w i - a * h i) * (read b (v i) - c) = 0) : b = 0 := by
  apply (hw.sub kill a).span hv fresh (c:=c)
  intro i hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp (zero i)).resolve_left hi)

assert_kernel_only Eval.ratio_span
end Zakharov.Lattice.Narrow.Ratio

namespace Zakharov.Lattice.Narrow.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 3} {q : Space p 3} {w h : ι → ZMod p}

theorem affine_of_low {d : ℤ} {f : Space p 3 → ZMod p} (hf : Low d f) (hd : d ≤ 1) :
    ∃ c : ZMod p, ∃ b : Space p 3, ∀ x, f x = c + read b x := by
  induction hf with
  | zero d => exact ⟨0,0,fun x => by simp [read]⟩
  | constant hd c => exact ⟨c,0,fun x => by simp [read]⟩
  | add _ _ ih jh =>
    obtain ⟨c,u,hu⟩ := ih hd
    obtain ⟨d,t,ht⟩ := jh hd
    exact ⟨c+d,u+t,fun x => by
      dsimp only
      rw [hu,ht]
      simp only [read,Pi.add_apply,add_mul,sum_add_distrib]
      ring⟩
  | @step d f i hf _ =>
    refine ⟨0,fun j => if j=i then f 0 else 0,fun x => ?_⟩
    dsimp only
    rw [(low_const hf (by omega) x 0).1]
    simp [read,mul_comm]

theorem two_slot (hv : Hollow p v) (kill : Kills v h 3) (full : ∀ i, h i ≠ 0)
    {u : ι → ZMod p} (ku : Kills v u 2) :
    ∃ c : ZMod p, ∃ a : Space p 3, ∀ i, h i * (c + read a (v i)) = u i := by
  let B := (shift v h)^[p-2] spike
  have hp := (Fact.out : p.Prime).two_le
  have off (i j : ι) (ne : i ≠ j) : B (v i + v j) = 0 := by
    unfold B
    rw [expand]
    apply sum_eq_zero
    intro t _
    suffices v i + v j + ∑ z, v (t z) ≠ 0 by rw [spike_off this,mul_zero]
    intro hz
    have hv' : Hollow (p-2+1+1) v := by rw [show p-2+1+1=p by omega]; exact hv
    let z : Fin (p-2+1+1) → ι := Fin.cons i (Fin.cons j t)
    have hs : ∑ k, v (z k) = 0 := by
      simpa only [z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,←add_assoc] using hz
    exact ne (by simpa [z] using hv' z hs 0 (Fin.succ 0))
  have atLabel (a : ι → ZMod p) (i) : shift v a B (v i) = a i * B (v i + v i) := by
    unfold shift
    exact sum_eq_single_of_mem i (mem_univ _) fun j _ ne => by rw [off i j ne.symm,mul_zero]
  have onDiag (i) : h i * B (v i + v i) = 1 := by
    rw [←atLabel]
    have eq := diag hv h i
    rw [ZMod.pow_card_sub_one_eq_one (full i)] at eq
    rw [show p-1=p-2+1 by omega,Function.iterate_succ_apply'] at eq
    exact eq
  obtain ⟨c,a,ha⟩ := affine_of_low (degree_drop (low_iterate kill (p-2)) ku)
    (by ring_nf; omega)
  refine ⟨c,a,fun i => ?_⟩
  rw [←ha]
  change h i * shift v u B (v i) = u i
  rw [atLabel,mul_left_comm,onDiag,mul_one]

theorem Eval.action (hw : Eval v q w) (hv : Hollow p v)
    (kill : Kills v h 3) (full : ∀ i, h i ≠ 0) (b : Space p 3) :
    ∃ c : ZMod p, ∃ a : Space p 3, ∀ i, h i * (c + read a (v i)) =
        w i * (read b (v i) - read b q) := by
  apply two_slot hv kill full
  intro l hl
  have cell (j : Fin 3) : ∑ i, w i * ((b j * v i j - b j * q j) * mon l (v i)) = 0 := by
    have h1 := hw (j :: l) (by simp; omega)
    have h2 := hw l (by omega)
    simp only [mon,List.map_cons,List.prod_cons] at h1 h2 ⊢
    simp only [sub_mul,mul_sub,mul_assoc,mul_left_comm (w _) (b j),
      mul_left_comm (w _) (q j),sum_sub_distrib,←mul_sum,h1,h2,sub_self]
  simp only [read,←sum_sub_distrib,mul_assoc,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => cell j

assert_kernel_only two_slot
assert_kernel_only Eval.action
end Zakharov.Lattice.Narrow.Ratio

namespace Zakharov.Lattice.Narrow.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 3} {q : Space p 3} {w h : ι → ZMod p}

theorem Eval.distinct (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 3) (full : ∀ i, h i ≠ 0) (t : ZMod p)
    {i j : ι} (hi : w i = t * h i) (hj : w j = t * h j) : i = j := by
  let r (k) := w k - t * h k
  have he : Eval v q r := hw.sub kill t
  choose c a ha using he.action hv kill full
  have vanish (k) (hk : w k = t * h k) (b) : c b + read (a b) (v k) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (full k)
    rw [ha]
    simp [r,hk]
  have inj : Function.Injective a := by
    intro b d e
    have cd : c b = c d := by
      have hvb := vanish i hi b
      rw [e] at hvb
      exact add_right_cancel (hvb.trans (vanish i hi d).symm)
    apply sub_eq_zero.mp
    apply he.span hv fresh (c:=read (b-d) q)
    intro k hk
    have eq := ha b k
    rw [e,cd,ha d k] at eq
    have eq' := mul_left_cancel₀ hk eq.symm
    simp only [read,Pi.sub_apply,sub_mul,sum_sub_distrib]
    unfold read at eq'
    rw [← sub_add_cancel (∑ l, b l * v k l) (∑ l, b l * q l),eq']
    ring
  apply hollow_injective (Fact.out : p.Prime).two_le (fun x : Space p 3 => by
    funext k; simp [nsmul_eq_mul]) hv
  funext k
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective inj (fun l => if l = k then 1 else 0)
  have eq := add_left_cancel ((vanish i hi b).trans (vanish j hj b).symm)
  simpa [read,hb] using eq

/-- If a family of labels spans the marker affinely then it spans the entire
ambient space. The two hypotheses on readings express the corresponding
containments directly, without a choice of basis for the span. -/
theorem Eval.spans_all (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 3) (full : ∀ i, h i ≠ 0) (S : ι → Prop)
    (contains : ∀ b c, (∀ i, S i → read b (v i) = c) → read b q = c)
    {d : Space p 3} {e : ZMod p} (flat : ∀ i, S i → read d (v i) = e) : d = 0 := by
  by_contra nz
  let supp (b : Space p 3) := univ.filter fun i => read b (v i) ≠ read b q
  let A := univ.filter fun b : Space p 3 => b ≠ 0 ∧ ∀ i, S i → read b (v i) = read b q
  have mem : d ∈ A := mem_filter.mpr ⟨mem_univ _,nz,fun i si =>
    (flat i si).trans (contains _ _ flat).symm⟩
  obtain ⟨b,hb,least⟩ := A.exists_min_image (fun u => (supp u).card) ⟨d,mem⟩
  obtain ⟨ne,zero⟩ := (mem_filter.mp hb).2
  obtain ⟨j,hj⟩ : ∃ i, read b (v i) ≠ read b q := by
    by_contra! E
    exact ne (hw.span hv fresh (c:=read b q) (fun i _ => E i))
  let t := w j / h j
  obtain ⟨c,a,ha⟩ := (hw.sub kill t).action hv kill full b
  have inherit (i) (hi : read b (v i) = read b q) : read a (v i) = -c := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact (mul_eq_zero.mp (by rw [ha,hi,sub_self,mul_zero])).resolve_left (full i)
  have old (i) (si : S i) := inherit i (zero i si)
  have atq := contains _ _ old
  have nonzero : a ≠ 0 := by
    intro eq
    have hc : c = 0 := by simpa [eq,read] using atq.symm
    apply ne
    apply hw.ratio_span hv fresh kill t (c:=read b q)
    intro i
    rw [← ha]
    simp [hc,eq,read]
  have mem' : a ∈ A := mem_filter.mpr ⟨mem_univ _,nonzero,fun i si =>
    (old i si).trans atq.symm⟩
  have strict : supp a ⊂ supp b := by
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,fun bad =>
      (mem_filter.mp hi).2 ((inherit i bad).trans atq.symm)⟩,?_⟩
    intro sub
    have aj : c + read a (v j) = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (full j)
      rw [ha]
      simp [t,div_mul_cancel₀ _ (full j)]
    apply (mem_filter.mp (sub (show j ∈ supp b from mem_filter.mpr ⟨mem_univ _,hj⟩))).2
    rw [atq]
    exact eq_neg_of_add_eq_zero_right aj
  exact (card_lt_card strict).not_ge (least a mem')

assert_kernel_only Eval.distinct
assert_kernel_only Eval.spans_all
#print axioms Zakharov.Lattice.Narrow.Ratio.Eval.spans_all
end Zakharov.Lattice.Narrow.Ratio

namespace Zakharov.Lattice.Narrow.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 3} {q : Space p 3} {w h : ι → ZMod p}

theorem full_support (hv : Hollow p v) (kill : Kills v h 3) (ne : h ≠ 0) (i : ι) :
    h i ≠ 0 := fun eq => ne (funext (Zakharov.Ratio.unique_zero hv kill eq))

theorem Eval.four (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 3) (ne : h ≠ 0) (S : Finset ι)
    (contains : ∀ b c, (∀ i ∈ S, read b (v i) = c) → read b q = c) : 4 ≤ S.card := by
  let F (a : ZMod p × Space p 3) (i : ↥S) := read a.2 (v i.val) - a.1
  have inj : Function.Injective F := by
    rintro ⟨c,b⟩ ⟨e,d⟩ eq
    have fld (i) (hi : i ∈ S) : read (b-d) (v i) = c-e := by
      have E : read b (v i) - c = read d (v i) - e := congrFun eq ⟨i,hi⟩
      rw [show read (b-d) (v i) = read b (v i) - read d (v i) by
        simp only [read,Pi.sub_apply,sub_mul,sum_sub_distrib]]
      rw [←sub_add_cancel (read b (v i)) c,E]
      ring
    have same := hw.spans_all hv fresh kill (full_support hv kill ne) (· ∈ S) contains fld
    have C := contains _ _ fld
    rw [same] at C
    have ce : c = e := sub_eq_zero.mp (by simpa [read] using C.symm)
    exact Prod.ext ce (sub_eq_zero.mp same)
  have le := Fintype.card_le_of_injective _ inj
  simp only [Space,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
    ZMod.card,←pow_succ'] at le
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le

theorem Eval.no_midpoint (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 3) (ne : h ≠ 0) (i j : ι) (t : ZMod p)
    (line : ∀ k, q k = t * v i k + (1-t) * v j k) : False := by
  have bound : 4 ≤ ({i,j} : Finset ι).card := by
    apply hw.four hv fresh kill ne
    intro b c hs
    have hi := hs i (by simp)
    have hj := hs j (by simp)
    unfold read at hi hj ⊢
    simp only [line,mul_add,mul_left_comm (b _) t,mul_left_comm (b _) (1-t),
      sum_add_distrib,←mul_sum,hi,hj]
    ring
  have le := card_insert_le i ({j} : Finset ι)
  rw [card_singleton] at le
  omega

theorem Eval.ratio_injective (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 3) (ne : h ≠ 0) : Function.Injective (fun i => w i / h i) := by
  intro i j eq
  have full := full_support hv kill ne
  apply hw.distinct hv fresh kill full (w i / h i)
  · rw [div_mul_cancel₀ _ (full i)]
  · change w i / h i = w j / h j at eq
    rw [eq,div_mul_cancel₀ _ (full j)]

assert_kernel_only Eval.four
assert_kernel_only Eval.no_midpoint
assert_kernel_only Eval.ratio_injective
#print axioms Zakharov.Lattice.Narrow.Ratio.Eval.no_midpoint
#print axioms Zakharov.Lattice.Narrow.Ratio.Eval.ratio_injective
end Zakharov.Lattice.Narrow.Ratio
