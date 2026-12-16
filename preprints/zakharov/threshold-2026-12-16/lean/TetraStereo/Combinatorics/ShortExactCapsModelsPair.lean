import TetraStereo.Combinatorics.ShortExactCapsModelsRows
import TetraStereo.Combinatorics.GeoPairAll
import TetraStereo.Combinatorics.GeoReducedBalance

/-!
# Adjacent occupied faces in the side-three simplex

The certificates for pairs of facet masks use only point, line and
plane bounds. Applying them to the local chart shows that every
occupied common edge has at least one intrinsic adjacent facet.
-/
namespace Zakharov.Transport
open Finset Last Ten Small Face Family.Tetra
open scoped Classical
variable {m : ℕ} {P : Configuration (Fin m) 3} {S : Finset (Fin m)}
    {a b c d : I}

theorem intrinsic_of_comparison (w : Comparison (Fin m))
    (hs : ∀ i, i ∈ S ↔ w.imageSupport i)
    (hw : ∀ j, w.agrees (fun i => P i j)) : Plane.Intrinsic P S := by
  have onS : w.On (fun i => i ∈ S) := fun i => (hs _).mpr ⟨i,rfl⟩
  let W : Comparison S :=
    { len := w.len
      left := fun i => ⟨w.left i,onS i⟩
      mixed := by
        obtain ⟨i,j,h⟩ := w.mixed
        exact ⟨i,j,fun e => h (congrArg Subtype.val e)⟩
      terms := w.terms
      right := fun i => ⟨w.right i,onS.right_mem i⟩
      support := by
        intro i
        obtain ⟨j,h⟩ := w.support i
        exact ⟨j,Subtype.ext h⟩
      coeff := w.coeff
      mass := w.mass }
  have surj : Function.Surjective W.left := by
    intro i
    obtain ⟨j,hj⟩ := (hs _).mp i.property
    exact ⟨j,Subtype.ext hj⟩
  let A : Matrix (Option (Fin 3)) S ℤ := Matrix.of fun j i => j.elim 1 (P i.val)
  have af (j) : Short.affine (fun (i : S) k => (P i.val k : ℚ)) (A.row j) := by
    cases j with
    | none => exact Short.affine_one _
    | some j => exact ⟨0,fun l => if l = j then 1 else 0,by simp [A,Matrix.row]⟩
  obtain ⟨v,pos,one,avg⟩ := ShortTarget.rational A (fun i : S => P i.val) af W surj hw
  refine ⟨v,pos,one,?_⟩
  rintro r ⟨k,u,hu⟩
  apply avg
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun j => j.elim k u,?_⟩
  funext i
  simpa [A,Matrix.row,sum_apply,Fintype.sum_option] using (hu i).symm

theorem bary_total (x : Ten.Point) : ∑ i, bary x i = 3 := by
  rw [Fin.sum_univ_succ]
  simp [bary]

theorem bary_bounds (mem : ∀ i, P i ∈ model7) (i : Fin m) (j : I) :
    0 ≤ bary (P i) j ∧ bary (P i) j < 4 := by
  have cert : model7.all (fun p => decide (∀ j, 0 ≤ bary p j ∧ bary p j < 4)) := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert _ (mem i)) j

private theorem axis_eq (x : Ten.Point) (hd : Distinct a b c d) (j : Fin 3) :
    x j = 3 * (if j.succ = c then 1 else 0) +
      ((if j.succ = a then 1 else 0) - (if j.succ = c then 1 else 0)) * bary x a +
      ((if j.succ = b then 1 else 0) - (if j.succ = c then 1 else 0)) * bary x b +
      ((if j.succ = d then 1 else 0) - (if j.succ = c then 1 else 0)) * bary x d := by
  have e := order_sum hd (fun k => if j.succ = k then bary x k else 0)
  have t := bary_total x
  rw [order_sum hd] at t
  have v : (if j.succ = a then bary x a else 0) + (if j.succ = b then bary x b else 0) +
      (if j.succ = c then bary x c else 0) + (if j.succ = d then bary x d else 0) = x j := by
    rw [← e]
    simp [bary]
  rw [← v]
  simp only [sub_mul,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero]
  by_cases h : j.succ = c <;> simp only [h,if_true,if_false] <;> omega

private theorem axes (hd : Distinct a b c d) (j : Fin 3) :
    ∃ k : ℤ, ∃ v : Fin 2 → ℤ, ∀ i, bary (P i) d = 0 →
      P i j = k + ∑ l, v l * ![bary (P i) a,bary (P i) b] l := by
  let h (l : I) : ℤ := if j.succ = l then 1 else 0
  refine ⟨3 * h c,![h a - h c,h b - h c],fun i hi => ?_⟩
  simpa only [h,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hi,
    mul_zero,add_zero,add_assoc] using axis_eq (P i) hd j

theorem simplex_plane (d : I) :
    Plane.InPlane P (univ.filter fun i => bary (P i) d = 0) := by
  have choose : ∀ d : I, ∃ a b c, Distinct a b c d := by decide +kernel
  obtain ⟨a,b,c,hd⟩ := choose d
  refine ⟨fun i => ![bary (P i) a,bary (P i) b],fun j => ?_⟩
  obtain ⟨k,v,eq⟩ := axes (P:=P) hd j
  exact ⟨k,v,fun i hi => eq i (mem_filter.mp hi).2⟩

private theorem encode (t : Finset ℕ) :
    ∃ g : ℕ, ∀ i, g.testBit i = true ↔ i ∈ t := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨g,h⟩ := ih
    refine ⟨2^a ||| g,fun i => ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,h,mem_insert]
    rw [eq_comm (a:=a) (b:=i)]

private theorem avoiding (hd : Distinct a b c d)
    (u : Fin m → I → Fin 4) (eq : ∀ i j, ((u i j).val : ℤ) = bary (P i) j)
    (bad : ¬ Plane.Intrinsic P (univ.filter fun i => bary (P i) d = 0)) :
    ∃ M ∈ Pair.masks, ∀ i, bary (P i) d = 0 → M.testBit (Pair.idx (u i a) (u i b)) = true := by
  let F (i) := bary (P i) d = 0
  have tot (i) (hi : F i) : (u i a).val + (u i b).val + (u i c).val = 3 := by
    have t := bary_total (P i)
    rw [order_sum hd,show bary (P i) d = 0 from hi,add_zero] at t
    rw [← eq,← eq,← eq] at t
    exact_mod_cast t
  let D := (univ.filter F).image fun i => Pair.idx (u i a) (u i b)
  obtain ⟨g,hg⟩ := encode D
  have bit (j : ℕ) (hj : j < 10) : (g % 1024).testBit j = true ↔ j ∈ D := by
    change (g % 2^10).testBit j = true ↔ j ∈ D
    simp only [Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,hg]
  have nogood : ¬ Family.Tetra.Good (g % 1024) := by
    intro good
    let X : Configuration (Fin m) 2 := fun i => ![bary (P i) a,bary (P i) b]
    have occ (j : Fin 10) (hj : (g % 1024).testBit j) :
        ∃ i : Subtype F, X i.val 0 - 1 = Remedy.dx j ∧ X i.val 1 - 1 = Remedy.dy j := by
      obtain ⟨i,hi,h⟩ := mem_image.mp ((bit _ j.isLt).mp hj)
      have f := (mem_filter.mp hi).2
      have e := (Pair.index_ok _ _ _ (tot i f)).2
      rw [h] at e
      refine ⟨⟨i,f⟩,?_,?_⟩
      · change bary (P i) a - 1 = _
        rw [← eq,Remedy.dx,e]
      · change bary (P i) b - 1 = _
        rw [← eq,Remedy.dy,e]
    obtain ⟨w,he,hw⟩ := Remedy.balance F X (fun i => (u i a).val)
      (fun i => (u i b).val) (fun i => (u i c).val) tot
      (fun i => (eq i a).symm) (fun i => (eq i b).symm) good occ
    have onF : w.On F := by rw [← he]; exact fun i => ⟨i,rfl⟩
    apply bad
    apply intrinsic_of_comparison w (fun i => by simp [he,F])
    intro j
    obtain ⟨k,v,e⟩ := axes (P:=P) hd j
    exact Generated.agrees (X:=X) ⟨1,k,one_ne_zero,v,fun i hi => by rw [one_mul]; exact e i hi⟩
      onF hw
  obtain ⟨M,hM,sub⟩ := Pair.extend _ (Nat.mod_lt _ (by decide)) nogood
  refine ⟨M,hM,fun i hi => sub _ ?_⟩
  rw [bit _ (Pair.index_ok _ _ _ (tot i hi)).1]
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)

private theorem cost_le (ts : List Cover.Ticket) (x y : ℕ) (h : x ≤ y) :
    Cover.cost x ts ≤ Cover.cost y ts := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    refine Nat.add_le_add (show t.cost x ≤ t.cost y from ?_) ih
    apply Nat.mul_le_mul_left
    unfold Cover.Ticket.cap
    split_ifs <;> first | exact h | exact le_rfl

theorem pair_intrinsic (lo : 42 < m) (large : 2 * L 4 < m)
    (hg : Flats (fun j i => P i j)) (mem : ∀ i, P i ∈ model7) (ne : d ≠ c)
    (occ : ∃ i, bary (P i) d = 0 ∧ bary (P i) c = 0) :
    Plane.Intrinsic P (univ.filter fun i => bary (P i) d = 0) ∨
    Plane.Intrinsic P (univ.filter fun i => bary (P i) c = 0) := by
  have choose : ∀ c d : I, d ≠ c → ∃ a b, Distinct a b c d := by decide +kernel
  obtain ⟨a,b,hd⟩ := choose c d ne
  have rev : Distinct a b d c := by unfold Distinct at *; tauto
  let u (i : Fin m) (j : I) : Fin 4 := ⟨(bary (P i) j).toNat,by
    have := bary_bounds mem i j
    omega⟩
  have eq (i j) : ((u i j).val : ℤ) = bary (P i) j := Int.toNat_of_nonneg (bary_bounds mem i j).1
  by_contra! bad
  obtain ⟨M,hM,pm⟩ := avoiding hd u eq bad.1
  obtain ⟨N,hN,pn⟩ := avoiding rev u eq bad.2
  have sub (i) : (u i a).val + (u i b).val + (u i c).val ≤ 3 ∧
      Pair.allowed M N (u i a) (u i b) (u i c) := by
    have t := bary_total (P i)
    rw [order_sum hd,←eq,←eq,←eq,←eq] at t
    simp only [Pair.allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨by omega,or_iff_not_imp_left.mpr fun h => pm i (by rw [←eq]; omega),
      or_iff_not_imp_left.mpr fun h => pn i (by rw [←eq]; omega)⟩
  have ex : ¬ Pair.EmptyEdge M N := by
    intro empty
    obtain ⟨i,id,ic⟩ := occ
    have v := (sub i).2
    have t := bary_total (P i)
    rw [order_sum hd,id,ic,←eq,←eq] at t
    have : (u i c).val = 0 := by have := eq i c; omega
    rw [this,empty _ _ (by omega)] at v
    contradiction
  obtain ⟨k,ts,h⟩ := (Pair.checked hM hN).resolve_left ex
  simp only [Pair.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨good,hk,hcost,slope⟩,hw⟩ := h
  let Y : Configuration (Fin m) 3 := fun i =>
    ![((u i a).val : ℤ),(u i b).val,(u i c).val]
  have pull (j) : Generated Y (fun _ => True) (fun i => P i j) := by
    let h (l : I) : ℤ := if j.succ = l then 1 else 0
    refine ⟨1,3 * h d,one_ne_zero,![h a - h d,h b - h d,h c - h d],fun i _ => ?_⟩
    simpa [h,Fin.sum_univ_succ,Y,eq,add_assoc] using axis_eq (P i) rev j
  let r := L 4 - 21
  have small : 42 + r < m := by unfold r; omega
  apply (Nat.mul_lt_mul_of_pos_right small hk).not_ge
  calc
    m * k = ∑ _ : Fin m, k := by simp
    _ ≤ ∑ i, Cover.weight (Y i) ts := sum_le_sum fun i _ => hw _ _ _ (sub i).1 (sub i).2
    _ ≤ Cover.cost (L 4) ts := hg.total pull ts good
    _ ≤ Cover.cost (21+r) ts := cost_le ts _ _ (by unfold r; omega)
    _ = Cover.cost 21 ts + Pair.slope ts * r := Pair.cost_step ts r good
    _ ≤ 42*k + k*r := Nat.add_le_add hcost (Nat.mul_le_mul_right r slope)
    _ = _ := by ring

assert_kernel_only intrinsic_of_comparison
assert_kernel_only simplex_plane
assert_kernel_only pair_intrinsic
#print axioms Zakharov.Transport.pair_intrinsic
end Zakharov.Transport
