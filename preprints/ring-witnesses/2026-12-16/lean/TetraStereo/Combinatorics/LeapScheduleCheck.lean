import TetraStereo.Combinatorics.UniversalRecoverSchedules

/-!
# A finite verifier for fixed reading schedules on 210 sites

Fix the shorter word. Each residue of the longer period contributes one
of two mismatch counts. Add the independent minima, then force one bit
value to occur somewhere. Either choice of the forced value is sound
because the longer word must be nonconstant.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Schedule
open Finset Sparse Reading
variable {p q d : ℕ}

def atSite (p q t j : ℕ) (xs : List ℕ) (b : Bool) : ℕ :=
  (xs.filter (fun i => i%q == j)).countP fun i => t.testBit (i%p) != b

def base (p q t : ℕ) (xs : List ℕ) (j : ℕ) :=
  min (atSite p q t j xs false) (atSite p q t j xs true)

def force (p q t d : ℕ) (xs : List ℕ) (b : Bool) :=
  let m := base p q t xs
  let s := ((List.range q).map m).sum
  (List.range q).all fun j => decide (d + m j ≤ s + atSite p q t j xs b)

def test (p q d : ℕ) (xs : List ℕ) : Bool :=
  (List.range (2^p)).all fun t =>
    t == 0 || t+1 == 2^p || force p q t d xs false || force p q t d xs true

def good (d : ℕ) (xs : List ℕ) := test 2 3 d xs && test 2 5 d xs && test 2 7 d xs &&
  test 3 5 d xs && test 3 7 d xs && test 5 7 d xs

theorem encode (u : Fin p → Bool) : ∃ t < 2^p, ∀ i : Fin p, t.testBit i.val = u i := by
  induction p with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ p ih =>
    obtain ⟨t,lt,e⟩ := ih fun i => u i.succ
    refine ⟨Nat.bit (u 0) t,?_,?_⟩
    · rw [pow_succ]
      cases u 0 <;> simp [Nat.bit] <;> omega
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => rw [Fin.val_succ,Nat.testBit_add_one,Nat.bit_div_two]; exact e i

theorem count_as_card {α : Type} (l : List α) (f : α → Bool) :
    l.countP f = (univ.filter (fun i : Fin l.length => f (l.get i))).card := by
  have e := List.countP_map (f := l.get) (p := f) (l := List.finRange l.length)
  rw [← List.ofFn_eq_map,List.ofFn_get] at e
  rw [e,List.countP_eq_length_filter,← List.toFinset_card_of_nodup
    ((List.nodup_finRange _).filter _),List.toFinset_filter]
  have u : (List.finRange l.length).toFinset = univ := by
    ext
    simp
  rw [u]
  rfl

theorem split_count [NeZero p] [NeZero q] (xs : List ℕ)
    (u : Fin p → Bool) (v : Fin q → Bool) {t : ℕ}
    (enc : ∀ i : Fin p, t.testBit i.val = u i) :
    (univ.filter (fun i => u (project xs.get p i) ≠ v (project xs.get q i))).card =
      ∑ j : Fin q, atSite p q t j.val xs (v j) := by
  rw [← block_sum (project xs.get q)]
  apply Finset.sum_congr rfl
  intro j _
  rw [atSite,List.countP_filter,count_as_card]
  congr 1
  ext i
  have e : t.testBit (xs.get i % p) = u (project xs.get p i) := enc (project xs.get p i)
  have f : (xs.get i % q = j.val) ↔ project xs.get q i = j := by rw [Fin.ext_iff]; rfl
  simp only [mem_inter,mem_fiber,mem_filter,mem_univ,true_and,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,e,f]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨by rwa [← r],r⟩
  rintro ⟨h,r⟩
  exact ⟨r,by rwa [r]⟩

theorem force_bound {t : ℕ} {xs : List ℕ} {b : Bool} (check : force p q t d xs b = true)
    (v : Fin q → Bool) (varies : ∃ i j, v i ≠ v j) :
    d ≤ ∑ j : Fin q, atSite p q t j.val xs (v j) := by
  obtain ⟨j,e⟩ : ∃ j, v j = b := by
    obtain ⟨i,j,h⟩ := varies
    by_cases eq : v i = b
    · exact ⟨i,eq⟩
    exact ⟨j,by cases b <;> cases hi : v i <;> cases hj : v j <;> simp_all⟩
  let m := base p q t xs
  let f := fun k : Fin q => atSite p q t k.val xs (v k)
  have dl : d + m j.val ≤ ((List.range q).map m).sum + atSite p q t j.val xs b :=
    of_decide_eq_true (List.all_eq_true.mp check j.val (List.mem_range.mpr j.isLt))
  rw [← List.sum_toFinset m List.nodup_range,List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range m,← sum_erase_add _ _ (mem_univ j),← e] at dl
  have sm : ∑ k ∈ univ.erase j, m k.val ≤ ∑ k ∈ univ.erase j, f k := by
    apply Finset.sum_le_sum
    intro k _
    unfold m base f
    cases v k
    · exact min_le_left _ _
    exact min_le_right _ _
  change d ≤ ∑ k : Fin q, f k
  change d + m j.val ≤ _ + f j at dl
  rw [← sum_erase_add _ _ (mem_univ j)]
  omega

theorem separates [NeZero p] [NeZero q] {xs : List ℕ} (check : test p q d xs = true) :
    Separates d (project xs.get p) (project xs.get q) := by
  rintro u v ⟨i,j,ne⟩ hv
  obtain ⟨t,lt,e⟩ := encode u
  have mask := List.all_eq_true.mp check t (List.mem_range.mpr lt)
  have nz : t ≠ 0 := by
    intro h
    exact ne (by simp [← e,h])
  have nf : t+1 ≠ 2^p := by
    intro h
    have ht : t = 2^p-1 := by omega
    have l (k : Fin p) : u k = true := by
      rw [← e,ht,Nat.testBit_two_pow_sub_one,decide_eq_true k.isLt]
    exact ne ((l i).trans (l j).symm)
  rw [split_count xs u v e]
  simp only [Bool.or_eq_true,beq_iff_eq,nz,nf,false_or] at mask
  exact mask.elim (fun h => force_bound h v hv) (fun h => force_bound h v hv)

theorem design {xs : List ℕ} (check : good d xs = true) : Design 210 d xs.get := by
  simp only [good,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨⟨h23,h25⟩,h27⟩,h35⟩,h37⟩,h57⟩ := check
  intro p q _ _ hp pn hq qn lt
  have pp := prime_210 hp pn
  have qq := prime_210 hq qn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pp qq
  rcases pp with rfl|rfl|rfl|rfl <;> rcases qq with rfl|rfl|rfl|rfl <;>
    first | omega | apply separates; assumption

def certified (m d : ℕ) (xs : List ℕ) : Prop :=
  xs.length = m ∧ xs.IsChain (· < ·) ∧ xs.all (· < 210) = true ∧ good d xs = true

instance (m d : ℕ) (xs : List ℕ) : Decidable (certified m d xs) := by
  unfold certified
  infer_instance

def Possible (d m : ℕ) := ∃ L : Fin m → ℕ, Design 210 d L ∧ Function.Injective L ∧ ∀ i, L i < 210

theorem possible {m : ℕ} {xs : List ℕ} (h : certified m d xs) : Possible d m := by
  obtain ⟨rfl,ord,cap,g⟩ := h
  exact ⟨xs.get,design g,fun _ _ => ord.pairwise.nodup.get_inj_iff.mp,
    fun i => of_decide_eq_true (List.all_eq_true.mp cap _ (xs.get_mem i))⟩

assert_kernel_only encode
assert_kernel_only count_as_card
assert_kernel_only split_count
assert_kernel_only force_bound
assert_kernel_only separates
assert_kernel_only design
assert_kernel_only possible
end TetraStereo.Combinatorics.Universal.Recover.Schedule
