import TetraStereo.Combinatorics.LeapRailIndependent

/-! # Distinct conjugates of sums of scalar and squared observations

A sign change supported on a single ring leaves all other terms of a
putative collision unchanged. Subtraction isolates the effect at that ring.
Three such differences recover the two relative component signs.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
noncomputable section

theorem signed_inj {x : ℝ} (h : x ≠ 0) : Function.Injective (fun b => signed b x) := by
  intro b c e
  cases b <;> cases c <;> simp [signed] at e ⊢ <;> exact h (by linarith)

theorem Conj.signed_swap {ι : Type} {p : ι → ℕ} {f : ι → Bool} {x : ℝ} {b : Bool}
    (h : Conj p f x (signed b x)) (d : Bool) :
    Conj p f (signed d x) (signed b (signed d x)) := by
  cases d
  · exact h
  cases b <;> simpa [signed] using h.neg

variable {ι : Type} [Fintype ι]

private theorem sum_change {u v a b : ι → ℝ} (i : ι)
    (e : ∑ j, u j = ∑ j, v j) (h : ∑ j, a j = ∑ j, b j)
    (k : ∀ j, j ≠ i → a j = u j ∧ b j = v j) : a i - u i = b i - v i := by
  classical
  have t := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ u t,← Finset.add_sum_erase _ v t] at e
  rw [← Finset.add_sum_erase _ a t,← Finset.add_sum_erase _ b t] at h
  have l : ∑ j ∈ Finset.univ.erase i, a j = ∑ j ∈ Finset.univ.erase i, u j :=
    Finset.sum_congr rfl fun j hj => (k j (Finset.mem_erase.mp hj).1).1
  have r : ∑ j ∈ Finset.univ.erase i, b j = ∑ j ∈ Finset.univ.erase i, v j :=
    Finset.sum_congr rfl fun j hj => (k j (Finset.mem_erase.mp hj).1).2
  rw [l,r] at h
  linarith

theorem sum_root_lower (t : ι → ℝ) (F : Flips t) (nz : ∀ i, t i ≠ 0) :
    2 ^ Fintype.card ι ≤ (minpoly ℚ (∑ i, t i)).natDegree := by
  classical
  let u (s : ι → Bool) (i : ι) := signed (s i) (t i)
  have one : Function.Injective (fun s => ∑ i, u s i) := by
    intro a b e
    funext i
    let flip := fun j => decide (j = i)
    obtain ⟨g,h⟩ := F.run flip
    let r (s : ι → Bool) (j : ι) := signed (flip j) (u s j)
    have c (s : ι → Bool) : Conj F.p g (∑ j, u s j) (∑ j, r s j) :=
      Conj.sum _ fun j _ => (h j).signed_swap (s j)
    have k := sum_change (u := u a) (v := u b) (a := r a) (b := r b) i e
      (((c a).eq (c b) F.prime F.inj).mp e) (fun j hj => by simp [r,flip,hj,signed])
    have d : -u a i - u a i = -u b i - u b i := by simpa [r,flip,signed] using k
    exact signed_inj (nz i) (show u a i = u b i by linarith)
  have p : ∀ s, ∃ g, Conj F.p g (∑ i, t i) (∑ i, u s i) := by
    intro s
    obtain ⟨g,h⟩ := F.run s
    exact ⟨g,Conj.sum _ fun i _ => h i⟩
  simpa using conjugate_bound F.prime F.inj _ one p

def probeSq (a : Fin 3 → ℚ) (w : ℚ) (t : Fin 3 → ℝ) : ℝ :=
  (w:ℝ) * ((a 0:ℝ)*t 0 + (a 1:ℝ)*t 1 + (a 2:ℝ)*t 2)^2

theorem Conj.probeSq {J : Type} {p : J → ℕ} {f : J → Bool} {x y : Fin 3 → ℝ}
    (a : Fin 3 → ℚ) (w : ℚ) (h : ∀ j, Conj p f (x j) (y j)) :
    Conj p f (Rail.probeSq a w x) (Rail.probeSq a w y) :=
  (Conj.const w).mul ((((Conj.const (a 0)).mul (h 0)).add
    ((Conj.const (a 1)).mul (h 1)) |>.add ((Conj.const (a 2)).mul (h 2))).pow 2)

def chooseSign (s : Bool × Bool) : Fin 3 → Bool := ![false,s.1,s.2]
def version (t : Fin 3 → ℝ) (s : Bool × Bool) (j : Fin 3) := signed (chooseSign s j) (t j)
def alter (v : Fin 3 → ℝ) (f : Fin 3 → Bool) (j : Fin 3) := signed (f j) (v j)

set_option maxHeartbeats 600000 in
private theorem recover_pair (a : Fin 3 → ℚ) (w : ℚ) (t : Fin 3 → ℝ)
    (ha : ∀ j, a j ≠ 0) (hw : w ≠ 0) (ht : ∀ j, t j ≠ 0)
    (s r : Bool × Bool)
    (h : ∀ f, probeSq a w (alter (version t s) f) - probeSq a w (version t s) =
      probeSq a w (alter (version t r) f) - probeSq a w (version t r)) :
    s = r := by
  have l := h ![true,false,false]
  have m := h ![false,true,false]
  have n := h ![false,false,true]
  have base : version t s 0 = t 0 := rfl
  have base' : version t r 0 = t 0 := rfl
  simp [probeSq,alter,Matrix.cons_val_two,
    signed,base,base'] at l m n
  have ne (k : Fin 3) : (8:ℝ)*w*a 0*t 0*a k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Rat.cast_ne_zero.mpr hw)) (Rat.cast_ne_zero.mpr (ha 0))) (ht 0))
      (Rat.cast_ne_zero.mpr (ha k))
  apply Prod.ext
  · apply signed_inj (ht 1)
    change version t s 1 = version t r 1
    apply mul_left_cancel₀ (ne 1)
    linear_combination -l - m + n
  · apply signed_inj (ht 2)
    change version t s 2 = version t r 2
    apply mul_left_cancel₀ (ne 2)
    linear_combination -l + m - n

theorem sum_probe_lower (t : ι → Fin 3 → ℝ)
    (F : Flips (fun z : ι × Fin 3 => t z.1 z.2))
    (a : ι → Fin 3 → ℚ) (w : ι → ℚ)
    (ha : ∀ i j, a i j ≠ 0) (hw : ∀ i, w i ≠ 0) (ht : ∀ i j, t i j ≠ 0) :
    4 ^ Fintype.card ι ≤ (minpoly ℚ (∑ i, probeSq (a i) (w i) (t i))).natDegree := by
  classical
  let u (s : ι → Bool × Bool) (i : ι) := probeSq (a i) (w i) (version (t i) (s i))
  have one : Function.Injective (fun s => ∑ i, u s i) := by
    intro s r e
    funext i
    apply recover_pair (a i) (w i) (t i) (ha i) (hw i) (ht i)
    intro f
    let flip (k : ι) : Fin 3 → Bool := if k = i then f else fun _ => false
    obtain ⟨g,h⟩ := F.run (fun z => flip z.1 z.2)
    let v (s : ι → Bool × Bool) (k : ι) :=
      probeSq (a k) (w k) (alter (version (t k) (s k)) (flip k))
    have c (s : ι → Bool × Bool) : Conj F.p g (∑ k, u s k) (∑ k, v s k) :=
      Conj.sum _ fun k _ => Conj.probeSq _ _ fun j =>
        (h (k,j)).signed_swap (chooseSign (s k) j)
    have hfix (k : ι) (hk : k ≠ i) : v s k = u s k ∧ v r k = u r k := by
      simp [v,u,flip,hk,alter,signed,probeSq]
    have z := sum_change (u := u s) (v := u r) (a := v s) (b := v r) i e
      (((c s).eq (c r) F.prime F.inj).mp e) hfix
    simpa [v,u,flip] using z
  have p : ∀ s, ∃ g, Conj F.p g (∑ i, probeSq (a i) (w i) (t i)) (∑ i, u s i) := by
    intro s
    obtain ⟨g,h⟩ := F.run (fun z => chooseSign (s z.1) z.2)
    exact ⟨g,Conj.sum _ fun i _ => Conj.probeSq _ _ fun j => h (i,j)⟩
  simpa using conjugate_bound F.prime F.inj _ one p

assert_kernel_only sum_root_lower
assert_kernel_only sum_probe_lower
end
end TetraStereo.Combinatorics.Universal.Rail
