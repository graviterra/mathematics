import TetraStereo.Combinatorics.LeapFeedbackSweep

/-! # Exact remaining depth after a first disagreement

Every surviving period admits a mixed block giving the entire observed
prefix. A leaf count therefore bounds the continuation even for trees
which can use the whole prefix. The matching upper bound uses CRT probes
and excludes all already-read sites.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback

open Tree Finset

variable {n p q r j : ℕ} {S : Finset ℕ} {x : ℕ → Bool}

variable {u v k : ℕ} {c : Bool}

def answers : Tree → Finset ℕ
  | leaf a => {a}
  | ask _ a b => answers a ∪ answers b

theorem answer_count (t : Tree) : (answers t).card ≤ 2^(depth t) := by
  induction t with
  | leaf => simp [answers,depth]
  | ask i a b ha hb =>
    rw [answers,depth,Nat.add_comm 1,pow_succ,Nat.mul_two]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))))

theorem readout_mem (t : Tree) (x : ℕ → Bool) : readout x t ∈ answers t := by
  induction t with
  | leaf => simp [answers,readout]
  | ask i a b ha hb =>
    rw [readout,answers,mem_union]
    split
    · exact Or.inr hb
    exact Or.inl ha

theorem depth_bound {t : Tree} (d : depth t ≤ k)
    (all : ∀ r ∈ S, ∃ x : ℕ → Bool, readout x t = r) : S.card ≤ 2^k := by
  have sub : S ⊆ answers t := by
    intro r hr
    obtain ⟨x,rfl⟩ := all r hr
    exact readout_mem t x
  exact (card_le_card sub).trans ((answer_count _).trans
    (Nat.pow_le_pow_right (by decide) d))

theorem mixed_of_contrast (period : ∀ i, x i = x (i % r)) (hr : 0 < r)
    (diff : x u ≠ x v) : Word r x := by
  obtain ⟨a,b,ta,fb⟩ : ∃ a b, x a = true ∧ x b = false := by
    cases e : x u
    · exact ⟨v,u,by simpa [e] using Bool.eq_not_of_ne diff.symm,e⟩
    exact ⟨u,v,e,by simpa [e] using Bool.eq_not_of_ne diff.symm⟩
  have yes := (period a).symm.trans ta
  have no := (period b).symm.trans fb
  have sub : (range r).filter (fun i => x i = true) ⊂ range r := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    have z := (mem_filter.mp (h (mem_range.mpr (Nat.mod_lt b hr)))).2
    rw [no] at z
    contradiction
  exact ⟨period,card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hr),yes⟩⟩,
    by simpa [weight] using card_lt_card sub⟩

def witness (r v : ℕ) (c : Bool) (i : ℕ) :=
  if i % r = v % r then !c else c

theorem witness_spec (hr : 0 < r) (ne : u % r ≠ v % r) (c : Bool) :
    Word r (witness r v c) ∧ witness r v c u = c ∧ witness r v c v ≠ c := by
  have l : witness r v c u = c := by simp [witness,ne]
  have h : witness r v c v ≠ c := by simp [witness]
  exact ⟨mixed_of_contrast (fun i => by simp [witness]) hr
    (u := u) (v := v) (by rw [l];exact Ne.symm h),l,h⟩

/-- The conditional optimum counts exactly the candidates consistent
with the two different observed signs. The previous reads are not repeated. -/
theorem contrast_iff (hn : 0 < n) (sub : S ⊆ n.primeFactors) (u v : ℕ) (c : Bool) (k : ℕ) :
    (∃ t, legal n [u,v] t = true ∧ depth t ≤ k ∧ Separates S u v c t) ↔
      (S.filter fun r => u % r ≠ v % r).card ≤ 2^k := by
  constructor
  · rintro ⟨t,_,d,e⟩
    apply depth_bound d
    intro r hr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    obtain ⟨w,l,h⟩ := witness_spec (Nat.prime_of_mem_primeFactors (sub a)).pos b c
    exact ⟨_,e r a _ w l h⟩
  intro size
  obtain ⟨t,valid,d,e⟩ := after_contrast hn ((filter_subset _ _).trans sub) u v c size
  obtain ⟨t',l,d',eq⟩ := prune_aux valid [u,v] (fun i => if i = v then !c else c)
  refine ⟨t',l,d'.trans d,fun r hr x w a b => ?_⟩
  have ne : u % r ≠ v % r :=
    fun h => b (((w.1 v).trans (congrArg x h.symm)).trans ((w.1 u).symm.trans a))
  have diff : u ≠ v := fun h => ne (by rw [h])
  refine (eq x ?_).trans (e r (mem_filter.mpr ⟨hr,ne⟩) x w a b)
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · simp [diff,a]
  simpa using Bool.eq_not_of_ne b

def Prefix (q j : ℕ) (c : Bool) (x : ℕ → Bool) :=
  (∀ i < j, x (i*q) = c) ∧ x (j*q) ≠ c

def priorSites (q j : ℕ) := (List.range (j+1)).map (fun i => i*q)

theorem prefix_ref (hj : 0 < j) (pre : Prefix q j c x) : x 0 = c := by
  simpa using pre.1 0 hj

theorem prefix_cache (pre : Prefix q j c x) :
    Agrees (priorSites q j) (fun i => if i = j*q then !c else c) x := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  have l := List.mem_range.mp ha
  by_cases e : a*q = j*q
  · simp [e,Bool.eq_not_of_ne pre.2]
  simp only [if_neg e]
  exact pre.1 a (by have : a ≠ j := fun h => e (by rw [h]);omega)

/-- The candidate set after seeing j agreements followed by a contrast
has no additional restrictions from the arbitrary hidden block. -/
theorem prefix_iff (h : TopTwo n S p q) (hj : 0 < j) (c : Bool) :
    r ∈ remaining S j p ↔ r ∈ S ∧ ∃ x : ℕ → Bool, Word r x ∧ Prefix q j c x := by
  constructor
  · intro hr
    obtain ⟨a,jr,rp⟩ := mem_filter.mp hr
    have co := h.coprime a ((lt_of_le_of_lt rp h.lt).ne)
    have diff (i : ℕ) (lt : i < j) : (i*q) % r ≠ (j*q) % r := by
      intro eq
      have z : i % r = j % r :=
        Nat.ModEq.cancel_right_of_coprime co (show i*q ≡ j*q [MOD r] from eq)
      rw [Nat.mod_eq_of_lt (lt.trans jr),Nat.mod_eq_of_lt jr] at z
      exact lt.ne z
    obtain ⟨w,_,ne⟩ := witness_spec (by omega : 0 < r) (diff 0 hj) c
    exact ⟨a,_,w,fun i hi => by simp [witness,diff i hi],ne⟩
  rintro ⟨hr,x,w,pre⟩
  exact first_difference h hr w (prefix_ref hj pre) pre.1 pre.2

theorem prefix_depth_iff (h : TopTwo n S p q) (hj : 0 < j) (c : Bool) (k : ℕ) :
    (∃ t, legal n (priorSites q j) t = true ∧ depth t ≤ k ∧
      ∀ r ∈ S, ∀ x : ℕ → Bool, Word r x → Prefix q j c x → readout x t = r) ↔
      (remaining S j p).card ≤ 2^k := by
  constructor
  · rintro ⟨t,_,d,e⟩
    apply depth_bound d
    intro r hr
    obtain ⟨a,x,w,pre⟩ := (prefix_iff h hj c).mp hr
    exact ⟨x,e r a x w pre⟩
  intro size
  have sub : remaining S j p ⊆ n.primeFactors := (filter_subset _ _).trans h.sub
  obtain ⟨t,valid,d,e⟩ := after_contrast h.positive sub 0 (j*q) c size
  obtain ⟨t',l,d',eq⟩ := prune_aux valid (priorSites q j) (fun i => if i = j*q then !c else c)
  refine ⟨t',l,d'.trans d,fun r hr x w pre => ?_⟩
  exact (eq x (prefix_cache pre)).trans
    (e r ((prefix_iff h hj c).mpr ⟨hr,x,w,pre⟩) x w (prefix_ref hj pre) pre.2)

assert_kernel_only answer_count
assert_kernel_only depth_bound
assert_kernel_only witness_spec
assert_kernel_only contrast_iff
assert_kernel_only prefix_iff
assert_kernel_only prefix_depth_iff

end TetraStereo.Combinatorics.Universal.Recover.Adaptive.Feedback
