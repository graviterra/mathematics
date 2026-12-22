import TetraStereo.Gaussian.ScalarRealCalibration
import TetraStereo.Gaussian.ScalarMatrixRules

/-!
# Graviterra — bounding history cost by the coefficient spaces

A history may depend on a few vectors by a rational formula at every
length. If each vector belongs to a named set, the sum of their ranks
bounds the cost uniformly. The resulting affine lower bound holds at
all real prices, without rounding.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat ScalarTerms ScalarTable ScalarIteration

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {K A B C : Set (Unit → Space S)} {r q : ℝ}

section
variable {I : Type} [Fintype I]

theorem sum_bound {A B : Set (I → Space S)} (ha : Named A) (hb : Named B) :
    rank (plus A B) ≤ rank A + rank B := by
  have a : rank (plus A B) + rank (A ∩ B) = rank A + rank B :=
    modular (ranks S) ha hb
  rw [← a]
  exact le_add_of_nonneg_right (nonneg (ranks S) ((ambient S).alg.cap ha hb))

variable [Module ℚ (Space S)]

def thread (a : ℕ → ℚ) (n : ℕ) (K : Set (Unit → Space S)) :=
  ScalarMatrixRules.matrix (fun (j : Index n Unit) (_ : Unit) => a j.1.val) '' K

theorem has_thread (l : WithLinear D ℚ) (a : ℕ → ℚ) (n : ℕ) (hk : D.has K) :
    D.has (thread a n K) := ScalarMatrixRules.image l _ hk

theorem thread_bound (a : ℕ → ℚ) (n : ℕ) (hk : Named K) :
    rank (thread a n K) ≤ rank K := by
  let L (j : Index n Unit) (_ : Unit) := a j.1.val
  have h := ScalarMatrixRules.matrix_graph (Hat.linear S) L
  have e : rank K = rank (thread a n K) + rank (part (ScalarMatrixRules.matrix L) K) :=
    nullity (ranks S) h hk
  exact (le_add_of_nonneg_right (nonneg (ranks S) (part_has h hk))).trans_eq e.symm

theorem thread_mem (a : ℕ → ℚ) (n : ℕ) {x : Space S} (hx : (fun _ => x) ∈ K) :
    (fun j : Index n Unit => a j.1.val • x) ∈ thread a n K := by
  refine ⟨_,hx,?_⟩
  funext j
  rw [ScalarMatrixRules.matrix,Fintype.sum_unique]

end

variable (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (keep : Preserves D X)
include hd cl keep

theorem persistent_line (hk : Named K) (hq : 1 ≤ q)
    (h : ∀ n, ∃ P : Set (Index n Unit → Space S), D.has P ∧ rank P ≤ r ∧
      ∀ v ∈ K, column X v n ∈ P) :
    q * rank K - r ≤ History.curve D X q := by
  have e (n : ℕ) : rank (History.envelope D X K n) ≤ r := by
    obtain ⟨P,hp,m,a⟩ := h n
    exact (mono (ranks S) (hd (History.old hd cl _ _ _)) (hd hp) (History.minimal hp a)).trans m
  obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
  refine le_trans ?_ (History.minorant hd cl keep hk n hq)
  rw [History.value hd cl,charge,History.truncate hd cl]
  refine sub_le_sub le_rfl ((blend_le ht (e n) (e (n+1))).trans_eq ?_)
  rw [blend]
  ring

variable [Module ℚ (Space S)] (l : WithLinear D ℚ)
include l

theorem null_line (hk : D.has K) (hz : ∀ v ∈ K, X (v ()) = 0) (hq : 1 ≤ q) :
    (q-1) * rank K ≤ History.curve D X q := by
  rw [sub_mul,one_mul]
  apply persistent_line hd cl keep (hd hk) hq
  let a (i : ℕ) : ℚ := if i = 0 then 1 else 0
  intro n
  refine ⟨_,has_thread l a n hk,thread_bound a n (hd hk),?_⟩
  intro v hv
  have e : column X v n = (fun j : Index n Unit => a j.1.val • v ()) := by
    funext j
    change X^[j.1.val] (v ()) = a j.1.val • v ()
    cases j.1.val with
    | zero => simp [a]
    | succ i =>
      rw [iterate_succ_apply,hz v hv,iterate_fixed X.map_zero]
      simp only [a,Nat.succ_ne_zero,if_false]
      rw [← sub_self (1:ℚ),sub_smul,sub_self]
  rw [e]
  exact thread_mem a n (x := v ()) hv

theorem expansion_line (ha : D.has A) (hb : D.has B) (hc : D.has C)
    (h : ∀ x : Space S, ∃ z a b : Space S,
      (fun _ => z) ∈ A ∧ (fun _ => a) ∈ B ∧ (fun _ => b) ∈ C ∧
      ∀ n : ℕ, X^[n] x = (if n = 0 then z else 0) + a + (2:ℚ)^n • b)
    (hq : 1 ≤ q) : q - (rank A + rank B + rank C) ≤ History.curve D X q := by
  let K := (univ : Set (Unit → Space S))
  have e : rank K = 1 := by
    have m : rank K = (Fintype.card Unit : ℝ) := (ranks S).whole
    simpa using m
  refine (show q - (rank A + rank B + rank C) = q * rank K - (rank A + rank B + rank C)
    by rw [e,mul_one]).trans_le (persistent_line hd cl keep (ambient S).alg.full hq ?_)
  let d (i : ℕ) : ℚ := if i = 0 then 1 else 0
  let g (_ : ℕ) : ℚ := 1
  let f (i : ℕ) : ℚ := 2^i
  intro n
  have p := has_thread l d n ha
  have t := has_thread l g n hb
  have u := has_thread l f n hc
  have m := ScalarMatrixRules.sum l p t
  refine ⟨_,ScalarMatrixRules.sum l m u,?_,?_⟩
  · exact (sum_bound (hd m) (hd u)).trans (add_le_add
      ((sum_bound (hd p) (hd t)).trans
        (add_le_add (thread_bound _ _ (hd ha)) (thread_bound _ _ (hd hb))))
      (thread_bound _ _ (hd hc)))
  intro v _
  obtain ⟨z,a,b,hz,ha',hb',r⟩ := h (v ())
  refine ⟨_,⟨_,thread_mem d n hz,_,thread_mem g n ha',rfl⟩,_,thread_mem f n hb',?_⟩
  funext j
  change d j.1.val • z + g j.1.val • a + f j.1.val • b = X^[j.1.val] (v ())
  rw [r]
  by_cases h : j.1.val = 0 <;> simp [d,g,f,h]

#print axioms sum_bound
#print axioms has_thread
#print axioms thread_bound
#print axioms thread_mem
#print axioms persistent_line
#print axioms null_line
#print axioms expansion_line

end Graviterra.Gaussian.Cycle.Fork
end
