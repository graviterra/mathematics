import TetraStereo.Gaussian.ScalarNegativeScore
import TetraStereo.Gaussian.ScalarSignalTrace

/-!
# Graviterra — a terminal correction in the transposed experiment

The traces of hidden initial states already pay for the hidden kernel.
The fibre over zero initial states can still contain a free final output.
Its rank gives back the part of the apparent input charge which is
invisible to the original experiment. No splitting of an old label is used.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {T : Hat.System} {E : Old (Space T)} {Y : Space T →+ Space T}
  {J K : Type} [Fintype J] [Fintype K]
  {Q : Set (Ports J K → Space T)} {N : Set (J → Space T)}

def silent (Q : Set (Ports J K → Space T)) (n : ℕ) :=
  part (select (Signal.read sensor)) (Signal.run entry exit Q n)

theorem silent_old (hq : E.has Q) (n : ℕ) : E.has (silent Q n) :=
  E.cap (Signal.available entry exit hq n) (ScalarMatrixRules.map_preimage
    (select_has E (Signal.read sensor)) (bot_has E))

omit [Fintype J] [Fintype K] in
theorem hidden_subset (n : ℕ) :
    Signal.run entry exit (part (select sensor) Q) n ⊆ silent Q n := by
  intro v hv
  refine ⟨⟨?_,hv.2⟩,?_⟩
  · intro t
    obtain ⟨⟨h,_⟩,w,hw,e⟩ := hv.1 t
    exact ⟨h,w,hw.1,e⟩
  exact funext fun p => congrFun (hv.1 p.1).1.2 p.2

def terminal (j : J) : Index n (Ports J K) := (Fin.last n,exit j)

def pulse (z : J → Space T) (n : ℕ) (p : Index n (Ports J K)) : Space T :=
  if p.1 = Fin.last n then assemble 0 z 0 p.2 else 0

omit [Fintype J] [Fintype K] in
theorem pulse_mem (q0 : 0 ∈ Q) (v : ∀ z ∈ N, assemble 0 z 0 ∈ Q) (n : ℕ) :
    select entry '' Q ∩ N ⊆
      select terminal '' part (select (Signal.read entry)) (silent Q n) := by
  rintro z ⟨hz,hn⟩
  have e (t : Fin (n+1)) : select (Signal.row t) (pulse (K := K) z n) =
      if t = Fin.last n then assemble 0 z 0 else 0 := by
    funext j
    change (if t = Fin.last n then assemble 0 z 0 j else (0 : Space T)) = _
    split <;> rfl
  have f (p : Index n (Ports J K)) : pulse z n p =
      if p.1 = Fin.last n then assemble 0 z 0 p.2 else 0 := rfl
  refine ⟨pulse z n,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro t
    rw [e]
    split
    · exact ⟨v z hn,hz⟩
    exact ⟨q0,0,q0,rfl⟩
  · intro t j
    rw [f,f,if_neg (show (t.castSucc,exit (K := K) j).1 ≠ Fin.last n by
      intro h
      have := congrArg Fin.val h
      change t.val = n at this
      exact t.isLt.ne this)]
    split <;> rfl
  · funext p
    change pulse z n (Signal.read (sensor (J := J)) p) = 0
    rw [f]
    split <;> rfl
  · funext p
    change pulse z n (Signal.read (entry (K := K)) p) = 0
    rw [f]
    split <;> rfl
  funext j
  change pulse z n (terminal (K := K) j) = z j
  rw [f,if_pos (show (terminal (n := n) (K := K) j).1 = Fin.last n from rfl)]
  rfl

variable (he : InAmbient (ambient T) E) (hq : E.has Q)
  (hn : (ambient T).alg.has N) (v : ∀ z ∈ N, assemble 0 z 0 ∈ Q)
  (cl : ScalarGenerated.Closed (ambient T) E) [Module ℚ (Space T)]
  (l : WithLinear E ℚ) (hy : Admissible E Y)

include he hq

include hn v in
omit [Module ℚ (Space T)] in
theorem credit (n : ℕ) :
    rank (select entry '' Q ∩ N) ≤ rank (part (select (Signal.read entry)) (silent Q n)) := by
  have a := he (silent_old hq n)
  have b := select_has (ambient T).alg (Signal.read (n := n) (entry (J := J) (K := K)))
  have c := part_has b a
  have d := select_has (ambient T).alg (terminal (n := n) (J := J) (K := K))
  have h := mono (ranks T) ((ambient T).alg.cap
    (image_has (select_has (ambient T).alg entry) (he hq)) hn) (image_has d c)
    (pulse_mem ((ambient T).zero (he hq)) v n)
  exact h.trans ((le_add_of_nonneg_right
    (nonneg (ranks T) (part_has d c))).trans_eq (nullity (ranks T) d c).symm)

include cl l hy

theorem initial (n : ℕ) :
    ((n:ℝ)+1) * rank (part (residual entry exit Y) (part (select sensor) Q)) ≤
      rank (select (Signal.read entry) '' silent Q n) := by
  have h : E.has (part (select sensor) Q) :=
    E.cap hq (ScalarMatrixRules.map_preimage (select_has E sensor) (bot_has E))
  have f := select_has (ambient T).alg (Signal.read (n := n) (entry (J := J) (K := K)))
  rw [hidden_rank (he hq) hy.graph]
  exact (Signal.baseline entry exit entry he cl l hy h n).trans
    (mono (ranks T) (he (Signal.observed entry exit entry h n))
      (image_has f (he (silent_old hq n))) (image_mono (hidden_subset n)))

include hn v

theorem estimate (n : ℕ) :
    rank (Signal.trace entry exit sensor Q n) ≤
      (Fintype.card J - rank N) + ((n:ℝ)+1)*score (ranked T) Q entry exit sensor Y := by
  have a := Signal.total entry exit he hy.graph hy.keep hq n
  have b := initial he hq cl l hy n
  have c := credit he hq hn v n
  have d : rank (silent Q n) = rank (select (Signal.read entry) '' silent Q n) +
      rank (part (select (Signal.read entry)) (silent Q n)) :=
    nullity (ranks T) (select_has (ambient T).alg (Signal.read entry)) (he (silent_old hq n))
  have e : rank (Signal.run entry exit Q n) = rank (Signal.trace entry exit sensor Q n) +
      rank (silent Q n) :=
    nullity (ranks T) (select_has (ambient T).alg (Signal.read sensor))
      (he (Signal.available entry exit hq n))
  have f := image_has (select_has (ambient T).alg entry) (he hq)
  have g : rank (plus (select entry '' Q) N) + rank (select entry '' Q ∩ N) =
      rank (select entry '' Q) + rank N := modular (ranks T) f hn
  have j : rank (plus (select entry '' Q) N) ≤ Fintype.card J := bound (ranks T) (plus_has (ranks T) f hn)
  rw [projected entry exit sensor (he hq) hy.graph] at a
  linarith only [a,b,c,d,e,g,j]

#print axioms silent_old
#print axioms hidden_subset
#print axioms pulse_mem
#print axioms credit
#print axioms initial
#print axioms estimate

end Graviterra.ScalarIteration.Negative
end
