import TetraStereo.Combinatorics.GridMovingCut
import TetraStereo.Combinatorics.GridUniformPaths

/-! # Exact matrix products for limits on moving disjoint supports

The two blocks may change with the approximation stage. They need
only be disjoint at matching stages. No uniform bound on their sizes
and no rate of approximation is needed.
-/
namespace Graviterra.GridMetric
open Filter Topology RankForcing RankForcing.Table SignedOrbit SignedSelection
noncomputable section
variable {S : Rules} {n m : ℕ} {b c : ℕ → Finset ℕ}
local notation "G" => realized S
local notation "D" => Table.seqTable (Term.universal S)

theorem movingTerm {ι : Type} {F : ι → Flag (termRank S)}
    (t : ι → ℝ) (r : ∀ i, Moving b ((F i).cut (t i))) (a : Term ι n) :
    ∃ U : (D).family n, U.val = Term.eval (testAt F t) a ∧ Moving b U := by
  induction a with
  | all k => exact ⟨⊤,rfl,(D).all k,Subtype.ext ((D).representation.top _),fun _ => trivial⟩
  | zero k => exact ⟨⊥,rfl,(D).zero k,Subtype.ext ((D).representation.bot _),fun _ => trivial⟩
  | gen i => exact ⟨_,rfl,r i⟩
  | meet x y hx hy =>
    obtain ⟨U,u,X,rfl,p⟩ := hx
    obtain ⟨V,v,Y,rfl,q⟩ := hy
    exact ⟨(D).realize X ⊓ (D).realize Y,congrArg₂ (· ⊓ ·) u v,(D).meet X Y,Subtype.ext ((D).representation.inf _ _),
      fun i => ⟨p i,q i⟩⟩
  | join x y hx hy =>
    obtain ⟨U,u,X,rfl,p⟩ := hx
    obtain ⟨V,v,Y,rfl,q⟩ := hy
    exact ⟨(D).realize X ⊔ (D).realize Y,congrArg₂ (· ⊔ ·) u v,(D).join X Y,Subtype.ext ((D).representation.sup _ _),
      fun i => ⟨p i,q i⟩⟩
  | push f x hx =>
    obtain ⟨U,u,X,rfl,p⟩ := hx
    refine ⟨RankAction.image f ((D).realize X),?_,(D).push f X,
      (RankAction.image_realize f X).symm,p⟩
    rw [RankAction.image_val,u,Term.eval]; rfl
  | pull f x hx =>
    obtain ⟨U,u,X,rfl,p⟩ := hx
    refine ⟨RankAction.preimage f ((D).realize X),?_,(D).pull f X,
      (RankAction.preimage_realize f X).symm,p⟩
    rw [RankAction.preimage_val,u,Term.eval]; rfl

variable {h : Output S} {A : Flag (termRank S)}

def LocatedLimit (h : Output S) (b : ℕ → Finset ℕ) (A : Flag (termRank S)) :=
  ∃ X : ℕ → Flag (termRank S), (∀ k, Located h (b k) (X k)) ∧
    Tendsto (fun k => sq (G) (X k) A) atTop (𝓝 0)

theorem located_limit {X : ℕ → Flag (termRank S)} (x : ∀ k, Located h (b k) (X k))
    (cau : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (G) (X i) (X j) < ε) :
    ∃ A, LocatedLimit h b A ∧ Tendsto (fun n => sq (G) (X n) A) atTop (𝓝 0) := by
  obtain ⟨A,_,_,l,_⟩ := normalMetricLimit (fun k => ⟨_,(x k).generated.normal⟩) cau
  exact ⟨A,⟨X,x,l⟩,l⟩

theorem LocatedLimit.mem (x : LocatedLimit h b A) : A ∈ generatedHull h := by
  obtain ⟨X,r,l⟩ := x
  exact hullApprox.mpr ⟨X,fun k => (r k).generated,l⟩

theorem LocatedLimit.cut (x : LocatedLimit h b A) (t : ℝ) : Moving b (A.cut t) := by
  obtain ⟨v,m⟩ := hullNormal x.mem
  obtain ⟨X,r,l⟩ := x
  exact moving_cut m (fun k => (r k).based) l t

theorem movingProduct {ι κ : Type} {F : ι → Flag (termRank S)} {H : κ → Flag (termRank S)}
    (d : ∀ k, Disjoint (b k) (c k))
    (r : ∀ i, LocatedLimit h b (F i)) (s : ∀ j, LocatedLimit h c (H j))
    (v : ι → ℝ) (w : κ → ℝ) (a : Term ι m) (e : Term κ n) :
    ∃ U : (D).family m, ∃ V : (D).family n, ∃ W : (D).family (m*n),
      U.val = Term.eval (testAt F v) a ∧ V.val = Term.eval (testAt H w) e ∧
      W.val = boxSpace U.val V.val ∧ (D).size W = (D).size U * (D).size V := by
  obtain ⟨U,u,X,rfl,p⟩ := movingTerm (F := F) v (fun i => (r i).cut _) a
  obtain ⟨V,y,Y,rfl,q⟩ := movingTerm (F := H) w (fun i => (s i).cut _) e
  have eq := BlockProgram.independentLimits h.boxes X Y
    (fun k => ⟨b k,c k,d k,p k,q k⟩)
  refine ⟨(D).realize X,(D).realize Y,(D).realize ((D).box X Y),u,y,eq.1,?_⟩
  rw [(D).realize_size,(D).realize_size,(D).realize_size]
  exact eq.2 _ eq.1

#print axioms movingTerm
#print axioms located_limit
#print axioms LocatedLimit.mem
#print axioms LocatedLimit.cut
#print axioms movingProduct
end
end Graviterra.GridMetric
