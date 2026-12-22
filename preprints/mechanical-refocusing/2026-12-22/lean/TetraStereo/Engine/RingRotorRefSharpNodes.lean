import TetraStereo.Engine.RingRotorRefPositiveMoments

/-!
# Node data for the sharp four-cycle

Each list is a probability distribution on distinct positive inverse
squared scales. The two changing sides will use E and T O on one
ring and O and T E on the other.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Sharp

structure Profile where
  nodes : Finset ℝ
  mass : ℝ → ℝ
  pos : ∀ u ∈ nodes, 0 < u
  positive : ∀ u ∈ nodes, 0 < mass u
  total : ∑ u ∈ nodes, mass u = 1

def Profile.mom (p : Profile) (j : ℕ) := ScaleMoments.moment p.nodes p.mass j

structure Grids (r : ℕ) where
  E : Profile
  O : Profile
  TE : Profile
  TO : Profile
  e_card : E.nodes.card = r
  o_card : O.nodes.card = r
  te_card : TE.nodes.card = r
  to_card : TO.nodes.card = r
  eq : ∀ j < 2*r-1, E.mom j = O.mom j
  teq : ∀ j < 2*r-1, TE.mom j = TO.mom j
  balance : E.mom (2*r-1) + TO.mom (2*r-1) = O.mom (2*r-1) + TE.mom (2*r-1)
  unequal : E.mom (2*r-1) ≠ O.mom (2*r-1)
  apart : Disjoint E.nodes O.nodes
  separate : Disjoint TO.nodes O.nodes

end TetraStereo.Engine.RingSaddle.Passage.Sharp
end
