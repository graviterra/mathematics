import TetraStereo.Combinatorics.GeoTenWitnessA
import TetraStereo.Combinatorics.GeoTenWitnessB
import TetraStereo.Combinatorics.GeoTenWitnessC

/-!
# Validation of the local obstructions across the twelve site lists

Each of the 5,827 masks has its own forbidden average. The proof needs
only these witnesses, regardless of how the masks were discovered.
-/
namespace Zakharov.Ten
set_option maxRecDepth 20000

theorem witness_count :
    [proofs0,proofs1,proofs2,proofs3,proofs4,proofs5,
     proofs6,proofs7,proofs8,proofs9,proofs10,proofs11].flatten.length = 5827 := by
  decide +kernel

assert_kernel_only witness_count
end Zakharov.Ten
