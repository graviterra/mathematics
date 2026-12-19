"""Independent hydroquinone contact check. Run with RDKit 2025.09.6.

No coordinates, hydrogens, isotope colours, or permutations are imported
from the Lean model. The sampling counts are not population estimates.
"""

import itertools
import json
import math
from collections import Counter

from rdkit import Chem, rdBase
from rdkit.Chem import AllChem

SEED = 101682
COUNT = 64
LIMIT = 2.90
TOLERANCE = 1e-5


def run() -> dict:
    """Generate unconstrained conformers and test the distance predictions."""
    mol = Chem.AddHs(Chem.MolFromSmiles("Oc1ccc(O)cc1"))
    group = mol.GetSubstructMatches(mol, uniquify=False)
    if (mol.GetNumAtoms(), mol.GetNumBonds(), len(group)) != (14, 14, 4):
        raise ValueError("unexpected graph or automorphism count")

    def hydrogen(i: int) -> int:
        (index,) = (
            a.GetIdx() for a in mol.GetAtomWithIdx(i).GetNeighbors() if a.GetAtomicNum() == 1
        )
        return index

    # Heavy atom indices in the SMILES are O1,C1,C2,C3,C4,O4,C5,C6.
    probes = [(hydrogen(o), hydrogen(c)) for o, c in [(0, 2), (0, 7), (5, 3), (5, 6)]]
    start, end = probes[0]
    by_image = {(g[start], g[end]): g for g in group}
    actions = [by_image[pair] for pair in probes]  # identity, A, B, AB
    params = AllChem.ETKDGv3()
    params.randomSeed = SEED
    params.numThreads = 1
    ids = list(AllChem.EmbedMultipleConfs(mol, numConfs=COUNT, params=params))
    if len(ids) != COUNT:
        raise RuntimeError("incomplete embedding sample")
    props = AllChem.MMFFGetMoleculeProperties(mol, mmffVariant="MMFF94s")
    pairs = list(itertools.combinations(range(mol.GetNumAtoms()), 2))
    words = Counter()
    margins, small, large = [], [], []
    lengths = [[] for _ in mol.GetBonds()]
    for index in ids:
        field = AllChem.MMFFGetMoleculeForceField(mol, props, confId=index)
        if field.Minimize(maxIts=2000, forceTol=1e-8, energyTol=1e-11):
            raise RuntimeError(f"nonconvergence at conformer {index}")
        xyz = mol.GetConformer(index).GetPositions()
        matrix = [[math.dist(x, y) for y in xyz] for x in xyz]
        if not all(math.isfinite(matrix[i][j]) for i, j in pairs):
            raise ValueError("nonfinite coordinate")
        for bond in mol.GetBonds():
            lengths[bond.GetIdx()].append(matrix[bond.GetBeginAtomIdx()][bond.GetEndAtomIdx()])
        contacts = [matrix[i][j] for i, j in probes]
        word = "".join("N" if d < LIMIT else "F" for d in contacts)
        words[word] += 1
        margins.extend(abs(d - LIMIT) for d in contacts)
        expected = {
            "NFNF": (0, 2), "FNFN": (0, 2),  # aligned sides
            "NFFN": (0, 3), "FNNF": (0, 3),  # opposed sides
        }
        residuals = [
            max(abs(matrix[i][j] - matrix[g[i]][g[j]]) for i, j in pairs)
            for g in actions
        ]
        fixed = tuple(i for i, value in enumerate(residuals) if value < TOLERANCE)
        if fixed != expected.get(word):
            raise ValueError(f"contact and full-table disagreement at {index}")
        small.extend(residuals[i] for i in fixed)
        large.extend(value for i, value in enumerate(residuals) if i not in fixed)
    if len(words) != 4 or min(margins) <= 0.60:
        raise ValueError("sample lacks the four predicted patterns or their planar margin")
    return {
        "rdkit": rdBase.rdkitVersion,
        "seed": SEED,
        "converged": len(ids),
        "words_identity_A_B_AB": dict(sorted(words.items())),
        "cutoff_A": LIMIT,
        "minimum_contact_margin_A": min(margins),
        "match_tolerance_A": TOLERANCE,
        "maximum_matching_residual_A": max(small),
        "minimum_nonmatching_residual_A": min(large),
        "maximum_change_in_any_one_bond_length_A": max(max(ds) - min(ds) for ds in lengths),
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, allow_nan=False))
