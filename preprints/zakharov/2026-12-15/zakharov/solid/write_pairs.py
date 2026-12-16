"""Write dual certificates for the ordered pairs of maximal masks.

The inputs are proposed short covers. Their origins, affine parameters,
costs, and coverage on all allowed sites are independently checked in Lean.
"""

import json
import sys
from pathlib import Path

from covers import ticket

SLOTS = [(x, y, 3 - x - y) for x in range(4) for y in range(4 - x)]


def support(a, b):
    return {
        (x, y, z)
        for x, y, height in SLOTS
        for z in range(height + 1)
        if (height - z or a >> SLOTS.index((x, y, z)) & 1)
        and (z or b >> SLOTS.index((x, y, height - z)) & 1)
    }


def split(h, size):
    return [
        f"  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at {h}",
        f"  rcases {h} with " + "|".join(["rfl"] * size),
    ]


def main(dest):
    masks, rows = json.loads((Path(__file__).parent / "pair_duals.json").read_text())
    certs = []
    for points, scale, data in rows:
        entries = ",\n      ".join(ticket(points, row) for row in data)
        certs.append((set(map(tuple, points)), scale, entries))
    imports = []
    for a in masks:
        module = f"GeoPairRow{a}"
        imports.append(f"import TetraStereo.Combinatorics.{module}")
        lines = [
            "import TetraStereo.Combinatorics.GeoPairCheck",
            "",
            "namespace Zakharov.Pair",
            "set_option maxRecDepth 5000",
            "set_option maxHeartbeats 4000000",
            f"theorem row{a} (l : ℕ) (hl : l ∈ masks) : Certified {a} l := by",
            *split("hl", len(masks)),
        ]
        for b in masks:
            points = support(a, b)
            if not any(x + y == 3 for x, y, _ in points):
                lines.append("  · exact Or.inl (by decide +kernel)")
                continue
            _, k, entries = min(
                (row for row in certs if points <= row[0]), key=lambda row: len(row[2])
            )
            lines.append(
                f"  · exact Or.inr ⟨{k},[\n      {entries}],by decide +kernel⟩"
            )
        lines.extend(["", "end Zakharov.Pair", ""])
        (dest / (module + ".lean")).write_text("\n".join(lines))
    lines = [
        *imports,
        "",
        "namespace Zakharov.Pair",
        "theorem checked {m l : ℕ} (hm : m ∈ masks) (hl : l ∈ masks) : Certified m l := by",
        *split("hm", len(masks)),
        *(f"  · exact row{a} l hl" for a in masks),
        "",
        "assert_kernel_only checked",
        "end Zakharov.Pair",
        "",
    ]
    (dest / "GeoPairAll.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
