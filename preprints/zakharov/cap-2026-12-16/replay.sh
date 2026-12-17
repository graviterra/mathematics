#!/usr/bin/env bash
# Run in a scratch directory. Only the small final counts are printed.
set -euo pipefail
unset PYTHONOPTIMIZE CDPATH PYTHONPATH
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
here=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
work=$(realpath "$work")
trap 'rm -rf -- "$work"' EXIT
cd "$work"
python3 -B "$here/cross42.py" | diff "$here/cross42.log" -
for name in lower gen_masks group prepare; do python3 -B "$here/$name.py"; done
g++ -std=c++20 -Wall -Wextra -O3 "$here/projection.cpp" -o projection
./projection >candidates 2>progress
tail -1 progress
python3 -B "$here/survive.py"
python3 -B "$here/audit.py"
python3 -B "$here/interior.py"
if [[ ${1:-} == --equality ]]; then
  g++ -std=c++20 -Wall -Wextra -O3 -DHOLES=3 "$here/projection.cpp" -o deeper
  ./deeper >candidates 2>progress
  tail -1 progress
  g++ -std=c++20 -Wall -Wextra -O3 "$here/triples.cpp" -o triples-test
  ./triples-test <candidates >triples
  python3 -B "$here/equality.py"
  mkdir complete42
  (
    cd complete42
    python3 -B "$here/complete42/prepare.py"
    g++ -std=c++20 -Wall -Wextra -O3 "$here/complete42/projection42.cpp" -o projection42
    ./projection42 >candidates 2>progress
    python3 -B "$here/complete42/audit42.py"
  )
  python3 -B "$here/classify.py"
  python3 -B "$here/distinctions.py"
  python3 -B "$here/saturation.py"
  python3 -B "$here/extension42.py" | tee extension42.log
  diff "$here/extension42.log" extension42.log
fi
