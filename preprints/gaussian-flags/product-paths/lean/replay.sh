#!/usr/bin/env bash
# Requires a matching prepared Stereolib checkout. No dependency installation.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
base=$(realpath "$here/../../rank-realization/lean")
(cd "$base/.." && sha256sum --quiet -c SHA256SUMS)
signed=$(realpath "$here/../../signed-selection/lean")
(cd "$signed/.." && sha256sum --quiet -c SHA256SUMS)
(cd "$here/.." && sha256sum --quiet -c SHA256SUMS)
harmonic=$(realpath "$here/../../harmonic-witnesses/lean")
(cd "$harmonic/.." && sha256sum --quiet -c SHA256SUMS)
prior=$(realpath "$here/../../rank-limits/lean")
(cd "$prior/.." && sha256sum --quiet -c SHA256SUMS)
radix=$(realpath "$here/../../alphabet-routes/lean")
(cd "$radix/.." && sha256sum --quiet -c SHA256SUMS)
bound=$(realpath "$here/../../bit-stability/lean")
(cd "$bound/.." && sha256sum --quiet -c SHA256SUMS)
finite=$(realpath "$here/../../finite-paths/lean")
(cd "$finite/.." && sha256sum --quiet -c SHA256SUMS)
replicas=$(realpath "$here/../../replication/lean")
(cd "$replicas/.." && sha256sum --quiet -c SHA256SUMS)
uniform=$(realpath "$here/../../uniform-paths/lean")
(cd "$uniform/.." && sha256sum --quiet -c SHA256SUMS)
project=$(realpath "${1:?Pass the root of a prepared Stereolib checkout}")
case "${2:-}" in ""|--run) ;; *) exit 2;; esac
for name in lean-toolchain lake-manifest.json; do cmp "$project/$name" "$base/$name"; done
helper="$project/tools/build_lean_project_bounded.py"
echo "193d48439b501ca2d440eb390e82851baffd589d9773cfe63822ebe03d999f1c  $helper" | sha256sum -c -
packages=$(realpath "${LEAN_PACKAGE_CACHE:-$project/.lake/packages}")
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = 8f9d9cff6bd728b17a24e163c9402775d9e6a365
while read -r dep; do
    test "$dep" != Mathlib
    test -s "$packages/mathlib/.lake/build/lib/lean/${dep//.//}.olean"
done < <(awk '/^import Mathlib/ {print $2}' "$here"/TetraStereo/Combinatorics/*.lean "$replicas"/TetraStereo/Combinatorics/*.lean "$finite"/TetraStereo/Combinatorics/*.lean "$bound"/TetraStereo/Combinatorics/*.lean "$radix"/TetraStereo/Combinatorics/*.lean "$prior"/TetraStereo/Combinatorics/*.lean "$uniform"/TetraStereo/Combinatorics/*.lean "$harmonic"/TetraStereo/Combinatorics/*.lean "$signed"/TetraStereo/Combinatorics/*.lean "$base"/TetraStereo/Combinatorics/*.lean | sort -u)
scratch=${REPLAY_TMPDIR:-"$project/tmp"}
mkdir -p "$scratch"
scratch=$(realpath "$scratch")
temp=$(mktemp -d "$scratch/geometry-replay.XXXXXXXX")
echo "Isolated replay directory $temp"
mkdir "$temp/.lake"
ln -s "$packages" "$temp/.lake/packages"
cp "$base"/{lean-toolchain,lakefile.lean,lake-manifest.json} "$temp/"
cp -R "$base/TetraStereo" "$temp/"
cp -R "$signed/TetraStereo" "$temp/"
cp -R "$harmonic/TetraStereo" "$temp/"
cp -R "$uniform/TetraStereo" "$temp/"
cp -R "$prior/TetraStereo" "$temp/"
cp -R "$radix/TetraStereo" "$temp/"
cp -R "$bound/TetraStereo" "$temp/"
cp -R "$finite/TetraStereo" "$temp/"
cp -R "$replicas/TetraStereo" "$temp/"
cp -R "$here/TetraStereo" "$temp/"
git init --quiet "$temp"
cd "$temp"
git add -f TetraStereo
supplement=(SeedConvolution AlphabetPlacement GridMetricSum SeedAntipode SeedTable SeedWindow AlphabetPlacementBlocks GridMetricFlag SeedSlices AlphabetPlacementCodes AlphabetPlacementCoherence GridMetricLayer SeedBudget AlphabetPlacementPaths SeedEmbedding GridMetricInside SeedSplit AlphabetPlacementVariation GridMetricCone SeedFunding GridMetricAtom GridMetricSpace AlphabetPlacementMetric SeedError GridMetricAction AlphabetPlacementDiagram SeedMedian GridMetricBlock AlphabetPlacementCuts AlphabetPlacementProfiles SeedTransport GridMetricGate AlphabetPlacementIncidence SeedAddition GridMetricArity GridMetricRecover AlphabetPlacementChain SeedSlots GridMetricPlacement GridMetricSwap AlphabetPlacementEvents SeedAligned GridMetricCentered GridMetricClosure GridMetricCopy AlphabetPlacementSchedule SeedReplica GridMetricDiagram AlphabetPlacementReading SeedDiagram GridMetricContraction GridMetricHomogeneous AlphabetPlacementLimit SeedRoute GridMetricRegroup AlphabetPlacementBound SeedEmbeddingDiagonal SeedWire GridMetricWhole AlphabetPlacementClock SeedEmbeddingLaws SeedBase GridMetricWholePair AlphabetPlacementSpectrum SeedAccumulation SeedRowCode AlphabetPlacementVariance SeedGateFixed SeedStages AlphabetPlacementTransfer SeedPacked SeedTriples SeedAssembly SeedSelection GridMetricGenerated)
previous=(RankForcing RationalPoints Cylinder FreshBlocks Faithful Realization FiniteRanks StrictRanks ProductRaw RankMetric RankSequence RankComplete RankFamily RankDirected RankBoxes TermTable RankBranch BoxTree BoxLimit BoxClosed BoxExample BoxTerms UniversalPP UniversalPPSolve UniversalPPDecision BorrowedBit TwoMedians CubeSymmetry CubePaths CubeAdapt CubeAdaptPaths CubeChart CubeChartAction CubeChartPaths RankLimit AlphabetRectangle AlphabetDoubling AlphabetProduct AlphabetJoint AlphabetEntropy AlphabetDetail AlphabetVariation AlphabetObservation AlphabetProfile AlphabetFlag AlphabetCut ReplicationLaw ReplicationGrid ReplicationBridge ReplicationCuts ReplicationFinite RankSup RankGeometry RealCharts TermMesh TermLaw FiniteGaussian CutSpace CutDecode CutGrid CutCompact JointCuts MarginalGaussian PairTests HarmonicCopy HarmonicChar HarmonicWeak HarmonicRows TermContinuity RankAction PairProgram TermDecision HarmonicCoupling HarmonicTerms BlockProgram RankClauses GateLimit CopyGrid TermReplication SignedOrbit SignedSelection TwinPlacement FreshOrbit CopyPair SignedPairs SignedStages HarmonicSelection)
paths=(GridOppositeCut GridPathDouble GridPathLimit GridPathLayers GridPathMarginal GridAxis GridPathUniform GridPathFatou GridRealAxis GridPathGaussian GridPathRadius GridFlat GridPathComplete GridLift GridMovingCut GridPathPairLimit GridTriple GridPathHull GridStandard GridCubeBlock GridCubePad GridLocated GridUniformPaths GridMovingProduct)
limits=(PassageTable AlignRules FrameOn RectGaussian PassageNormal AlignRanks MoveSyntax FrameCode RectTests RectVolume DerivedNormal PassageSeries RectGeneralTail AlignIndependence AlignPlacement FrameThreshold RectCost PassageReadings RectGeneralPair AlignSeries FramePath RectMetric PassageGaussian PassageOrder AlignReal FrameRealization MoveGap RectSeries PassageEnvelope AlignIdentification MoveSubgroup RectSums PassageTracks MoveLocal MoveRank PassageIdentity MoveAction PassageBound MoveClosure PassageFit PassageCone PassageFormula PassageRadius CompleteRange PassageBounded SupportFamily PassageAll SupportPlacement PassageClosed SupportAliases SupportSample PassageLocal PassageBits PassageProducts PassageCountable PassageStreams PassageLeaves PassageContinuum ColorForm PassageSeparate)
routes=(RadixClock RadixWidth RadixCore RadixAction RadixView RadixRoutes RadixAgreement RadixLayout RadixRemainder RadixFactors RadixSix)
stability=(FairBridgeCounts FrameBridgeAction FrameRouteEnergy PositiveShear FairBridgeThird FrameBridgeSupport PositiveMoment FairBridgePadding FrameBridgeFlat PositiveMatrix FairBridgeTransport FrameBridgeWorld PositiveCost FairBridgeCompare FrameBridgeMeasures PositiveRows FairBridgeWire FrameBridgeTable FairBridgeControl PositiveSchedules FrameBridgeAxes FairBridgeCriterion FairBridgeSelector FrameRouteCommon OneSplit FrameBridgeBase FairBridgeOrbit FairBridgeAction FairBridgePool FairBridgeSplit SwitchingDeck SwitchingLevels FrameRouteRows FrameBridgeTotal FairBridgeEdge SwitchingAverage FairBridgeCancel SwitchingOrbit FrameRouteUniform FrameBridgeFactor FairBridgeTwo SwitchingFold SwitchingTotal FrameRoutePaths FrameRouteProduct FrameBridgeEquivalence FairBridgeSharp SwitchingFix SwitchingSeparation FrameRoutePathProduct FairBridgeHolder SwitchingAutomatic FairBridgeWeighted FairBridgeMean StableReadings)
pathsMore=(ChainFactorDigit LossGridOrder LossGridPath TreeExtendPattern ChainFactorTower TreeExtendBalls ChainFactorRange ChainFactorTriangular TreeExtendOne ChainFactorLoss TreeExtend ChainFactorPath TreeExtendMajority ChainFactorCommon ChainFactorUnique TreeExtendReading TreeExtendSharp ChainFactorModel ChainFactorReduced ChainFactorCombine LossGridCode LossGridDecode LossGridSample LossPairLimit LossAdd LossGridIntrinsic LossPairStage LossAddScale LossAddIntrinsic LossPairMetric LossPairSeparation LossGridReading LossAddAffine LossGridBlocks LossAddFormula)
replication=(LossMotion TermReindex LossMotionChart LossMotionExact SampleAction PassageMotion DiagramAction LossMotionDisjoint SampleCopies SampleMean CopyLayout SampleDiagram CopyLayoutTransfer LossReroute LossAction LossPlacement LossRerouteGuard CopyLayoutOverlap CopyLayoutViews LossCoincidence LossRerouteSharp SampleAssembly SampleExpressions BlockCopies LossReplication LossCopyPositions LossAlphabetReplication)
products=(BundleLinear ProductDensity ProductEquivWords ProductEquivMotion Unsorted ProductZero ProductPath ProductSum ScopeGlue ScopePull BundleRows ProductDensityDecode ProductEquiv ScopeDelay ProductScale ProductRelocate ProductTests ScopeCharts BundleMotion ProductLayout ProductAny ScopeFactor ScopeFlags BundleSchedule ScopeAction ScopeGeometry ProductSplit ProductReading ProductCopies ProductPairs ProductPackets ProductPadding ProductReplication ProductSupport ScopeLanesMove ScopePath ScopeModel ScopePair ScopeQuotient ScopeReplication ScopeLanes ScopeGlobal ScopeIndependent ScopeMetric)
targets=("${previous[@]}" "${supplement[@]}" "${paths[@]}" "${limits[@]}" "${routes[@]}" "${stability[@]}" "${pathsMore[@]}" "${replication[@]}" "${products[@]}")
for name in "${targets[@]}"; do
    target="TetraStereo.Combinatorics.$name"
    python3 -B "$helper" --project-root "$temp" --module "$target" --check | tee "$name.plan"
    expected="$target"
    test "$(tail -1 "$name.plan")" = "  $expected"
    while read -r module; do
      [[ " ${targets[*]} " = *" ${module##*.} "* ]] || exit 1
    done < <(sed -n "s/^  \(TetraStereo\..*\)$/\1/p" "$name.plan")
done
test "${2:-}" = --run || exit 0
mkdir -p "$project/tmp/constant-round2"
exec 9>"$project/tmp/constant-round2/lean.lock"
for name in "${targets[@]}"; do
    target="TetraStereo.Combinatorics.$name"
    flock 9
    systemd-run --user --quiet --scope -p MemoryMax=4G -p MemorySwapMax=0 -p RuntimeMaxSec=450s bash -euc '
      cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
      test "$(cat "$cg/memory.max")" = 4294967296
      test "$(cat "$cg/memory.swap.max")" = 0
      export LEAN_NUM_THREADS=1
      echo "MemoryMax=4294967296 MemorySwapMax=0"
      python3 -B "$1" --project-root "$2" --module "$3"
      lake env leanchecker -v "$3"
      echo "MemoryPeak=$(cat "$cg/memory.peak") SwapPeak=$(cat "$cg/memory.swap.peak")"
    ' _ "$helper" "$temp" "$target" 2>&1 | tee "$name.log"
    flock -u 9
    grep -Fxq "replaying $target" "$name.log"
    expected=$(grep -c "^#print axioms " "TetraStereo/Combinatorics/$name.lean")
    test "$expected" -gt 0
    test "$(grep -Ec "^info: TetraStereo/Combinatorics/$name[.]lean:.*(depends on axioms:|does not depend on any axioms)" "$name.log")" = "$expected"
    if grep -E "sorryAx|uses .sorry.|Lean\.ofReduceBool|Lean\.trustCompiler|^error:" "$name.log"; then exit 1; fi
    if grep "depends on axioms:" "$name.log" | grep -Ev "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$"; then exit 1; fi
done
