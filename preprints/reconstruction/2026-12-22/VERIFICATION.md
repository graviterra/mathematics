# Graviterra verification record

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 25 December 2026

[Six papers](README.md) · [Claim map](COVERAGE.md) · [Project list](projects.csv) · [Target index](target-index.csv) · [Kernel receipts](records/kernel-checks.md) · [Edition checksums](../../../verification/records/reconstruction.sha256)

## Current formal statements

The [current Lean 4.37.1 proof collection](palomar/commits.csv) contains **79 projects with 734 different comparison targets**. The [six proof guides](palomar/README.md) identify each declaration, its independent statement, the corresponding proof and the reports. See the [coverage map](COVERAGE.md) for the hypotheses, auxiliary results and scope of the correspondence with the papers.

All targets passed the local sandboxed Comparator with Lean’s kernel, NanoDa and con-ron. The permitted axioms are propositional extensionality, choice and quotient soundness. Independent replays cover 1,788 supporting module instances and 79 Solution roots. A module used in several projects contributes several instances. The [receipts](records/kernel-checks.md) cover 26 new projects with 91 targets, 33 revalidated projects with 339 targets and 20 revised projects with 304 targets. The revised projects include 16 earlier checks for 278 targets and four current checks on 25 December for 26 targets. The [erasure comparison](palomar/composition.md#the-exact-cost-of-erasures-in-two-probe-reconstruction) selects ten results. Its five lemmas on the positive-length convention remain in the replayed proof module. The checks used retained caches. Registry acceptance and expert review are separate decisions.

## Hosted preflight

The [current erasure project](https://github.com/graviterra/reconstruction-proofs/tree/cab64d1f2c8454e7c9b91d42ac34f5130328e304/04-positive) passed the hosted preflight without warnings. Lean, con-ron and NanoDa accepted all ten selected erasure results. The five supporting lemmas remain in the solution.

| Project | Declarations | Report | ZIP SHA-256 |
|---|---:|---|---|
| [04-positive](https://github.com/graviterra/reconstruction-proofs/actions/runs/51841237014) | 10 | [ZIP](records/04-positive-cab64d1-preflight.zip) | `9b84f14764fd9ad37a6c37589dbf62e627aea6ecc6697aa35c588a318972ab65` |

The [four projects revised on 25 December](https://github.com/graviterra/reconstruction-proofs/tree/620a7b1897cf7f159fa45c89a885fb7781241024) passed the full hosted preflight without warnings. Lean, con-ron and NanoDa accepted 31 comparisons, including the 19 new supplementary statements. The [initial archive](records/hosted-preflight.zip) retains the earlier reports. The table preserves that run. The 15-target report for `04-positive` predates the narrower selection. The other three reports still apply.

| Project | Declarations | Report | ZIP SHA-256 |
|---|---:|---|---|
| [04-positive](https://github.com/graviterra/reconstruction-proofs/actions/runs/51824290582) | 15 | [ZIP](records/04-positive-620a7b1-preflight.zip) | `54bea66a64dc37c30c545de89c4d9d270cbb93157518c80ef1262bd39d1e831d` |
| [05-charges](https://github.com/graviterra/reconstruction-proofs/actions/runs/51824285575) | 9 | [ZIP](records/05-charges-620a7b1-preflight.zip) | `e0b7f939a4788530a0c299f3c835faf319f84342ec444f66d07f6b4e4493efa4` |
| [05-cycle](https://github.com/graviterra/reconstruction-proofs/actions/runs/51824280828) | 3 | [ZIP](records/05-cycle-620a7b1-preflight.zip) | `ebb6a969edc63a2653783ed15706a593a3f424f02c9956a479e732b948086157` |
| [05-subsets](https://github.com/graviterra/reconstruction-proofs/actions/runs/51824274358) | 4 | [ZIP](records/05-subsets-620a7b1-preflight.zip) | `73fad8c332a23feaa46cbe4af19def18c1847899d45bbf2bc77f9693851071e8` |

The [revised rigidity guide and metadata](https://github.com/graviterra/reconstruction-proofs/tree/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity) passed the full hosted preflight without warnings. Lean, con-ron and NanoDa accepted the [same seven declarations](palomar/composition.md#rigidity-of-the-first-wins-at-even-budgets) as in the initial run. The [original archive](records/hosted-preflight.zip) retains that earlier report.

| Project | Declarations | Report | ZIP SHA-256 |
|---|---:|---|---|
| [04-rigidity](https://github.com/graviterra/reconstruction-proofs/actions/runs/51763792212) | 7 | [ZIP](records/04-rigidity-0a31b89-preflight.zip) | `0212da76758bf421226f2fc0251997664889862bceea3ca5007fc0e3578514c9` |

The [revised score guide and metadata](https://github.com/graviterra/reconstruction-proofs/tree/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural) passed the full Palomar workflow without warnings. Lean, con-ron and NanoDa accepted all [19 existing declarations](palomar/composition.md#sharp-stabilization-and-integer-realization-for-two-probes). The earlier report remains in the group of five Paper 4 projects below. Both runs cover the same Lean sources.

| Project | Declarations | Report | ZIP SHA-256 |
|---|---:|---|---|
| [04-natural](https://github.com/graviterra/reconstruction-proofs/actions/runs/51732542050) | 19 | [ZIP](records/04-natural-b38a29f-preflight.zip) | `fedf0b19d171e99f99d64b3d576ad450a3facdca2104c42edaef63577c8557d0` |

The [15 projects with updated guides and metadata](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47) passed the full Palomar workflow. Lean, con-ron and NanoDa accepted 92 declarations in [Paper 4](palomar/composition.md) and 56 in [Paper 5](palomar/delay.md). These 148 declarations were already in the series. The Lean sources and local verification records are unchanged.

The only warnings repeat two [earlier advisories](records/hosted-preflight.zip). The Challenge files for `04-tables` and `05-forest` exceed the preferred review size of 32 KiB or 300 lines. The project links open the individual runs. Each ZIP preserves the corresponding mechanical report.

| Project | Declarations | Report | ZIP SHA-256 |
|---|---:|---|---|
| [04-parity](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727869463) | 18 | [ZIP](records/04-parity-cec4e87-preflight.zip) | `6562aef9f68de623814a86bc9302e930d12f490cba77292cee2b6c458ba64b9c` |
| [04-planar](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727874650) | 3 | [ZIP](records/04-planar-cec4e87-preflight.zip) | `04182d2908f2e148b43f574cdd953ac9b33b3a78580b61880f599a145ef9e2dd` |
| [04-realization](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727879718) | 11 | [ZIP](records/04-realization-cec4e87-preflight.zip) | `5d047d8bad4d07075df7bda4345624931b89b597d056d6fd16a735802e9491cf` |
| [04-sharpbudget](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727885489) | 5 | [ZIP](records/04-sharpbudget-cec4e87-preflight.zip) | `346fb1867d3daefc28159f1fde1435434ba0d656cf1df83837c4c7a602116427` |
| [04-six](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727890659) | 1 | [ZIP](records/04-six-cec4e87-preflight.zip) | `c235a8b42f89e49057f78aeb1bcdef2ad450a55afbe7aac923ebe3c3c3944035` |
| [04-small](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727896153) | 3 | [ZIP](records/04-small-cec4e87-preflight.zip) | `752144cd8b54ded5438f882f7034fb9b2a2ca864ef455270925dc4fc20577333` |
| [04-strict](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727901125) | 4 | [ZIP](records/04-strict-cec4e87-preflight.zip) | `a6e7e6039f62d6cc037758fa7df0f94813c2990a41fd130169eb149a2c41b183` |
| [04-tables](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727906031) | 19 | [ZIP](records/04-tables-cec4e87-preflight.zip) | `9271c6a066c292dccbba5a3dd733bb25ce795c1933edc0094d6df0b410ef40f0` |
| [04-three](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727911147) | 10 | [ZIP](records/04-three-cec4e87-preflight.zip) | `a08a74c2981bcfb04f77b91fc445ca4ed9351c1d455ee73caec428e5285553a9` |
| [04-transport](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727916110) | 5 | [ZIP](records/04-transport-cec4e87-preflight.zip) | `f249d5e01be8d1b7f028319c0d3b8ed53919a032b8590e0211642be4e0f5a6d4` |
| [04-vertices](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727921007) | 10 | [ZIP](records/04-vertices-cec4e87-preflight.zip) | `0dc900eece3cc0b450daf6cefacdea3195315edfdb453a80602f74d667c58d28` |
| [04-width](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727925560) | 3 | [ZIP](records/04-width-cec4e87-preflight.zip) | `ad5a23aa80a1703c981972d70552eafde819f657d65553a478767adefa40a0ed` |
| [05-delay](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727930059) | 8 | [ZIP](records/05-delay-cec4e87-preflight.zip) | `85d91900f31b186cdae1e371c87f4fd94aa895a5a1f8bdf796af5bdd568d6772` |
| [05-forest](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727935040) | 47 | [ZIP](records/05-forest-cec4e87-preflight.zip) | `7fe4ddd8c38cd7491d624d61a396400df125bdc95279f0ab00d0141a77156179` |
| [05-words](https://github.com/graviterra/reconstruction-proofs/actions/runs/51727940088) | 1 | [ZIP](records/05-words-cec4e87-preflight.zip) | `07be48a519f6b8357b9e0c5bb6b76f9c23f024bb7577f5ad824f6e1f4de35c7d` |

The [two revised Paper 4 projects](https://github.com/graviterra/reconstruction-proofs/tree/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f) clarify [ties in the doubling example](palomar/composition.md#independent-composition-decoding-panels-and-first-wins) and the [private wins required by `Exits`](palomar/composition.md#simultaneous-next-wins-normalized-frequencies-and-affine-rank). The changes to the Lean files affect only comments. Lean, con-ron and NanoDa accepted all 30 declarations in the full Palomar workflow. Both reports are free of warnings.

| Project | Declarations | Report | ZIP SHA-256 |
|---|---:|---|---|
| [04-composition](https://github.com/graviterra/reconstruction-proofs/actions/runs/51726827709) | 17 | [ZIP](records/04-composition-a35cb2c-preflight.zip) | `fad79eb607beeb3d0d10afd6b1ca09dc620807db61d66c1698fa1d913cfcbfe5` |
| [04-early](https://github.com/graviterra/reconstruction-proofs/actions/runs/51726833310) | 13 | [ZIP](records/04-early-a35cb2c-preflight.zip) | `307a51ad1c95e494e205a0ff69a2f4d31c67f0f56e06128275e3dd604f898f34` |

The [five Paper 4 projects](https://github.com/graviterra/reconstruction-proofs/tree/03968853b825fec266201037565d682025ca0ca7) on determining panels, two-probe scores, four-probe maxima and lattice costs passed the full Palomar workflow. Lean, con-ron and NanoDa accepted their 82 selected declarations. The five reports contain no warnings. Of the 32 additional comparisons, 31 concern the two supplements on scores and lattice optimization. The other states the rival-count bounds and attainment together. The links lead to the individual workflow runs and the ZIP files preserve the mechanical reports.

| Project | Declarations | Report | ZIP SHA-256 |
|---|---:|---|---|
| [04-facets](https://github.com/graviterra/reconstruction-proofs/actions/runs/51680037704) | 19 | [ZIP](records/04-facets-preflight.zip) | `6f962b8ddb525d95a9d2f98428057c8fa2a881d8ac132394b2336b5d168f5306` |
| [04-grids](https://github.com/graviterra/reconstruction-proofs/actions/runs/51680024740) | 22 | [ZIP](records/04-grids-preflight.zip) | `b6281568a7f96128fce838963bfde3aba03bed9cfc6955d67b48a7124335685c` |
| [04-minimum](https://github.com/graviterra/reconstruction-proofs/actions/runs/51680020278) | 15 | [ZIP](records/04-minimum-preflight.zip) | `a32565a499ba8896ac943e3c4d87dca946e137e623a7b0cd42b24f8bd09ab8ec` |
| [04-natural](https://github.com/graviterra/reconstruction-proofs/actions/runs/51680028974) | 19 | [ZIP](records/04-natural-preflight.zip) | `81771a232cef839089e91d4b0c927b1423d57772a68319c0ba474f3aeb01bcb5` |
| [04-onset](https://github.com/graviterra/reconstruction-proofs/actions/runs/51680033282) | 7 | [ZIP](records/04-onset-preflight.zip) | `b2197f007b909f4bc50e15f905890dc90abce799bc5ee3c592ef7a0ba6d5f149` |

The earlier group of nine Paper 4 revisions passed the full Palomar workflow. The table retains the original reports for `04-composition` and `04-early` from that group. The [additive project](https://github.com/graviterra/reconstruction-proofs/tree/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive) uses the updated provenance for the budget supplement. The [other eight projects](https://github.com/graviterra/reconstruction-proofs/tree/4508c840f8f8f93bc218ba7a3b4a4445a78f3465) share one source revision. Lean, con-ron and NanoDa accepted all 178 selected declarations.

| Project | Declarations | Report | ZIP SHA-256 |
|---|---:|---|---|
| [04-additive](https://github.com/graviterra/reconstruction-proofs/actions/runs/51649534270) | 23 | [ZIP](records/04-additive-preflight.zip) | `c558df3ae44f1c9b4fca5b2b43bd8e707aba53dc09624ae5f804551b9e0e96f3` |
| [04-bounds](https://github.com/graviterra/reconstruction-proofs/actions/runs/51648776647) | 16 | [ZIP](records/04-bounds-preflight.zip) | `27ffc350f2d385c4d34005b08009e38cdbba164d64c555c945487bec99d9b3f4` |
| [04-budgets](https://github.com/graviterra/reconstruction-proofs/actions/runs/51648782376) | 14 | [ZIP](records/04-budgets-preflight.zip) | `58fdb19f81bad4bcf534994e83c914a98a89f3b91b538c8ecc13ec4780dc9c9b` |
| [04-ceiling](https://github.com/graviterra/reconstruction-proofs/actions/runs/51648787618) | 16 | [ZIP](records/04-ceiling-preflight.zip) | `04ab99af58306d248aaca4f498c1247cfa05ace4392cbcc7e179bc2acfb1f3d5` |
| [04-certificate](https://github.com/graviterra/reconstruction-proofs/actions/runs/51648813807) | 15 | [ZIP](records/04-certificate-preflight.zip) | `aac8edb1cee90dd61108cae64cdb88a24e0d64f1df17adfb288ad6baef83df34` |
| [04-composition](https://github.com/graviterra/reconstruction-proofs/actions/runs/51648798433) | 17 | [ZIP](records/04-composition-preflight.zip) | `57ebedbef31962ecaaf5556a40fc5f77d5dba85de3691ab5277d4969eb3957be` |
| [04-cyclic](https://github.com/graviterra/reconstruction-proofs/actions/runs/51648771719) | 39 | [ZIP](records/04-cyclic-preflight.zip) | `8548f5ebf17d38bf4ae2a8a83e7a5651e03939a2ef21636b7db2cbade6f26283` |
| [04-early](https://github.com/graviterra/reconstruction-proofs/actions/runs/51648808864) | 13 | [ZIP](records/04-early-preflight.zip) | `92004b4c91600ea43f90d8fc79695a4679d2585b1539888a3e9167f791991bc6` |
| [04-limits](https://github.com/graviterra/reconstruction-proofs/actions/runs/51648803646) | 25 | [ZIP](records/04-limits-preflight.zip) | `99d00d748a195ad7dd0f6a6fb5d35b199d792b46d0cf9d54e37717fa30819da7` |

The [Paper 4 quotient preflight](https://github.com/graviterra/reconstruction-proofs/actions/runs/51615261413) checked all 17 [selected declarations](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/Challenge.lean), including the new rank-four example. Lean, con-ron and NanoDa accepted all 17. The [official artifact](records/04-quotient-preflight.zip) has SHA-256 digest `7335c50468d2f1214ffdfd7d4009785dda254f15fdc6d4f1c70582e83a911ea7`.

The [revised Paper 2 preflight](https://github.com/graviterra/reconstruction-proofs/actions/runs/51490002338) uses [the corrected statement](https://github.com/graviterra/reconstruction-proofs/blob/d2729cc304ca1a771efee10ecec047e76c968549/02-prediction/Challenge.lean). Lean, con-ron and NanoDa accepted the revised theorem. Download the [official artifact](records/02-prediction-preflight.zip) for the full report. Its ZIP digest is `b8937a86998f1193c1bc2e9273ce33f72140455ef4e696b1a796eb28c5e25fbc` (SHA-256). The original runs below predate the revised comparisons.

All 79 projects passed the full Palomar workflow on the [audited source commit](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499) on 23 December 2026. Lean, con-ron in verified mode and NanoDa accepted all 670 selected declarations. The [four exact upper bounds](https://github.com/graviterra/reconstruction-proofs/actions/runs/51403270206) and the [combined classification](https://github.com/graviterra/reconstruction-proofs/actions/runs/51403051982) are included. The only warnings concern the preferred review size of 24 Challenge files.

The [public index](https://github.com/graviterra/reconstruction-proofs/blob/5d124762ab5d0fd86b5855e889ee4d3f555c8a95/hosted-checks.csv) gives the workflow link and SHA-256 digest for each report. The [evidence ZIP](records/hosted-preflight.zip) contains the original GitHub artifacts, report JSON, declaration lists and checksums. Extract it and run `sha256sum --check SHA256SUMS` in the extracted folder. The preflight is a mechanical check. Palomar reviews and registers each candidate separately.

## Additional checks and related work

The [smooth classification](SMOOTH.md) has an additional [independent numerical audit](independent-audit/README.md). The published [integer-delay equality](https://hexagonmath.org/2612.06621v1) has its own eight targets, outside the 734 here. The [statement map](../../integer-delay/2026-12-23/#eight-formal-statements) gives the proof locations for the [registered results](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000173&version=1). See the [comparison of graph results](DELAY.md).

## Checking the files

From the root of this mathematics checkout, run

~~~sh
sha256sum --quiet --check verification/records/reconstruction.sha256
python3 -B verification/check.py
~~~

To check the file lists, use a fresh clone. The [revision index](palomar/commits.csv) assigns the 79 projects to fourteen commits. The original commit supplies 36 projects. Two commits supply the revised guides for six [Paper 4 geometry projects](SMOOTH.md) and [Paper 6](palomar/tensors.md). These seven projects retain their original Lean files and local reports for 78 and 53 declarations respectively. The initial hosted reports refer to the original guides.

Six later commits supply 15 projects with revised Lean files. One further commit supplies 15 projects with updated guides and metadata. The next two commits supply the guides and metadata for `04-natural` and `04-rigidity` respectively. The former retains the Lean files and local reports of the earlier group of five Paper 4 projects. The latter retains those of the original commit. The last two commits supply the three revised Paper 5 projects and the ten-target Paper 4 erasure project, respectively. In the first command use the location of this mathematics checkout.

~~~sh
series=/path/to/mathematics/preprints/reconstruction/2026-12-22
git clone https://github.com/graviterra/reconstruction-proofs.git
cd reconstruction-proofs
git checkout --detach 654c1c689c39da5369dfa3bb295b27db235e8499
sha256sum --quiet --check SHA256SUMS
for name in exchange probe
do
    sha256sum --quiet --check "$series/palomar/$name.sha256" || exit 1
done
grep -v '  02-prediction/' "$series/palomar/prediction.sha256" | sha256sum --quiet --check -
grep -Ev '  04-(conclusion|height|index|interior|normalization|smooth|rigidity|positive|quotient|additive|bounds|budgets|ceiling|certificate|composition|cyclic|early|limits|facets|grids|minimum|natural|onset|parity|planar|realization|sharpbudget|six|small|strict|tables|three|transport|vertices|width)/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
grep -Ev '  05-(charges|cycle|delay|forest|subsets|words)/' "$series/palomar/delay.sha256" | sha256sum --quiet --check -
git checkout --detach 015aaebdc57478b79c8e5fda6f5f7f562225ec31
sha256sum --quiet --check SHA256SUMS
grep -E '  04-(conclusion|height|index|interior|normalization|smooth)/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach 0855642ea3c657bfd597324107e8320f09daa8c9
sha256sum --quiet --check SHA256SUMS
sha256sum --quiet --check "$series/palomar/tensors.sha256"
git checkout --detach d2729cc304ca1a771efee10ecec047e76c968549
sha256sum --quiet --check SHA256SUMS
grep '  02-prediction/' "$series/palomar/prediction.sha256" | sha256sum --quiet --check -
git checkout --detach 89f7eba73bda358a18dc6c7e479c5d1e9e17cf16
sha256sum --quiet --check SHA256SUMS
grep '  04-quotient/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach 4508c840f8f8f93bc218ba7a3b4a4445a78f3465
sha256sum --quiet --check SHA256SUMS
grep -E '  04-(bounds|budgets|ceiling|certificate|cyclic|limits)/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach 19fb24a74b72a445895a92bc0326f9a46cd83014
sha256sum --quiet --check SHA256SUMS
grep '  04-additive/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach 03968853b825fec266201037565d682025ca0ca7
sha256sum --quiet --check SHA256SUMS
grep -E '  04-(facets|grids|minimum|onset)/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f
sha256sum --quiet --check SHA256SUMS
grep -E '  04-(composition|early)/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach cec4e87497e91de4b9fe760a2c8f3594cc303e47
sha256sum --quiet --check SHA256SUMS
grep -E '  04-(parity|planar|realization|sharpbudget|six|small|strict|tables|three|transport|vertices|width)/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
grep -E '  05-(delay|forest|words)/' "$series/palomar/delay.sha256" | sha256sum --quiet --check -
git checkout --detach b38a29f749d68b5e79d07d9095aeb99fd3d9d257
sha256sum --quiet --check SHA256SUMS
grep '  04-natural/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach 0a31b897e42214b401f16b8c2016bc6dfe491e4f
sha256sum --quiet --check SHA256SUMS
grep '  04-rigidity/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach 620a7b1897cf7f159fa45c89a885fb7781241024
sha256sum --quiet --check SHA256SUMS
grep -E '  05-(charges|cycle|subsets)/' "$series/palomar/delay.sha256" | sha256sum --quiet --check -
git checkout --detach cab64d1f2c8454e7c9b91d42ac34f5130328e304
sha256sum --quiet --check SHA256SUMS
grep '  04-positive/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
~~~

These commands check file integrity. The [project guides](palomar/README.md) link to evidence for the mathematical checks. The [two credit formats](HEXAGON.md) each span 92 pages. Each paper includes its TeX, PDF and a self-contained source archive.

## Development archive on Lean 4.28.0

The [module inventory](modules.csv) and [research notes](research/README.md) describe earlier development. Their replay counts are independent of the current target list.

The source inventory contains **995 distinct local Lean modules**. A static comparison checked names, imports, recorded hashes and the existing replay logs. All **833 modules** in the [Stereolib revision](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2) have matching replay records and source bytes. Every local import in this set stays inside it. Stereolib’s source-tree checker passed after integration with the concurrent branch update.

| Scope | Recorded replay | Outside this replay set |
|---|---:|---:|
| Gaussian intrinsic archive, including the probe and tensor results | 673 | 162 |
| Gaussian noise | 28 | 0 |
| Controlled histories | 6 | 0 |
| Independent composition, quantitative geometry, graphs and delay | 126 | 0 |
| **Unique modules** | **833** | **162** |

The table counts the eleven collections in [research](research/README.md). The older [archival supplement](antecedents/README.md) keeps two independent projects separate because one module name is reused with a different implementation. The [focused graph study](research/graph-margin/verification.md) contributes two new modules after deduplication.

The [Gaussian checkpoint](research/gaussian-intrinsic/CHECKPOINT.md) records 32 overlapping snapshots and 2,787 distinct axiom reports. These counts apply to the 673-module subset. The [controlled histories](research/gaussian-explainer/history-first/README.md), [classification](research/replication-reconstruction/lean/README.md), [extensions](research/quantitative-extensions/verification.md), [unrestricted delay](research/unrestricted-delay/verification.md) and [dichotomy](research/delay-dichotomy/verification.md) have their own evidence. The module table gives a source manifest for each recorded module. The subject column is for navigation, while the dependency column follows actual local imports of the selected targets.

For the archive we used the saved Lean 4.28.0 records without repeating those builds or kernel replays. No single combined build of the entire 995-module archive is claimed. Files outside the replay set include both compilation-only results and work in progress. Replay checks formal declarations against their imports. Manuscript arguments, historical priority and external expert review are distinct questions.
