# One more copy

**Graviterra** · Independent composition

[Read the paper](../../pdf/one-more-copy.pdf) · [Research guide](../CONVEXITY.md) · [Formal scope](../lean/README.md)

The [adaptive search proof](../DISCOVERY.md) and [unknown-pair algorithm](../ADAPTIVE-PAIR.md) extend the paper from certificate sizes to query counts.

The 30-page paper opens with the classification and its three-probe example. Pages 3–10 develop recovery without a catalogue. See [positive spanning and pairing](../CERTIFICATES.md), [sparse panels](../MEASUREMENTS.md), [exact sharing formulas](../SIMULTANEOUS.md), [facets with a spare slot](../FACET-COUNTS.md), and the [finite decoder](../DECODER.md).

Pages 11–22 treat uniform estimates, first wins, the [58-rival example](../FIRST-WINS.md), [two four-probe drops](../FOUR-PROBES.md) and stabilization. Pages 23–28 explain the [eventual maximum](../CEILING.md), [parity descent](../DESCENT.md) and [rank tradeoff](../FRONTIER.md). The last two pages give a margin theorem, interpretation and scope. The mathematical notes supply the full constructions, including initial tables omitted from the rank induction on page 28. See also [fixed dimension and three probes](../FINITE-STABILIZATION.md), [improved convergence rates](../FINITE-ADAPTIVE.md) and [the linear bound on integer scores](../INTEGER-TABLES.md).

## Reproducing the typeset version

Copy [article.tex](article.tex) and [layout.py](layout.py) to a fresh directory. With Tectonic, Python 3.10 or newer, ReportLab, pypdf and Lato regular and bold installed, use

```sh
python3 -B layout.py figures
tectonic --keep-logs --reruns 1 article.tex
python3 -B layout.py assemble
```

The recorded environment used Tectonic 0.17.0, ReportLab 4.4.10 and pypdf 6.21.4. Tectonic used its cached bundle. Both Python commands accept `--font-dir` for a directory containing `Lato-Regular.ttf` and `Lato-Bold.ttf`. The typesetter also needs Lato available by family name. The final step checks the expected page count and adds headings, folios and a navigation outline. Fonts, typesetting packages and interpreter dependencies are not part of this archive.

## The three-page research brief

The [illustrated brief](../../pdf/convex-geometry-priority.pdf) accompanies the [prior work audit](../PRIORITY.md). Page 2 shows the eight-label obstruction to separation. The [source](audit_layout.py) draws its figure and builds the document with ReportLab. Copy it into a fresh directory and run

~~~sh
python3 -IB audit_layout.py convex-geometry-priority.pdf
~~~

The default font directory is `/usr/share/fonts/truetype`. It must contain `lato/Lato-Regular.ttf`, `lato/Lato-Bold.ttf` and `liberation/LiberationSerif-Regular.ttf`. Set `--fonts` to use a different parent directory.
