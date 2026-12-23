# One more copy

**Graviterra** · Independent composition

[Read Paper 4](../../../composition/article.pdf) · [TeX](../../../composition/source/article.tex) · [Research guide](../CONVEXITY.md) · [Formal coverage](../../../palomar/composition.md)

The [adaptive search proof](../DISCOVERY.md) and [unknown-pair algorithm](../ADAPTIVE-PAIR.md) study query counts. See also the [58-rival example](../FIRST-WINS.md), [four-probe drops](../FOUR-PROBES.md), [eventual maximum](../CEILING.md), [parity descent](../DESCENT.md), [rank tradeoff](../FRONTIER.md) and [smooth classification](../../../SMOOTH.md).

The [source archive](../../../composition/research.zip) includes all figures needed for the revised article. The [original figure and layout program](layout.py) remains available as a development tool.

## The three-page research brief

The [illustrated brief](../../pdf/convex-geometry-priority.pdf) accompanies the [prior work audit](../PRIORITY.md). Page 2 shows the eight-label obstruction to separation. The [source](audit_layout.py) draws its figure and builds the document with ReportLab. Copy it into a fresh directory and run

~~~sh
python3 -IB audit_layout.py convex-geometry-priority.pdf
~~~

The default font directory is `/usr/share/fonts/truetype`. It must contain `lato/Lato-Regular.ttf`, `lato/Lato-Bold.ttf` and `liberation/LiberationSerif-Regular.ttf`. Set `--fonts` to use a different parent directory.
