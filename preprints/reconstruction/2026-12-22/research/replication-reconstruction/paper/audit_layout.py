"""Graviterra. Reproduce the three-page convex geometry priority brief."""

from argparse import ArgumentParser
from pathlib import Path

from reportlab.lib.colors import HexColor as color
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

W, H = 595, 842
M = 47
R = W - M
FULL = R - M
INK = "#142B3A"
MUTED = "#405866"
TEAL = "#04675F"
ORANGE = "#A14321"
LINE = "#C8D5D9"
PALE = "#EFF5F4"
WHITE = "#FFFFFF"
BOLD = "LatoBold"
REG = "Lato"
SERIF = "Serif"


def fonts(base: Path):
    for name, f in (
        (REG, "lato/Lato-Regular.ttf"),
        (BOLD, "lato/Lato-Bold.ttf"),
        (SERIF, "liberation/LiberationSerif-Regular.ttf"),
    ):
        pdfmetrics.registerFont(TTFont(name, str(base / f)))
    pdfmetrics.registerFontFamily(
        REG, normal=REG, bold=BOLD, italic=REG, boldItalic=BOLD
    )


def txt(c, x, top, text, size=11, font=REG, fill=INK, align="left"):
    width = pdfmetrics.stringWidth(text, font, size)
    left = x - {"center": 0.5, "right": 1, "left": 0}[align] * width
    if left < M - 1 or left + width > R + 1:
        raise ValueError(f"Text outside margin: {text} [{left:.2f},{left + width:.2f}]")
    c.setFillColor(color(fill))
    c.setFont(font, size)
    c.drawString(left, H - top, text)


def rule(c, x, y, u, v, ink=LINE, width=0.8):
    c.setStrokeColor(color(ink))
    c.setLineWidth(width)
    c.line(x, H - y, u, H - v)


def body(c, y, s, x=M, w=FULL, *, size=11.8, leading=16.5, fill=INK, end=None):
    style = ParagraphStyle(
        "body",
        fontName=REG,
        fontSize=size,
        leading=leading,
        textColor=color(fill),
        splitLongWords=False,
        spaceBefore=0,
        spaceAfter=0,
    )
    p = Paragraph(s, style)
    _, height = p.wrap(w, H)
    if end and height + y > end + 0.01:
        raise ValueError(f"Text reaches {height + y}, limit {end}: {s[:60]}")
    p.drawOn(c, x, H - y - height)
    return y + height


def ref(c, x, y, s, url, size=9.5):
    txt(c, x, y, s, size, BOLD, TEAL)
    w = pdfmetrics.stringWidth(s, BOLD, size)
    c.linkURL(url, (x, H - y - 3, x + w, H - y + size), relative=0, thickness=0)
    rule(c, x, y + 2, x + w, y + 2, "#9AC9BE", 0.55)
    return x + w + 16


def start(c, n, kicker, title):
    c.bookmarkPage(f"a{n}")
    c.addOutlineEntry(title, f"a{n}")
    txt(c, M, 40, "Graviterra", 15, BOLD, TEAL)
    txt(
        c,
        R,
        39,
        "INDEPENDENT COMPOSITION     /     RESEARCH BRIEF",
        9.2,
        BOLD,
        MUTED,
        "right",
    )
    rule(c, M, 53, R, 53)
    txt(c, M, 83, kicker.upper(), 10.1, BOLD, ORANGE)
    txt(c, M, 121, title, 29.5, SERIF)
    rule(c, M, 792, R, 792)
    txt(
        c,
        M,
        812,
        "CONVEX GEOMETRY     /     PRIOR WORK AND NEW RESULTS",
        8.6,
        BOLD,
        MUTED,
    )
    txt(c, R, 812, f"{n:02d}   /   03", 9.5, BOLD, TEAL, "right")


def headline(c, y, text):
    txt(c, M, y, text, 15.4, BOLD, TEAL)


def panel(c, top, bottom):
    c.setFillColor(color(PALE))
    c.rect(M, H - bottom, FULL, bottom - top, stroke=0, fill=1)


def first(c):
    start(c, 1, "01     /     The main finding", "What appears new in convex geometry?")
    body(
        c,
        138,
        "The strongest candidate is a sharp bound on the cost of separating two sets of points. It emerged while comparing the original Graviterra results with earlier representation theorems.",
        size=13.4,
        leading=18.8,
        end=200,
    )
    headline(c, 228, "What was already known")
    body(
        c,
        241,
        "In a finite convex geometry, two different labels outside a closed set cannot each generate the other when added to it. This is anti-exchange. Each closed set has a unique least generator, its extreme points. In the additive score model, after identifying equal profiles, the extremes are precisely the strict winners.",
        end=314,
    )
    body(
        c,
        319,
        "Richter and Rogers already give the exponential-rank embedding needed to realize every such geometry. Reversing the signs converts their result directly to the maximum-score model. The broad classification is best presented as a synthesis.",
        end=388,
    )
    headline(c, 413, "The cost of separating the two hulls")
    body(
        c,
        426,
        "A generalized convex shelling closes a set by taking its convex hull together with fixed auxiliary points, then keeping the labels inside. A realization is separated if the hull of all labels misses the auxiliary hull. Separated realizations were known to exist.",
        end=492,
    )
    panel(c, 498, 595)
    txt(c, M + 14, 522, "SHARP CONVERSION", 9.8, BOLD, TEAL)
    txt(c, M + 14, 555, "(d, k)   to   (d + 1, k + 1)", 23, SERIF)
    txt(
        c,
        M + 14,
        578,
        "Dimension first, number of auxiliary points second.",
        10.4,
        REG,
        MUTED,
    )
    body(
        c,
        513,
        "From any realization, one more dimension and one more auxiliary point always suffice. Both can be necessary in the same example.",
        M + 272,
        FULL - 286,
        size=11,
        leading=14.7,
        end=592,
    )
    body(
        c,
        612,
        "<b>Sharp for every dimension d of at least two.</b> A geometry on 2d + 4 labels can use one auxiliary point in dimension d. Separation forces at least two auxiliary points in any dimension and at least d + 1 dimensions with any number of points.",
        end=676,
    )
    body(
        c,
        682,
        "<b>One dependent label behaves differently.</b> If just one label can be generated, separation costs nothing extra with a nonempty auxiliary set in dimension two or higher.",
        end=739,
    )
    txt(c, M, 753, "EARLIER RESULTS    /    CLICKABLE REFERENCES", 8.6, BOLD, MUTED)
    x = ref(
        c, M, 774, "Edelman and Jamison (1985)", "https://doi.org/10.1007/BF00149365"
    )
    x = ref(
        c,
        x,
        774,
        "Richter and Rogers, Thm. 3",
        "https://arxiv.org/pdf/1502.01941#page=4",
    )
    ref(
        c,
        x,
        774,
        "Okamoto, §2.6",
        "https://people.inf.ethz.ch/emo/DoctThesisFiles/okamoto05.pdf#page=95",
    )
    c.showPage()


def diagram(c):
    positions = {
        "A": (10, 0),
        "B": (10, 20),
        "C": (-20, 10),
        "D": (-20, -10),
        "E": (10, -20),
        "x": (2, 2),
        "y": (-1, 3),
        "z": (-4, 0),
        "q": (0, 0),
    }
    pts = {k: (184 + 5.55 * x, 332 - 5.55 * y) for k, (x, y) in positions.items()}
    for names, shade, border in (("BCDE", PALE, "#A8BFC1"), ("qAC", "#BAE3D6", TEAL)):
        path = c.beginPath()
        for i, name in enumerate(names):
            x, y = pts[name]
            (path.lineTo if i else path.moveTo)(x, H - y)
        path.close()
        c.setStrokeColor(color(border))
        c.setLineWidth(1.0)
        c.setFillColor(color(shade))
        c.drawPath(path, stroke=1, fill=1)
    dxdy = {
        "A": (8, 4),
        "B": (8, 4),
        "C": (-15, 4),
        "D": (-15, 4),
        "E": (8, 4),
        "x": (7, -4),
        "y": (-3, -9),
        "z": (-13, 9),
        "q": (-3, 17),
    }
    for name, (x, y) in pts.items():
        ink = ORANGE if name in "xyz" else INK
        c.setFillColor(color(ink))
        c.setStrokeColor(color(WHITE))
        c.setLineWidth(0.8)
        if name == "q":
            c.setFillColor(color(TEAL))
            c.rect(x - 3.6, H - y - 3.6, 7.2, 7.2, fill=1, stroke=1)
            ink = TEAL
        else:
            c.circle(x, H - y, 3.7, fill=1, stroke=1)
        dx, dy = dxdy[name]
        txt(c, x + dx, y + dy, name, 12, BOLD, ink)


def second(c):
    start(
        c, 2, "02     /     An exact example", "Why eight labels force both increases"
    )
    body(
        c,
        137,
        "Begin with five labels A to E, three more labels x, y and z, and one auxiliary point q at the origin. Every singleton is closed. The two hulls intersect because q lies inside the hull of the labels.",
        size=12.8,
        leading=17.8,
        end=198,
    )
    diagram(c)
    txt(c, 287, 222, "NINE PAIR IMPLICATIONS", 10, BOLD, TEAL)
    body(
        c,
        232,
        "Each pair in a row generates its target using q. The shaded triangle qAC contains x, so A and C generate x.",
        287,
        261,
        size=11.6,
        leading=15.5,
        end=289,
    )
    centers = [311, 399, 498]
    for xx, caption in zip(centers, ("Target", "Pairs", "Two sides"), strict=True):
        txt(c, xx, 307, caption, 10.5, BOLD, MUTED, "center")
    rule(c, 287, 315, R, 315)
    for i, (target, pairs, split) in enumerate(
        (
            ("x", "AB    EB    AC", "EA    |    BC"),
            ("y", "BC    AC    BD", "AB    |    CD"),
            ("z", "CD    BD    CE", "BC    |    DE"),
        )
    ):
        y = 335 + i * 27
        txt(c, centers[0], y, target, 12.5, BOLD, ORANGE, "center")
        txt(c, centers[1], y, pairs, 11.6, REG, INK, "center")
        txt(c, centers[2], y, split, 11, BOLD, TEAL, "center")
        rule(c, 287, y + 7, R, y + 7)
    body(
        c,
        410,
        "The final column records which labels would have to lie on opposite sides of each target on a line.",
        287,
        261,
        size=10.7,
        leading=14.1,
        fill=MUTED,
        end=460,
    )
    headline(c, 490, "The impossible order")
    body(
        c,
        502,
        "<b>One separated auxiliary point, in any dimension.</b> Project the labels along the rays from q onto a hyperplane of constant positive height. Each target now lies strictly between the members of each of its three pairs. The shared endpoints force the five capital letters onto a single line.",
        end=572,
    )
    body(
        c,
        576,
        "Read the first split with E and A before B and C. Comparing A with C forces the same direction for the second split. Comparing B with D forces it for the third. The first split puts E before C. The third puts C before E. Reversing the line gives the same contradiction.",
        end=647,
    )
    body(
        c,
        652,
        "<b>Any number of auxiliary points, in the plane.</b> With all singletons closed, every minimal implication survives replacing the auxiliary hull by any one of its points. A separated planar realization would give the impossible order above.",
        end=719,
    )
    rule(c, M, 728, R, 728)
    body(
        c,
        739,
        "<b>Exact verification.</b> All 120 orders fail. A lift into three dimensions with two auxiliary points preserves the closure on every one of the 256 subsets. See SEPARATION.md for coordinates and proof.",
        size=10.5,
        leading=14.4,
        fill=MUTED,
        end=787,
    )
    c.showPage()


def third(c):
    start(c, 3, "03     /     The research record", "What the earlier notes contribute")
    headline(c, 158, "How the number of copies changes the answer")
    body(
        c,
        171,
        "<b>First wins.</b> Each rival can win strictly against all the others in one copy. The root can beat each rival separately in one copy and no two together. Join two rivals if it still cannot beat both in two copies. For any nonempty subset, the fastest joint win across compatible designs equals the minimum number of nonempty directed paths in an acyclic orientation of its graph. One design attains all these optima.",
        end=258,
    )
    body(
        c,
        263,
        "If every pair is connected, five rivals need at least 31 copies. All 31 nonempty subsets give distinct paths, including the five single vertices.",
        size=11.4,
        leading=16,
        fill=MUTED,
        end=305,
    )
    body(
        c,
        317,
        "<b>How large can the last implication be?</b> With d probes, suppose a minimal set of rivals hides the root through budget N. At the next copy its first winning count vectors have rank at least r. For d at least 4 and N at least 9d + 20, the largest such set has 2<super>d</super> - 1 - r rivals. Integer Helly theory gives the upper bound. The construction attains every rank.",
        end=397,
    )
    panel(c, 400, 481)
    txt(c, M + 14, 421, "SIX PROBES     /     BUDGET OF 74 OR MORE", 9, BOLD, TEAL)
    for y, caption in [(444, "Rank of first wins"), (468, "Maximum rivals")]:
        txt(c, M + 14, y, caption, 11.3, BOLD)
    for i in range(6):
        x = 244 + i * 51
        txt(c, x, 444, str(i + 1), 11.2, REG, MUTED, "center")
        txt(c, x, 469, str(62 - i), 14, BOLD, TEAL, "center")
    body(
        c,
        495,
        "<b>Redesigning the scores.</b> Fix any number of probes at least two. Even after choosing the fastest score table for each realizable geometry, the worst required word length grows doubly exponentially in the number of labels.",
        end=552,
    )
    headline(c, 582, "Further results from the audit")
    body(
        c,
        594,
        "<b>Generalized shellings.</b> In every fixed dimension of at least two, recognition from the full list of minimal rooted implications is complete for the existential theory of the reals. Positive instances of the reduction need just one separated auxiliary point. Negative instances fail for every finite auxiliary set.",
        end=662,
    )
    body(
        c,
        674,
        "<b>Three score levels.</b> With 20 probes and 20 rivals, an explicit table using only 0, 1 and 2 first exposes its root at 1,950,871,453,696 copies. The exact matrix inverse certifies the delay.",
        end=724,
    )
    rule(c, M, 728, R, 728)
    body(
        c,
        737,
        "<b>Evidence and priority.</b> We found no exact prior match for these specific results. The new proofs have internal review and selected finite checks. They await external review. PRIORITY.md gives the sources and separates these claims from the earlier Lean checks.",
        size=10.4,
        leading=14.2,
        fill=MUTED,
        end=787,
    )
    c.showPage()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--fonts", type=Path, default=Path("/usr/share/fonts/truetype"))
    args = parser.parse_args()
    fonts(args.fonts)
    c = Canvas(str(args.output), pagesize=(W, H), invariant=1)
    c.setTitle("Graviterra | What appears new in convex geometry?")
    c.setAuthor("Graviterra")
    c.setSubject(
        "Graviterra research on independent composition and generalized convex shellings"
    )
    c.setKeywords(
        "Graviterra, convex geometries, separation, first wins, priority review"
    )
    first(c)
    second(c)
    third(c)
    c.save()


if __name__ == "__main__":
    main()
