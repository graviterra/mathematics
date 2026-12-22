"""Typeset the figures, headers and folios for Graviterra’s One More Copy."""

from __future__ import annotations

import argparse
from io import BytesIO
from math import comb
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

INK = HexColor("#142B3A")
MUTED = HexColor("#465D6A")
TEAL = HexColor("#04675F")
WARM = HexColor("#A14321")
LINE = HexColor("#C8D5D9")
PAPER = HexColor("#FFFFFF")
WASH = HexColor("#F1F6F6")

TITLES = [
    "One more copy",
    "The generators that survive",
    "A certificate from d+1 maxima",
    "Why pairing suffices",
    "Exactly k available slots",
    "When ties save measurements",
    "The exact savings from ties",
    "How much sharing is possible?",
    "When finite recovery fails",
    "A sharp factor of two",
    "A uniform size theorem",
    "Why the problem is geometric",
    "The parity obstruction",
    "A cube of count vectors",
    "Almost every affordable support",
    "Putting the estimates together",
    "The rank of the first wins",
    "A sharp construction in two layers",
    "Why the first wins are forced",
    "Six probes and 58 rivals",
    "Two drops with four probes",
    "Stabilization at fixed dimension",
    "An exact answer in every dimension",
    "A constraint on every future win",
    "A fixed table and signed cubes",
    "Excluding every extra lattice point",
    "Fourteen rivals with four probes",
    "The exact cost of another first win",
    "The size of a missed win",
    "Scope and references",
]


def label(
    c: Canvas,
    x: float,
    y: float,
    s: str,
    size: float = 10,
    *,
    bold: bool = False,
    color=INK,
    align: str = "left",
) -> None:
    c.setFont("LatoBold" if bold else "Lato", size)
    c.setFillColor(color)
    {"left": c.drawString, "center": c.drawCentredString, "right": c.drawRightString}[
        align
    ](x, y, s)


def polygon(c: Canvas, vertices: list[tuple[float, float]], color) -> None:
    path = c.beginPath()
    path.moveTo(*vertices[0])
    for x, y in vertices[1:]:
        path.lineTo(x, y)
    path.close()
    c.setFillColor(color)
    c.drawPath(path, fill=1, stroke=0)


def example() -> None:
    c = Canvas("example.pdf", pagesize=(490, 208), invariant=1)
    c.setFillColor(WASH)
    c.roundRect(0, 0, 490, 208, 8, fill=1, stroke=0)
    label(c, 18, 185, "Primitive scores", 12, bold=True)
    for col, s in enumerate(("1", "2", "3")):
        label(c, 114 + 42 * col, 160, s, 10, align="center", color=MUTED, bold=True)
    label(c, 18, 160, "Probe", 10, bold=True, color=MUTED)
    c.setStrokeColor(LINE)
    c.line(18, 153, 216, 153)
    c.line(238, 18, 238, 189)
    table = {
        "Root": (0, 0, 0),
        "A": (1, -3, -3),
        "B": (-1, 2, -3),
        "C": (-1, -3, 2),
        "D": (-3, 1, 1),
    }
    for row, (name, scores) in enumerate(table.items()):
        y = 134 - 26 * row
        color = WARM if row == 0 else TEAL
        label(c, 18, y, name, 11.5, bold=True, color=color)
        for col, score in enumerate(scores):
            label(
                c, 114 + 42 * col, y, str(score).replace("-", "−"), 11.5, align="center"
            )
    label(c, 258, 185, "Four witnesses and the root", 12, bold=True)
    a, b, d = (363, 151), (275, 36), (451, 36)
    m1, m2, m3 = (319, 93.5), (407, 93.5), (363, 36)
    polygon(c, [a, m1, m3, m2], HexColor("#D2EAE4"))
    for p, q in ((a, b), (a, d), (b, d), (m1, m2), (m1, m3), (m2, m3)):
        c.setStrokeColor(HexColor("#97ACB0"))
        c.setLineWidth(0.85)
        c.line(*p, *q)
    for (x, y), name in [(a, "A"), (m1, "B"), (m2, "C"), (m3, "D")]:
        c.setFillColor(TEAL)
        c.circle(x, y, 9, fill=1, stroke=0)
        label(c, x, y - 3.5, name, 10, bold=True, color=PAPER, align="center")
    for x, y in (b, d):
        c.setFillColor(PAPER)
        c.setStrokeColor(MUTED)
        c.circle(x, y, 3, fill=1, stroke=1)
    for x, y, probe in [(363, 166, "1"), (275, 17, "2"), (451, 17, "3")]:
        label(c, x, y, probe, 9, bold=True, align="center", color=MUTED)
    x, y = 363, 36 + 115 / 3
    polygon(c, [(x, y + 6), (x + 6, y), (x, y - 6), (x - 6, y)], WARM)
    label(c, x, y - 19, "Root", 10.5, bold=True, align="center", color=WARM)
    c.showPage()
    c.save()


def binomial_count(d: int, n: int) -> int:
    return sum(comb(d, j) for j in range(min(d, n) + 1))


def cube_count(d: int, n: int) -> int:
    return max(
        (2**r - 1) * 2 ** (r - 1) * binomial_count(d - 2 * r + 1, n - 2 * r + 2)
        - 2 ** (r - 1)
        + 1
        for r in range(1, (min(d, n) + 1) // 2 + 1)
    )


def chart() -> None:
    c = Canvas("bounds.pdf", pagesize=(490, 196), invariant=1)
    c.setFillColor(WASH)
    c.roundRect(0, 0, 490, 196, 8, fill=1, stroke=0)
    d = 64
    x0, x1, y0, y1 = 48.0, 469.0, 34.0, 151.0
    ns = range(12, 53)

    def xpos(n: int) -> float:
        return x0 + (n - 12) / 40 * (x1 - x0)

    def ypos(h: int) -> float:
        return y0 + h / 2**d * (y1 - y0)

    upper = [(xpos(n), ypos(binomial_count(d, n) - 1)) for n in ns]
    lower = [(xpos(n), ypos(cube_count(d, n))) for n in ns]
    assert all(y >= w for (_, y), (_, w) in zip(upper, lower, strict=True))
    polygon(c, upper + lower[::-1], HexColor("#CCE7E1"))
    label(c, 17, 174, "64 probes", 11.5, bold=True)
    for position, name, color in [
        (214, "Parity upper bound", TEAL),
        (355, "Cube lower bound", WARM),
    ]:
        c.setLineWidth(2.4)
        c.setStrokeColor(color)
        c.line(position, 177, position + 14, 177)
        label(c, position + 19, 174, name, 10, bold=True, color=color)
    for i in range(5):
        y = y0 + i * (y1 - y0) / 4
        c.setLineWidth(0.6)
        c.setStrokeColor(LINE)
        c.line(x0, y, x1, y)
        label(c, x0 - 8, y - 3, str(25 * i) + "%", 9, align="right", color=MUTED)
    c.setDash(2, 3)
    c.setStrokeColor(MUTED)
    c.line(xpos(32), y0, xpos(32), y1)
    c.setDash()
    for n in range(12, 53, 4):
        label(c, xpos(n), y0 - 13, str(n), 9, align="center", bold=n == 32)
    label(c, 258, 6, "Copies available", 9.5, color=MUTED, align="center")
    for data, color in [(upper, TEAL), (lower, WARM)]:
        c.setStrokeColor(color)
        c.setLineWidth(1.8)
        c.setLineJoin(1)
        p = c.beginPath()
        p.moveTo(*data[0])
        for xy in data[1:]:
            p.lineTo(*xy)
        c.drawPath(p)
        c.setFillColor(color)
        for xy in data[::4]:
            c.circle(*xy, 2.2, stroke=0, fill=1)
    c.showPage()
    c.save()


def parity_chart() -> None:
    """Six probes. Rows give r,z1,z2 and columns give z3,z4,z5 modulo two."""
    c = Canvas("parity.pdf", pagesize=(490, 190), invariant=1)
    c.setFillColor(WASH)
    c.roundRect(0, 0, 490, 190, 8, fill=1, stroke=0)

    def mark(x: float, y: float, kind: int) -> None:
        if kind == 0:
            c.setStrokeColor(MUTED)
            c.setLineWidth(1.1)
            c.circle(x, y, 4, stroke=1, fill=0)
        elif kind == 1:
            c.setFillColor(WARM)
            c.roundRect(x - 4.4, y - 4.4, 8.8, 8.8, 1.1, stroke=0, fill=1)
        elif kind == 2:
            c.setFillColor(TEAL)
            c.circle(x, y, 4.7, stroke=0, fill=1)
        else:
            c.setFillColor(INK)
            c.circle(x, y, 4.7, stroke=0, fill=1)

    for h in range(8):
        label(
            c, 53 + 22 * h, 168, f"{h:03b}", 8.9, bold=True, color=MUTED, align="center"
        )
        label(
            c, 26, 148 - 19 * h, f"{h:03b}", 8.9, bold=True, color=MUTED, align="center"
        )
    counts = [0] * 4
    for row in range(8):
        for col in range(8):
            value = 8 * row + col
            kind = 3 if value >= 32 else min(2, value.bit_count())
            counts[kind] += 1
            mark(53 + 22 * col, 151 - 19 * row, kind)
    if counts != [1, 5, 26, 32]:
        raise ArithmeticError("Incorrect parity partition")
    c.setLineWidth(0.6)
    c.setStrokeColor(LINE)
    c.line(41, 84.5, 219, 84.5)
    c.line(238, 14, 238, 174)
    label(c, 260, 162, "All 64 parity patterns", 14, bold=True)
    for kind, total, name, y in [
        (3, 32, "Cube contacts", 133),
        (2, 26, "Second-layer contacts", 109),
        (1, 5, "First winning words", 85),
        (0, 1, "All counts even", 61),
    ]:
        mark(265, y + 3.5, kind)
        label(c, 298, y, str(total), 11.5, bold=True, align="right")
        label(c, 310, y, name, 11.2)
    label(c, 261, 31, "Rows give the first three bits.", 10, color=MUTED)
    label(c, 261, 17, "Columns give the last three.", 10, color=MUTED)
    c.showPage()
    c.save()


def assemble() -> None:
    source = PdfReader("article.pdf")
    if len(source.pages) != len(TITLES):
        raise ValueError(f"Expected {len(TITLES)} pages, got {len(source.pages)}")
    result = PdfWriter(clone_from=source)
    for number, page in enumerate(result.pages, 1):
        w, h = float(page.mediabox.width), float(page.mediabox.height)
        stream = BytesIO()
        c = Canvas(stream, pagesize=(w, h), invariant=1)
        x0, x1 = 53, w - 53
        c.setStrokeColor(LINE)
        c.setLineWidth(0.65)
        c.line(x0, h - 47, x1, h - 47)
        c.line(x0, 47, x1, 47)
        c.setStrokeColor(TEAL)
        c.setLineWidth(2.1)
        c.line(x0, h - 47, x0 + 51, h - 47)
        label(
            c,
            x0,
            h - 37,
            "RECONSTRUCTION    /    CONVEX GEOMETRY",
            9,
            bold=True,
            color=TEAL,
        )
        label(c, x1, h - 37, "Graviterra", 13, bold=True, color=TEAL, align="right")
        label(c, x0, 30, "One more copy", 9.5, bold=True, color=MUTED)
        label(
            c,
            x1,
            30,
            f"{number:02}   /   {len(TITLES)}",
            9.5,
            bold=True,
            color=TEAL,
            align="right",
        )
        c.showPage()
        c.save()
        stream.seek(0)
        page.merge_page(PdfReader(stream).pages[0])
        result.add_outline_item(TITLES[number - 1], number - 1)
    result.add_metadata(
        {
            "/Title": "One more copy | Graviterra",
            "/Subject": "Graviterra research on convex geometries under independent composition",
            "/Keywords": "Graviterra, reconstruction, convex geometry, independent composition",
        }
    )
    result.write("one-more-copy.pdf")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("step", choices=["figures", "assemble"])
    parser.add_argument(
        "--font-dir", type=Path, default=Path("/usr/share/fonts/truetype/lato")
    )
    args = parser.parse_args()
    pdfmetrics.registerFont(TTFont("Lato", str(args.font_dir / "Lato-Regular.ttf")))
    pdfmetrics.registerFont(TTFont("LatoBold", str(args.font_dir / "Lato-Bold.ttf")))
    if args.step == "figures":
        example()
        chart()
        parity_chart()
    else:
        assemble()


if __name__ == "__main__":
    main()
