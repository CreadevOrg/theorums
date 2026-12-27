"""Rank the open cases of the Packing Arena by how far the area bound is from the record.

A **needle** is a case that is not area-tight: its value is not read off the area bound, so
a proof has to produce the extra.  For every case with a packing we compute

    area bound   s_area = sqrt(n * area(piece) / area(container of size 1))
    ratio        value / s_area                      (1.0 exactly when the pieces fill it)
    shape factor ratio of the n = 1 case of the same family
    excess       ratio - shape factor                (how much the multi-piece packing costs)

and flag the gaps a two-line argument already explains, so they are not needles:

    S  the container is not a convex body (cross, L, T) or is 2:1 elongated (domino):
       the arms / the notch / the short dimension cannot hold a piece, which is visible
       without any packing argument;
    P  the piece is not convex (cross, L, T): the gap is at least partly the piece's own
       concavity, and the value is a circumradius-and-corner formula;
    F  the excess is not positive: the case is no less efficient than one piece in the same
       container, so all the slack is the piece/container pair, not the packing.

The remaining cases are ranked by ratio.  For the two-piece ones we also compute the width
bound of the separating-line argument:

    two disjoint convex pieces in a convex container C are cut apart by a line; along its
    normal u the widths add, so   s * w_C(u) >= w(K1, u) + w(K2, u) >= wmin(K1) + wmin(K2)
    for every u, hence  s >= (wmin(K1) + wmin(K2)) / wmax(C).

When that bound is the record value the case needs no arrangement search at all: the
lower bound is a min-width computation plus a separating line.

A last probe, for the two-piece cases: how much the *second* piece costs,
`value(2) - value(1)`, in units of the piece's smallest width.  Close to 1 means the second
piece is a translate of the first and the container merely grew by one piece width — a strip
in disguise, and the flag `W`.  Well below 1 means the two pieces interlock, which is where a
real arrangement (and a real proof) lives.

    python3 labs/needles.py                       # the whole arena, tables on stdout
    python3 labs/needles.py --data DIR            # a checkout of PackingArena-Verify
"""

from __future__ import annotations

import argparse
import ast
import json
import math
from pathlib import Path

SHAPES = ("circle", "triangle", "square", "pentagon", "hexagon", "heptagon", "octagon",
          "tan", "domino", "l-tromino", "t-tetromino", "cross")
SIDES = {"triangle": 3, "square": 4, "pentagon": 5, "hexagon": 6, "heptagon": 7, "octagon": 8}
CONVEX_CONTAINER = {"circle", "triangle", "square", "pentagon", "hexagon", "heptagon", "octagon", "tan"}
CONVEX_PIECE = CONVEX_CONTAINER


def polygon_area(k):
    return k / (4 * math.tan(math.pi / k))


def piece_area(shape):
    if shape == "circle":
        return math.pi
    if shape in SIDES:
        return polygon_area(SIDES[shape])
    return {"tan": 0.5, "domino": 2.0, "l-tromino": 3.0, "t-tetromino": 4.0, "cross": 5.0}[shape]


def container_area(shape):
    """Area of the container of size 1, in the same units."""
    return piece_area(shape)


def outline(shape):
    """The unit piece as a polygon, for the width computation (the circle is handled apart)."""
    if shape == "square":
        return [(-0.5, -0.5), (0.5, -0.5), (0.5, 0.5), (-0.5, 0.5)]
    if shape in SIDES:
        k = SIDES[shape]
        radius = 1 / (2 * math.sin(math.pi / k))
        off = math.pi / k if shape in {"octagon", "square"} and shape != "square" else 0.0
        return [(radius * math.cos(off + 2 * math.pi * j / k),
                 radius * math.sin(off + 2 * math.pi * j / k)) for j in range(k)]
    if shape == "tan":
        return [(-0.5, -0.5), (0.5, -0.5), (-0.5, 0.5)]
    if shape == "domino":
        return [(-1.0, -0.5), (1.0, -0.5), (1.0, 0.5), (-1.0, 0.5)]
    if shape == "l-tromino":
        return [(-1, -1), (1, -1), (1, 0), (0, 0), (0, 1), (-1, 1)]
    if shape == "t-tetromino":
        return [(-1.5, -0.5), (1.5, -0.5), (1.5, 0.5), (0.5, 0.5), (0.5, 1.5), (-0.5, 1.5), (-0.5, 0.5), (-1.5, 0.5)]
    if shape == "cross":
        return [(-0.5, -1.5), (0.5, -1.5), (0.5, -0.5), (1.5, -0.5), (1.5, 0.5), (0.5, 0.5),
                (0.5, 1.5), (-0.5, 1.5), (-0.5, 0.5), (-1.5, 0.5), (-1.5, -0.5), (-0.5, -0.5)]
    raise ValueError(shape)


def widths(shape, steps=72000):
    """(minimum, maximum) width of the unit piece over the directions, by sampling."""
    if shape == "circle":
        return 2.0, 2.0
    poly = outline(shape)
    lo, hi = math.inf, 0.0
    for i in range(steps):
        t = i * math.pi / steps
        u = (math.cos(t), math.sin(t))
        proj = [x * u[0] + y * u[1] for x, y in poly]
        w = max(proj) - min(proj)
        lo, hi = min(lo, w), max(hi, w)
    return lo, hi


OPERATORS = {ast.Add: lambda a, b: a + b, ast.Sub: lambda a, b: a - b,
             ast.Mult: lambda a, b: a * b, ast.Div: lambda a, b: a / b}

SIN7 = math.sin(math.pi / 7)
COS7 = math.cos(math.pi / 7)
NAMES = {"__sin7": SIN7, "__cos7": COS7}


def value_of(text):
    """The double-precision value of a record's value string ('2.977+', '5-2*sqrt(2)', ...)."""
    text = text.rstrip("+")
    text = (text.replace("sin(pi/7)", "__sin7").replace("cos(pi/7)", "__cos7")
                .replace("sqrt", "__sqrt"))
    return _ev(ast.parse(text, mode="eval").body)


def _ev(node):
    if isinstance(node, ast.Constant):
        return float(node.value)
    if isinstance(node, ast.UnaryOp):
        return -_ev(node.operand)
    if isinstance(node, ast.BinOp):
        a, b = _ev(node.left), _ev(node.right)
        return OPERATORS[type(node.op)](a, b)
    if isinstance(node, ast.Name):
        return NAMES[node.id]
    if isinstance(node, ast.Call):
        return math.sqrt(_ev(node.args[0]))
    raise ValueError(ast.dump(node))


def load(root):
    rows = []
    for path in sorted(Path(root).glob("data/records/*/*.json")):
        record = json.loads(path.read_text())
        case, best = record["case"], record.get("best")
        if not best:
            continue
        value = best["value"]
        rows.append(dict(
            family=path.parent.name, n=case["n"], piece=case["piece"], container=case["container"],
            value=value, v=value_of(value), area=math.sqrt(case["n"] * piece_area(case["piece"])
                                                          / container_area(case["container"])),
            trivial=bool(best.get("trivial")), proved=best.get("proved") is not None,
            fills=bool(best.get("fills")), truncated=value.endswith("+"),
            lower=(record["credits"].get("lower_bound") or {}).get("value")))
    for row in rows:
        row["ratio"] = row["v"] / row["area"]
    return rows


def shape_factors(rows):
    """ratio of the n = 1 case of each family: how inefficient the shape itself is."""
    return {row["family"]: row["ratio"] for row in rows if row["n"] == 1}


def flags(row, factor):
    out = []
    if row["container"] in {"cross", "l-tromino", "t-tetromino", "domino"}:
        out.append("S")
    if row["piece"] in {"cross", "l-tromino", "t-tetromino"}:
        out.append("P")
    if factor is not None and row["ratio"] <= factor:
        out.append("F")
    return out


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", default="/workspace/arena/PackingArena-Verify-main")
    parser.add_argument("--top", type=int, default=15)
    args = parser.parse_args(argv)

    if not Path(args.data).is_dir():
        raise SystemExit("no data directory %r; pass --data <checkout of PackingArena-Verify>" % args.data)
    rows = load(args.data)
    factor = shape_factors(rows)
    open_rows = [r for r in rows if not r["proved"] and not r["trivial"]]
    for row in rows:
        row["factor"] = factor.get(row["family"])
        row["excess"] = None if row["factor"] is None else row["ratio"] - row["factor"]
        row["flags"] = flags(row, row["factor"])

    W = {shape: widths(shape) for shape in SHAPES}

    print("== the data")
    print("   %d records with a packing, %d open (not proved, not trivial), %d area-tight fills"
          % (len(rows), len(open_rows), sum(1 for r in rows if r["fills"])))
    print("   %d families; %d have an n = 1 case to calibrate the shape factor"
          % (len({r["family"] for r in rows}), len(factor)))
    print("\n== widths of the unit shapes (sampled over directions)")
    for shape in SHAPES:
        lo, hi = W[shape]
        print("   %-12s min %8.6f  max %8.6f   %s" % (shape, lo, hi, "constant" if hi - lo < 1e-9 else ""))

    print("\n== the raw ranking, largest value / area bound first (open cases)")
    print("   %-13s%4s %-36s%9s%9s%8s  %s" % ("family", "n", "value", "value", "area", "ratio", "flags"))
    for row in sorted(open_rows, key=lambda r: -r["ratio"])[:args.top]:
        print("   %-13s%4d %-36s%9.5f%9.5f%8.4f  %s"
              % (row["family"], row["n"], row["value"][:35], row["v"], row["area"], row["ratio"],
                 "".join(row["flags"])))

    survivors = [r for r in open_rows if not r["flags"] and r["n"] >= 2 and r["factor"] is not None]
    print("\n== after the flags: %d open cases with no S, P or F" % len(survivors))
    print("   %-13s%4s %-36s%9s%9s%8s%8s%8s  %s"
          % ("family", "n", "value", "value", "area", "ratio", "factor", "excess", "lower bound"))
    for row in sorted(survivors, key=lambda r: -r["ratio"])[:args.top]:
        print("   %-13s%4d %-36s%9.5f%9.5f%8.4f%8.4f%8.4f  %s"
              % (row["family"], row["n"], row["value"][:35], row["v"], row["area"], row["ratio"],
                 row["factor"], row["excess"], (row["lower"] or "-")[:12]))

    two = [r for r in survivors if r["n"] == 2]
    one = {(r["family"]): r for r in rows if r["n"] == 1}
    print("\n== how much the second piece costs: value(2) - value(1), in units of the smallest width")
    print("   %-13s%10s%10s%10s%9s%8s  %s" % ("family", "value(2)", "value(1)", "difference", "wmin", "ratio", "reading"))
    for row in sorted(two, key=lambda r: -r["ratio"]):
        if row["family"] not in one:
            continue
        first = one[row["family"]]["v"]
        delta = row["v"] - first
        wmin = W[row["piece"]][0]
        share = delta / wmin
        print("   %-13s%10.6f%10.6f%10.6f%9.6f%8.4f  %s"
              % (row["family"], row["v"], first, delta, wmin, share,
                 "W: a full width, a translate" if share > 0.99 else
                 ("nearly a full width" if share > 0.85 else "interlocks")))

    print("\n== the separating-line width bound for those with two pieces")
    print("   bound = (wmin(piece) + wmin(piece)) / wmax(container)")
    print("   %-13s%10s%10s%11s%10s  %s" % ("family", "value", "width", "lower bd", "short by", "sharp?"))
    for row in sorted(two, key=lambda r: -r["ratio"]):
        bound = 2 * W[row["piece"]][0] / W[row["container"]][1]
        print("   %-13s%10.6f%10.6f%11s%9.2f%%  %s"
              % (row["family"], row["v"], bound,
                 ("%.6f" % value_of(row["lower"])) if row["lower"] else "-",
                 100 * (row["v"] - bound) / row["v"],
                 "YES" if abs(bound - row["v"]) < 1e-9 else
                 ("near" if abs(bound - row["v"]) / row["v"] < 0.01 else "")))
    sharp = [(r, 2 * W[r["piece"]][0] / W[r["container"]][1] if r["n"] == 2 else None) for r in survivors]
    exact = [r for r, b in sharp if b is not None and abs(b - r["v"]) < 1e-9]
    print("\n== the width bound IS the record value (%d case(s)):" % len(exact))
    for r in exact:
        print("   %s/%d  value %s = %.12f  vs recorded lower bound %s  (%.1f%% short)"
              % (r["family"], r["n"], r["value"], r["v"], r["lower"],
                 100 * (r["v"] - value_of(r["lower"])) / r["v"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
