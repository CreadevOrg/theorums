"""Classify every unproved arena case as area-tight, strip-explained, or needle.

This is the decision step on top of `labs/needles.py`: it reuses that script's
record parser and shape tables, and puts every case that has no proof on file
into exactly one of three buckets.

    area-tight        value == area bound (the pieces fill the container: `fills`
                      or `trivial`, or the ratio is 1 to 1e-9).  No needle.
    strip-explained   value > area bound, but a two-line shape / strip argument
                      accounts for the whole multi-piece excess:
                        S  container not a convex body (cross, L, T) or 2:1 (domino)
                        P  piece not a convex body (cross, L, T)
                        F  no more efficient than one piece of the same family
                        W  the second piece is a translate: value(2)-value(1) is a
                           full piece width, so the container grew by a strip
                      Not a needle.
    needle            everything else: a convex piece in a convex container with a
                      real multi-piece packing gap.  Ranked by `excess`
                      (ratio - the n = 1 shape factor).

    python3 labs/classify.py --data /workspace/arena/PackingArena-Verify-main
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import needles  # noqa: E402


def strip_kind(row, W):
    """The strip/shape flags, or None if the case is a needle."""
    kind = list(row["flags"])
    # W: the second piece is one full piece-width away -- a translate, a strip.
    if row["n"] == 2 and row["factor"] is not None:
        one = _one.get(row["family"])
        if one is not None:
            share = (row["v"] - one["v"]) / W[row["piece"]][0]
            if share > 0.99:
                kind.append("W")
    return kind or None


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default="/workspace/arena/PackingArena-Verify-main")
    ap.add_argument("--top", type=int, default=25)
    args = ap.parse_args(argv)

    rows = needles.load(args.data)
    factor = needles.shape_factors(rows)
    for r in rows:
        r["factor"] = factor.get(r["family"])
        r["ratio"] = r["v"] / r["area"]
        r["excess"] = None if r["factor"] is None else r["ratio"] - r["factor"]
        r["flags"] = needles.flags(r, r["factor"])

    global _one
    _one = {r["family"]: r for r in rows if r["n"] == 1}
    W = {shape: needles.widths(shape) for shape in needles.SHAPES}

    unproved = [r for r in rows if not r["proved"]]
    area, strip, needle = [], [], []
    for r in unproved:
        if r["fills"] or r["trivial"] or abs(r["ratio"] - 1.0) < 1e-9:
            area.append(r)
            continue
        kind = strip_kind(r, W)
        if kind:
            r["strip"] = kind
            strip.append(r)
        else:
            needle.append(r)

    print("== unproved cases with a packing: %d" % len(unproved))
    print("   area-tight       %6d  (fills/trivial/ratio 1)" % len(area))
    print("   strip-explained  %6d  (S %d, P %d, F %d, W-only %d)"
          % (len(strip),
             sum(1 for r in strip if "S" in r["strip"]),
             sum(1 for r in strip if "P" in r["strip"]),
             sum(1 for r in strip if "F" in r["strip"]),
             sum(1 for r in strip if r["strip"] == ["W"])))
    print("   needle           %6d  (convex piece in convex container, real excess)"
          % len(needle))
    print("   ---------------------------------------------")
    print("   total            %6d" % (len(area) + len(strip) + len(needle)))

    print("   of the needles: %d have n = 2, %d have n >= 3, %d have no n = 1 calibration"
          % (sum(1 for r in needle if r["n"] == 2),
             sum(1 for r in needle if r["n"] >= 3),
             sum(1 for r in needle if r["factor"] is None)))

    two = [r for r in needle if r["n"] == 2]
    print("\n== the %d needles with n = 2 (the cheap two-piece machine), largest excess first"
          % len(two))
    print("   %-12s%9s%9s%7s%7s%7s  %s"
          % ("family", "value", "area", "ratio", "factor", "excess", "lower bound"))
    for r in sorted(two, key=lambda r: -(r["excess"] or 0)):
        bound = 2 * W[r["piece"]][0] / W[r["container"]][1]
        mark = " <- width bound is exact" if abs(bound - r["v"]) < 1e-9 else ""
        print("   %-12s%9.5f%9.5f%7.4f%7.4f%7.4f  %s%s"
              % (r["family"], r["v"], r["area"], r["ratio"], r["factor"] or 0.0,
                 r["excess"] or 0.0, (r["lower"] or "-")[:13], mark))

    sharp = [(r, 2 * W[r["piece"]][0] / W[r["container"]][1]) for r in two]
    sharp = [(r, b) for r, b in sharp if abs(b - r["v"]) < 1e-9]
    print("\n== needles whose value is exactly the separating-line width bound (%d):" % len(sharp))
    for r, b in sorted(sharp, key=lambda rb: -rb[0]["excess"]):
        print("   %-12s/%-2d value %.12f = width bound   recorded lower %.6f (%.1f%% short)"
              % (r["family"], r["n"], r["v"], needles.value_of(r["lower"]) if r["lower"] else 0.0,
                 100 * (r["v"] - needles.value_of(r["lower"])) / r["v"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
