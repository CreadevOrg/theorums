"""Rate-floor adapter: recompute the crude bytes-per-code floor and compare to the receipt.

The floor has two parts, both deliberately crude:

* a cell-count term, ``log2(N/10)`` bits: a code must distinguish at least ``N/10`` groups to
  resolve the 10-neighbour set. Weak for small ``N``, but a true combinatorial floor;
* a Gaussian rate-distortion reference, ``(d/2) * log2(var / D)`` bits, at the lane's own MSE
  ``D`` and per-dimension variance ``var``. Exact for a Gaussian source; a reference otherwise.

``floor_bits = max(cell, rd)`` and the ratio is ``bytes*8 / floor_bits``. This is a scale for
the frontier, not a proven optimum: the issue it answers asks for "even a bound 3x off".

The adapter rebuilds each registered profile from the pinned checkout, re-runs the lanes, and
fails when any committed ``bytes``, ``floor_bits``, or ``ratio`` no longer reproduces.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path

PROFILES = ("synthetic-64", "fixed-64", "fixed-128", "fixed-384", "fixed-768", "digits-64")
LANES = (
    "d4.v1.d{d}.b4.q8",
    "e8.v1.d{d}.b8.q4.r4",
    "e8.v1.d{d}.b8.q5.r6",
    "e8.v1.d{d}.b8.q6.r5",
    "e8.v1.d{d}.b8.q6.r6",
)


def compute():
    import sys
    from . import arena
    repo = arena._find_repo()
    if repo is not None and str(repo) not in sys.path:
        sys.path.insert(0, str(repo))
    import numpy as np
    from mycelium.lane_lab import build_profile, evaluate_lane
    from mycelium.store.lane_spec import LaneSpec

    out = {}
    for profile in PROFILES:
        try:
            corpus = build_profile(profile)
        except Exception:
            continue
        train = np.asarray(corpus["train"], dtype=float)
        dim = int(train.shape[1])
        count = int(len(train))
        var = float(np.mean(np.var(train, axis=0)))
        cell = math.log2(count / 10.0)
        rows = []
        for template in LANES:
            spec = LaneSpec.from_lane_id(template.format(d=dim))
            metrics = evaluate_lane(spec, corpus)
            distortion = float(metrics["mse"])
            nbytes = int(metrics["bytes_per_code"])
            rd = (dim / 2.0) * math.log2(var / distortion) if distortion > 0 else None
            floor = max(cell, rd) if rd is not None else cell
            ratio = (nbytes * 8.0) / floor if floor > 0 else None
            rows.append({
                "lane_id": spec.lane_id(),
                "bytes": nbytes,
                "mse": distortion,
                "recall_at_10": metrics.get("recall_at_10"),
                "rd_floor_bits": round(rd, 4) if rd is not None else None,
                "floor_bits": round(floor, 4),
                "ratio": round(ratio, 4) if ratio is not None else None,
            })
        out[profile] = {"dim": dim, "N": count, "var": var,
                        "cell_floor_bits": round(cell, 4), "lanes": rows}
    return out


def validate(folder, manifest):
    expected = Path(folder) / "receipts" / "floor_data.json"
    if not expected.is_file():
        print("     missing receipts/floor_data.json")
        return 1
    want = json.loads(expected.read_text(encoding="utf-8"))
    got = compute()
    mismatches = []
    for profile, block in want.items():
        have = got.get(profile)
        if have is None:
            mismatches.append(profile + ":missing")
            continue
        have_rows = {row["lane_id"]: row for row in have["lanes"]}
        for row in block["lanes"]:
            other = have_rows.get(row["lane_id"])
            if other is None:
                mismatches.append(profile + "/" + row["lane_id"] + ":missing")
                continue
            for key in ("bytes", "floor_bits", "ratio"):
                a, b = row[key], other[key]
                if a is None or b is None or abs(a - b) > 1e-6 * max(1.0, abs(a)):
                    mismatches.append("%s/%s/%s" % (profile, row["lane_id"], key))
    receipt = {
        "schema": "mycelium-rate-floor-check@1",
        "thread": manifest["id"],
        "status": "reproduced" if not mismatches else "failed",
        "profiles": list(want),
        "mismatches": mismatches,
    }
    target = os.environ.get("THEORUMS_RECEIPT")
    if target:
        Path(target).parent.mkdir(parents=True, exist_ok=True)
        Path(target).write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    if mismatches:
        print("     floor did not reproduce: %s" % ", ".join(mismatches[:6]))
        return 1
    print("     rate floor reproduced on %d profiles" % len(want))
    return 0


def run(folder, manifest, **kwargs):
    return validate(folder, manifest)
