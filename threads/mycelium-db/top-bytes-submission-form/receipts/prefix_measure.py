"""Measure how many leading code bytes a residual increase preserves.

Run inside a pinned mycelium checkout at the commit named in the design note:

    PYTHONPATH=/workspace/pylibs:/workspace/mycelium python receipts/prefix_measure.py --out receipts/prefixes.json

Every code is split as header || base || residual only in this note; the
measurement reports the longest common prefix of the bytes the codec actually
emits, so a negative result is visible rather than assumed.
"""

from __future__ import annotations

import argparse
import json

from mycelium.lane_lab import LaneSpec, build_profile

CASES = (
    ("e8.v1.d128.b8.q6.r5", "e8.v1.d128.b8.q6.r6"),
    ("e8.v1.d128.b8.q6.r5", "e8.v1.d128.b8.q5.r6"),
)


def common_prefix(left: bytes, right: bytes) -> int:
    length = 0
    for a, b in zip(left, right):
        if a != b:
            break
        length += 1
    return length


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", default="fixed-128-lg")
    parser.add_argument("--vectors", type=int, default=16)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    corpus = build_profile(args.profile)
    vectors = corpus["train"][: args.vectors]
    rows = []
    for base_id, target_id in CASES:
        base, target = LaneSpec.from_lane_id(base_id), LaneSpec.from_lane_id(target_id)
        base_codec, target_codec = base.make_codec(), target.make_codec()
        base_codec.fit(corpus["train"])
        target_codec.fit(corpus["train"])
        prefixes, lengths = [], []
        for vector in vectors:
            base_code, target_code = base_codec.encode(vector), target_codec.encode(vector)
            prefixes.append(common_prefix(base_code, target_code))
            lengths.append((len(base_code), len(target_code)))
        rows.append(
            {
                "base": base_id,
                "target": target_id,
                "vectors": len(vectors),
                "min_common_prefix": min(prefixes),
                "max_common_prefix": max(prefixes),
                "all_prefix_identical": min(prefixes) == max(prefixes),
                "code_bytes": sorted({pair for pair in lengths}),
            }
        )
    document = {
        "schema": "mycelium-lane-prefix-measurement@1",
        "profile": args.profile,
        "corpus_hash": corpus["hash"],
        "cases": rows,
    }
    with open(args.out, "w", encoding="utf-8") as handle:
        json.dump(document, handle, indent=2)
        handle.write("\n")
    print(json.dumps(rows, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
