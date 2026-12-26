"""Compare the contiguous e8 residual layout with a byte-aligned block frame.

The current codec packs a base E8 code, then residual bits, then a float32
scale. The base code is 16 blocks of 49 bits (8 * 6 + 1 sign bit), so it is
784 bits = 98 bytes and is already a contiguous prefix. A byte-aligned block
frame would round each 49-bit block to 7 bytes: 112 bytes of base.

Run inside the pinned checkout:

    PYTHONPATH=/workspace/pylibs:/workspace/mycelium python receipts/blockframe.py --out receipts/blockframe.json
"""

from __future__ import annotations

import argparse
import json

from mycelium.lane_lab import LaneSpec, build_profile


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", default="fixed-128-lg")
    parser.add_argument("--vectors", type=int, default=16)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    profile = build_profile(args.profile)
    train = profile["train"]
    base = LaneSpec("e8", 128, 6, 5).make_codec()
    target = LaneSpec("e8", 128, 6, 6).make_codec()
    base.fit(train)
    target.fit(train)

    base_nbytes = base.base.nbytes
    residual_5 = base.residual_nbytes
    residual_6 = target.residual_nbytes
    blocks = base.dim // 8
    block_bits = 8 * base.base_bits + 1
    block_bytes = (block_bits + 7) // 8
    framed_base = blocks * block_bytes

    rows = []
    for vector in train[: args.vectors]:
        base_code, target_code = base.encode(vector), target.encode(vector)
        rows.append(
            {
                "base_prefix_equal": base_code[:base_nbytes] == target_code[:base_nbytes],
                "base_prefix_bytes": base_nbytes,
                "code_bytes": [len(base_code), len(target_code)],
            }
        )

    document = {
        "schema": "mycelium-lane-blockframe@1",
        "profile": args.profile,
        "corpus_hash": profile["hash"],
        "vectors": len(rows),
        "layout": {
            "blocks": blocks,
            "block_bits": block_bits,
            "contiguous_base_bytes": base_nbytes,
            "byte_aligned_base_bytes": framed_base,
            "residual_bytes_5": residual_5,
            "residual_bytes_6": residual_6,
            "scale_bytes": 4,
            "contiguous_total": [base_nbytes + residual_5 + 4, base_nbytes + residual_6 + 4],
            "block_framed_total": [framed_base + residual_5 + 4, framed_base + residual_6 + 4],
        },
        "checks": {
            "all_base_prefix_equal": all(row["base_prefix_equal"] for row in rows),
            "block_frame_overhead_bytes": framed_base - base_nbytes,
        },
        "rows": rows[:4],
    }
    with open(args.out, "w", encoding="utf-8") as handle:
        json.dump(document, handle, indent=2)
        handle.write("\n")
    print(json.dumps({key: document[key] for key in ("layout", "checks")}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
