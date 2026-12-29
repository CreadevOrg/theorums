"""Re-run the fuzz check after the local finite-scale validation."""

import json
from pathlib import Path

import numpy as np

from mycelium.lane_lab import build_corpus
from mycelium.store.lane_spec import LaneSpec

rows = []
for lane in (
    "d4.v1.d64.b4.q8.t1-hadamard-s123",
    "e8.v1.d64.b8.q5.r5.t1-hadamard-s123",
    "e8.v1.d64.b8.q6.r5.t1-hadamard-s123",
):
    spec = LaneSpec.from_lane_id(lane)
    codec = spec.make_codec()
    codec.fit(build_corpus(64, 64, clusters=8, seed=3301))
    checks = {}
    for name, payload in {
        "empty": b"",
        "short": b"\x00" * (codec.nbytes - 1),
        "long": b"\x00" * (codec.nbytes + 1),
        "zeros": b"\x00" * codec.nbytes,
        "ones": b"\xff" * codec.nbytes,
    }.items():
        try:
            out = codec.decode(payload)
            checks[name] = {"raised": False, "finite": bool(np.all(np.isfinite(out)))}
        except Exception as error:  # noqa: BLE001
            checks[name] = {"raised": True, "type": type(error).__name__}
    rng = np.random.default_rng(7)
    raised = nonfinite = 0
    for _ in range(200):
        payload = rng.integers(0, 256, size=codec.nbytes, dtype=np.uint8).tobytes()
        try:
            out = codec.decode(payload)
            if not np.all(np.isfinite(out)):
                nonfinite += 1
        except Exception:  # noqa: BLE001
            raised += 1
    rows.append({
        "lane": lane,
        "bytes_per_code": int(codec.nbytes),
        "length_checks": checks,
        "random_codes": 200,
        "random_raised": raised,
        "random_nonfinite": nonfinite,
    })

Path("receipts/fixed.json").write_text(
    json.dumps({"schema": "mycelium-decode-fuzz-fixed@1", "rows": rows}, indent=2) + "\n",
    encoding="utf-8",
)
print(json.dumps(rows, indent=2))
