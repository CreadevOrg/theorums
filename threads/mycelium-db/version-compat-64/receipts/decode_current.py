"""Decode old v0.5.0 bytes with the current codec and compare to current bytes."""

from __future__ import annotations

import base64
import hashlib
import json
from pathlib import Path

import numpy as np

from mycelium.lane_lab import build_corpus
from mycelium.store.lane_spec import LaneSpec


def main():
    old = json.loads(Path("receipts/old_codes.json").read_text(encoding="utf-8"))
    corpus = build_corpus(64, 256, clusters=8, seed=3301)
    corpus_sha = hashlib.sha256(np.asarray(corpus, dtype=np.float32).tobytes()).hexdigest()
    assert corpus_sha == old["corpus_sha256"], (corpus_sha, old["corpus_sha256"])
    rows = []
    for lane, old_lane in old["lanes"].items():
        spec = LaneSpec.from_lane_id(lane)
        transform = spec.make_transform()
        fitted = transform.forward(corpus)
        codec = spec.make_codec()
        codec.fit(fitted)
        current_codes = [codec.encode(vector) for vector in fitted]
        old_codes = [base64.b64decode(code) for code in old_lane["codes"]]
        same = sum(a == b for a, b in zip(old_codes, current_codes))
        old_decoded = np.asarray([codec.decode(code) for code in old_codes])
        current_decoded = np.asarray([codec.decode(code) for code in current_codes])
        rows.append({
            "lane": lane,
            "bytes_per_code": int(codec.nbytes),
            "codes": len(old_codes),
            "byte_identical": int(same),
            "byte_mismatch": int(len(old_codes) - same),
            "old_decode_finite": bool(np.all(np.isfinite(old_decoded))),
            "max_decode_delta": float(np.max(np.abs(old_decoded - current_decoded))),
        })
    report = {
        "schema": "mycelium-version-compat@1",
        "old": {"tag": "v0.5.0", "commit": "9fbcb597"},
        "current": {"code_version": "0.5.1"},
        "corpus_sha256": corpus_sha,
        "rows": rows,
    }
    Path("receipts/version.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
