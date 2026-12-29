"""Encode a pinned corpus with the old codec and dump base64 codes."""

from __future__ import annotations

import base64
import hashlib
import json
import sys
from pathlib import Path

import numpy as np

from mycelium.lane_lab import build_corpus
from mycelium.store.lane_spec import LaneSpec

LANES = (
    "d4.v1.d64.b4.q8.t1-hadamard-s123",
    "e8.v1.d64.b8.q5.r5.t1-hadamard-s123",
    "e8.v1.d64.b8.q6.r5.t1-hadamard-s123",
)


def main():
    out = Path(sys.argv[1])
    corpus = build_corpus(64, 256, clusters=8, seed=3301)
    payload = {
        "schema": "mycelium-old-codes@1",
        "corpus_sha256": hashlib.sha256(np.asarray(corpus, dtype=np.float32).tobytes()).hexdigest(),
        "lanes": {},
    }
    for lane in LANES:
        spec = LaneSpec.from_lane_id(lane)
        transform = spec.make_transform()
        fitted = transform.forward(corpus)
        codec = spec.make_codec()
        codec.fit(fitted)
        codes = [codec.encode(vector) for vector in fitted]
        payload["lanes"][lane] = {
            "bytes_per_code": int(codec.nbytes),
            "codes": [base64.b64encode(code).decode("ascii") for code in codes],
        }
    out.write_text(json.dumps(payload) + "\n", encoding="utf-8")
    print("wrote", out, "corpus", payload["corpus_sha256"][:12])


if __name__ == "__main__":
    main()
