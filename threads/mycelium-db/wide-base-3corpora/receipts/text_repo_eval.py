"""Repo-markdown text recall for the wide-base lane set (64D LSA)."""
from __future__ import annotations
import argparse, json
from datetime import datetime, timezone
from pathlib import Path
import numpy as np


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    import mycelium
    from experiments.lane_text_corpus import load_text_corpus, split_text, embed_text
    from experiments.lane_real import evaluate_spec
    from mycelium.store.lane_spec import LaneSpec

    chunks, meta = load_text_corpus()
    tt, qt = split_text(chunks, 900, 300, 7)
    train, queries = embed_text(tt, qt, 64)
    lanes_spec = [(3, 8), (4, 7), (5, 6), (6, 5), (2, 8), (3, 7), (2, 7), (4, 8), (5, 5), (3, 6), (4, 4)]
    lanes = []
    for b, r in lanes_spec:
        spec = LaneSpec("e8", 64, b, r)
        m = evaluate_spec(spec, train, queries)
        lanes.append({"lane_id": spec.lane_id(), **{k: m[k] for k in
                      ("bytes_per_code", "mse", "recall_at_10")}})
    for bits in (7, 8):
        spec = LaneSpec("d4", 64, bits)
        m = evaluate_spec(spec, train, queries)
        lanes.append({"lane_id": spec.lane_id(), **{k: m[k] for k in
                      ("bytes_per_code", "mse", "recall_at_10")}})
    report = {"schema": "mycelium-lane-real-recall@1",
              "generated_at": datetime.now(timezone.utc).isoformat(),
              "code_version": getattr(mycelium, "__version__", "unknown"),
              "corpus": {**meta, "train": 900, "queries": 300},
              "lanes": lanes}
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    for r in sorted(lanes, key=lambda r: (r["bytes_per_code"], -r["recall_at_10"])):
        print(f"  {r['lane_id']:<24}{r['bytes_per_code']:>4}B rec {r['recall_at_10']:.4f} mse {r['mse']:.3e}")


if __name__ == "__main__":
    main()
