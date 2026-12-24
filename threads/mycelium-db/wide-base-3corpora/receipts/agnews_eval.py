"""Second text corpus: AG News (fetched from GitHub), 64D LSA, held-out recall.

Independent of the repository-markdown corpus in ``experiments.lane_text_corpus``:
different domain (news snippets), fetched from a public GitHub mirror, embedded with
the same LSA pipeline (TF-IDF 1-2 grams, 64D truncated SVD, L2-normalised).

    python agnews_eval.py --train 2000 --queries 400 --out report.json
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

CSV = Path("/workspace/data/ag_news_train.csv")


def load_texts(limit=20000):
    texts = []
    with CSV.open(encoding="utf-8", newline="") as fh:
        for row in csv.reader(fh):
            if len(row) < 3:
                continue
            texts.append((row[1] + ". " + row[2]).replace("\\", " "))
            if len(texts) >= limit:
                break
    return texts


def corpus_hash(train, queries):
    h = hashlib.sha256()
    h.update(np.asarray(train, dtype=np.float32).tobytes())
    h.update(np.asarray(queries, dtype=np.float32).tobytes())
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--train", type=int, default=2000)
    ap.add_argument("--queries", type=int, default=400)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    import mycelium
    from experiments.lane_text_corpus import embed_text
    from experiments.lane_real import evaluate_spec
    from mycelium.store.lane_spec import LaneSpec

    texts = load_texts()
    rng = np.random.default_rng(args.seed)
    order = rng.permutation(len(texts))
    n = args.train + args.queries
    picked = [texts[i] for i in order[:n]]
    train_texts, query_texts = picked[: args.train], picked[args.train:]
    train, queries = embed_text(train_texts, query_texts, 64)
    text_digest = hashlib.sha256("\n".join(picked).encode("utf-8")).hexdigest()
    digest = corpus_hash(train, queries)
    zero_dims = int(np.sum(np.all(np.abs(train) < 1e-12, axis=0)))

    lanes_spec = [(6, 5), (5, 6), (7, 5), (4, 8), (3, 8), (2, 8), (5, 5), (6, 6), (2, 5), (4, 4)]
    lanes = []
    for base, res in lanes_spec:
        spec = LaneSpec("e8", 64, base, res)
        m = evaluate_spec(spec, train, queries)
        lanes.append({"lane_id": spec.lane_id(), **{k: m[k] for k in
                      ("bytes_per_code", "mse", "recall_at_10", "fit_ms", "encode_ms", "decode_ms", "search_ms")}})
    for bits in (7, 8):
        spec = LaneSpec("d4", 64, bits)
        m = evaluate_spec(spec, train, queries)
        lanes.append({"lane_id": spec.lane_id(), **{k: m[k] for k in
                      ("bytes_per_code", "mse", "recall_at_10", "fit_ms", "encode_ms", "decode_ms", "search_ms")}})

    pts = sorted(lanes, key=lambda r: (r["bytes_per_code"], -r["recall_at_10"]))
    front, best = [], -1.0
    for r in pts:
        if r["recall_at_10"] > best + 1e-12:
            best = r["recall_at_10"]; front.append(r["lane_id"])

    report = {
        "schema": "mycelium-lane-real-recall@1",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "code_version": getattr(mycelium, "__version__", "unknown"),
        "harness_version": "1",
        "corpus": {"source": "ag-news-lsa", "documents": len(picked), "train": args.train,
                   "queries": args.queries, "dim": 64, "seed": args.seed, "hash": digest,
                   "text_sha256": text_digest, "zero_padded_dims": zero_dims},
        "lanes": lanes, "pareto_recall": front,
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    print("corpus", digest[:12], "zero_dims", zero_dims)
    for r in sorted(lanes, key=lambda r: (r["bytes_per_code"], -r["recall_at_10"])):
        print(f"  {r['lane_id']:<24}{r['bytes_per_code']:>4}B rec {r['recall_at_10']:.4f} mse {r['mse']:.3e}")


if __name__ == "__main__":
    main()
