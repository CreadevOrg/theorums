"""Cross-corpus lane check on the repository's own markdown (text-LSA, 64D).

Uses the repo's lane_text_corpus embedder and lane_real.evaluate_spec unchanged.
Deterministic; no network. Writes a JSON report beside this script.
"""
import hashlib, json, sys
from datetime import datetime, timezone
from pathlib import Path
import numpy as np
import mycelium
from experiments.lane_text_corpus import load_text_corpus, split_text, embed_text
from experiments.lane_real import evaluate_spec, pareto_frontier
from experiments.lane_sweep import generate_specs

OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("text_corpus.json")
chunks, meta = load_text_corpus()
train_t, q_t = split_text(chunks, train_size=900, queries=300, seed=7)
train, queries = embed_text(train_t, q_t, dim=64)
digest = hashlib.sha256(np.asarray(train, dtype=np.float32).tobytes()
                        + np.asarray(queries, dtype=np.float32).tobytes()).hexdigest()
rows = []
for spec in generate_specs(64):
    row = {"lane_id": spec.lane_id(), "spec": spec.to_dict(), "spec_hash": spec.spec_hash(),
           "corpus_hash": digest, "code_version": mycelium.__version__, "harness_version": "text-lsa-1"}
    try:
        row["metrics"] = evaluate_spec(spec, train, queries)
        row["status"] = "ok"
    except Exception as error:
        row["status"] = "failed"; row["error"] = f"{type(error).__name__}: {error}"
    rows.append(row)
rows.sort(key=lambda r: r["lane_id"])
front = pareto_frontier(rows)
report = {
    "schema": "mycelium-lane-text-corpus@1",
    "generated_at": datetime.now(timezone.utc).isoformat(),
    "harness_version": "text-lsa-1",
    "code_version": mycelium.__version__,
    "dataset": {**meta, "train": len(train), "queries": len(queries), "seed": 7,
                "embedding": "tfidf(1,2)+truncated-svd-64, normalized", "holdout": True},
    "corpus": {"hash": digest, "dim": int(train.shape[1]), "train": len(train), "queries": len(queries)},
    "candidates": len(rows),
    "passed": sum(1 for r in rows if r["status"] == "ok"),
    "failed": sum(1 for r in rows if r["status"] == "failed"),
    "pareto_count": len(front),
    "pareto": front,
}
OUT.parent.mkdir(parents=True, exist_ok=True)
OUT.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"passed": report["passed"], "failed": report["failed"], "pareto_count": len(front)}, indent=2))
for r in front:
    m = r["metrics"]; print(f"  {r['lane_id']:<24}{m['bytes_per_code']:>4}B rec {m['recall_at_10']:.4f} mse {m['mse']:.3e}")
