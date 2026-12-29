"""E8 IVF byte accounting against the flat 93 B lane on SIFT-64."""

from __future__ import annotations

import json
import time
from pathlib import Path

import numpy as np

from mycelium.store.codec_registry import make_codec
from mycelium.store.e8_index import E8IVFPQIndex


def topk(distances, k=10):
    part = np.argpartition(distances, k)[:k]
    return part[np.argsort(distances[part])]


def recall(found, truth, k=10):
    hits = sum(len(set(a) & set(b)) for a, b in zip(found, truth))
    return hits / (len(truth) * k)


def main():
    import h5py
    from sklearn.decomposition import PCA

    path = Path("/workspace/data/sift-128.hdf5")
    with h5py.File(path, "r") as handle:
        train_all = np.asarray(handle["train"][:], dtype=np.float64)
        test_all = np.asarray(handle["test"][:], dtype=np.float64)
    rng = np.random.default_rng(7)
    train = train_all[rng.permutation(len(train_all))[:10000]]
    queries = test_all[rng.permutation(len(test_all))[:1000]]
    pca = PCA(n_components=64, random_state=7).fit(train)
    train, queries = pca.transform(train), pca.transform(queries)
    truth = [topk(((train - query) ** 2).sum(axis=1)) for query in queries]

    lane = make_codec("packed-residual-e8", 64, 6, 5)
    lane.fit(train)
    flat_codes = [lane.encode(vector) for vector in train]
    flat_decoded = np.asarray([lane.decode(code) for code in flat_codes])
    flat_started = time.perf_counter()
    flat_found = [topk(((flat_decoded - query) ** 2).sum(axis=1)) for query in queries]
    flat_ms = (time.perf_counter() - flat_started) * 1000 / len(queries)
    flat_recall = recall(flat_found, truth)
    flat_bytes = len(train) * lane.nbytes

    seeds = (7, 8, 9)
    by_seed = {}
    code_nbytes = q8_nbytes = None
    for seed in seeds:
        index = E8IVFPQIndex(
            dim=64,
            nlist=256,
            nprobe=1,
            candidates=300,
            train_sample=10000,
            seed=seed,
            affine=True,
        )
        index.fit(train)
        index.add(train)
        index._ensure_q8()
        code_nbytes = int(index._code_chunks[0].dtype.itemsize * index.pq.n_blocks)
        q8_nbytes = int(index.dim)
        rows = []
        for nprobe in (1, 2, 4, 8):
            found = []
            scanned = []
            candidates = []
            started = time.perf_counter()
            for query in queries:
                ids, _ = index.search(query, k=10, nprobe=nprobe, candidates=300)
                found.append(ids)
                scanned.append(int(index.last_scanned))
                candidates.append(int(index.last_candidate_count))
            elapsed_ms = (time.perf_counter() - started) * 1000
            rows.append(
                {
                    "nprobe": nprobe,
                    "recall_at_10": round(recall(found, truth), 6),
                    "mean_scanned": round(float(np.mean(scanned)), 2),
                    "mean_candidates": round(float(np.mean(candidates)), 2),
                    "ms_per_query": round(elapsed_ms / len(queries), 3),
                    "logical_code_bytes_per_query": round(
                        float(np.mean(scanned)) * code_nbytes, 1
                    ),
                    "q8_bytes_per_query": round(float(np.mean(scanned)) * q8_nbytes, 1),
                }
            )
        by_seed[str(seed)] = rows

    summary = []
    for position, nprobe in enumerate((1, 2, 4, 8)):
        summary.append(
            {
                "nprobe": nprobe,
                "recall_at_10_mean": round(
                    float(np.mean([by_seed[str(seed)][position]["recall_at_10"] for seed in seeds])),
                    6,
                ),
                "recall_at_10_min": min(
                    by_seed[str(seed)][position]["recall_at_10"] for seed in seeds
                ),
                "recall_at_10_max": max(
                    by_seed[str(seed)][position]["recall_at_10"] for seed in seeds
                ),
                "mean_scanned": round(
                    float(np.mean([by_seed[str(seed)][position]["mean_scanned"] for seed in seeds])),
                    2,
                ),
                "q8_bytes_per_query": round(
                    float(np.mean([by_seed[str(seed)][position]["q8_bytes_per_query"] for seed in seeds])),
                    1,
                ),
            }
        )

    report = {
        "schema": "mycelium-e8ivf-bytes@1",
        "corpus": {
            "source": path.name,
            "train": len(train),
            "queries": len(queries),
            "dim": 64,
            "pca": 64,
            "seeds": list(seeds),
        },
        "flat_lane": {
            "lane": "packed-residual-e8 6+5",
            "bytes_per_code": int(lane.nbytes),
            "bytes_per_query": flat_bytes,
            "recall_at_10": round(flat_recall, 6),
            "ms_per_query": round(flat_ms, 3),
        },
        "e8ivf": {
            "nlist": 256,
            "candidates": 300,
            "code_nbytes": code_nbytes,
            "q8_nbytes": q8_nbytes,
            "by_seed": by_seed,
            "summary": summary,
        },
        "matched_recall": next(
            (
                row
                for row in summary
                if row["recall_at_10_min"] >= flat_recall
            ),
            None,
        ),
    }
    Path("receipts/ivf_bytes.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
