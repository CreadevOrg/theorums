"""Per-segment codec scales versus one global refit on the streaming split."""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np

from mycelium.store.codec_registry import make_codec

DIM = 64


def topk(distances, k=10):
    part = np.argpartition(distances, k)[:k]
    return part[np.argsort(distances[part])]


def truth_topk(vectors, queries, k=10):
    return [topk(((vectors - query) ** 2).sum(axis=1), k) for query in queries]


def search(queries, decoded, k=10):
    out = []
    for query in queries:
        distances = ((decoded - query) ** 2).sum(axis=1)
        out.append(topk(distances, k))
    return out


def recall(predicted, truth, k=10):
    hits = sum(len(set(a) & set(b)) for a, b in zip(predicted, truth))
    return hits / (len(truth) * k)


def encode_segment(vectors):
    codec = make_codec("packed-residual-e8", DIM, 6, 5)
    codec.fit(vectors)
    codes = [codec.encode(vector) for vector in vectors]
    decoded = np.asarray([codec.decode(code) for code in codes])
    return codec, codes, decoded


def main():
    rng = np.random.default_rng(3301)
    tight = rng.normal(0.0, 0.05, size=(500, DIM))
    far = rng.normal(1.0, 0.005, size=(500, DIM))
    tight_queries = tight[:100].copy()
    far_queries = far[:100].copy()
    mixed_queries = np.vstack([tight_queries, far_queries])

    tight_codec, tight_codes, tight_decoded = encode_segment(tight)
    far_codec, far_codes, far_decoded = encode_segment(far)
    all_decoded = np.vstack([tight_decoded, far_decoded])

    initial_truth = truth_topk(tight, tight_queries)
    mixed_truth = truth_topk(np.vstack([tight, far]), mixed_queries)
    initial = recall(search(tight_queries, tight_decoded), initial_truth)
    mixed = recall(search(mixed_queries, all_decoded), mixed_truth)
    after_delete = recall(search(tight_queries, tight_decoded), initial_truth)

    global_row = json.loads(
        (Path(__file__).parents[2] / "streaming-64/receipts/streaming.json").read_text()
    )["rows"]
    global_refit = next(row for row in global_row if row["policy"] == "refit")

    report = {
        "schema": "mycelium-streaming-segment-scale@1",
        "corpus": {
            "tight": "N(0,0.05), 500x64",
            "far": "N(1,0.005), 500x64",
            "seed": 3301,
            "queries": 200,
        },
        "codec": "packed-residual-e8 6+5, one codec per segment",
        "bytes_per_code": int(tight_codec.nbytes),
        "segment_tag_bytes": 1,
        "codes": {
            "tight": len(tight_codes),
            "far": len(far_codes),
            "tagged_total_bytes": (len(tight_codes) + len(far_codes))
            * (tight_codec.nbytes + 1),
        },
        "per_segment": {
            "initial_recall_at_10": round(initial, 6),
            "mixed_recall_at_10": round(mixed, 6),
            "after_delete_recall_at_10": round(after_delete, 6),
        },
        "global_refit": {
            "initial_recall_at_10": global_refit["initial_recall_at_10"],
            "mixed_recall_at_10": global_refit["mixed_recall_at_10"],
            "after_delete_recall_at_10": global_refit["after_delete_recall_at_10"],
            "source": "receipts/streaming.json",
        },
    }
    Path("receipts/segment_scale.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
