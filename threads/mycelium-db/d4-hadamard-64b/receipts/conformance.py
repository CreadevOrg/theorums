"""Python/Node byte-identity check for one registered lane.

The Python side fits the pinned codec on deterministic vectors, encodes each
vector, and decodes each code. The Node side loads the repository's own
`integrations/vant/lib/mycelium-snapshot.js` and does the same with the fitted
manifest. The receipt records whether the encoded bytes and decoded float64
vectors are identical. No network, no thread code.

    python conformance.py --mycelium /path/to/mycelium \
        --kernel e8 --dim 64 --base 4 --residual 7 --out conformance.json
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

NODE_SOURCE = r"""
const fs = require('fs');
const mod = require(process.argv[2]);
const meta = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
const vectors = JSON.parse(fs.readFileSync(process.argv[4], 'utf8'));
const codes = fs.readFileSync(process.argv[5]);
const width = meta.manifest.code_nbytes;
const dim = meta.manifest.dim;
const encoded = [];
const decoded = [];
const out = new Float64Array(dim);
for (let index = 0; index < meta.count; index++) {
  const code = codes.subarray(index * width, (index + 1) * width);
  encoded.push(Buffer.from(mod.encodeVector(vectors[index], meta.manifest)).toString('hex'));
  out.fill(0);
  mod.decodeInto(code, out, 0, meta.manifest);
  decoded.push(Array.from(out));
}
process.stdout.write(JSON.stringify({ encoded_hex: encoded, decoded }));
"""


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mycelium", required=True)
    parser.add_argument("--kernel", required=True)
    parser.add_argument("--dim", type=int, required=True)
    parser.add_argument("--base", type=int, required=True)
    parser.add_argument("--residual", type=int, default=0)
    parser.add_argument("--n", type=int, default=256)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--transform", default="identity")
    parser.add_argument("--transform-seed", type=int, default=0)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    repo = str(Path(args.mycelium).resolve())
    if repo not in sys.path:
        sys.path.insert(0, repo)
    from mycelium.store.lane_spec import LaneSpec

    spec = LaneSpec(
        args.kernel,
        args.dim,
        args.base,
        args.residual,
        transform=args.transform,
        transform_seed=args.transform_seed,
    )
    vectors = np.random.default_rng(args.seed).normal(size=(args.n, args.dim))
    fitted = spec.make_transform().forward(vectors)
    codec = spec.make_codec()
    codec.fit(fitted)
    codes = [codec.encode(vector) for vector in fitted]
    py_decoded = np.asarray([codec.decode(code) for code in codes], dtype=np.float64)
    manifest = dict(codec.describe())
    manifest["dim"] = int(args.dim)

    with tempfile.TemporaryDirectory(prefix="lane-conformance-") as temporary:
        work = Path(temporary)
        (work / "meta.json").write_text(
            json.dumps({"count": args.n, "manifest": manifest}), encoding="utf-8"
        )
        (work / "vectors.json").write_text(json.dumps(fitted.tolist()), encoding="utf-8")
        (work / "codes.bin").write_bytes(b"".join(codes))
        (work / "node.js").write_text(NODE_SOURCE, encoding="utf-8")
        snapshot = Path(repo) / "integrations/vant/lib/mycelium-snapshot.js"
        done = subprocess.run(
            [
                "node",
                str(work / "node.js"),
                str(snapshot),
                str(work / "meta.json"),
                str(work / "vectors.json"),
                str(work / "codes.bin"),
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        node = json.loads(done.stdout)

    py_hex = [bytes(code).hex() for code in codes]
    node_decoded = np.asarray(node["decoded"], dtype=np.float64)
    max_abs_diff = float(np.max(np.abs(node_decoded - py_decoded))) if py_decoded.size else 0.0
    receipt = {
        "schema": "mycelium-lane-byte-conformance@1",
        "lane_id": spec.lane_id(),
        "kernel": args.kernel,
        "dim": args.dim,
        "base_bits": args.base,
        "residual_bits": args.residual,
        "count": args.n,
        "seed": args.seed,
        "code_nbytes": int(codec.nbytes),
        "python_encode_vs_node_encode_identical": py_hex == node["encoded_hex"],
        "python_decode_vs_node_decode_exact": bool(np.array_equal(node_decoded, py_decoded)),
        "decode_max_abs_diff": max_abs_diff,
        "pass": bool(py_hex == node["encoded_hex"] and np.array_equal(node_decoded, py_decoded)),
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
