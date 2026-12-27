"""Python <-> Node byte-identity conformance for one lane.

Encodes the same deterministic vectors in Python and in Node from the same
fitted parameters, and asserts (a) the code bytes are identical, (b) the
decoded float64 vectors are identical. Uses the repository's own codec and its
own Node codec core; no network.

    python conformance.py --kernel e8 --dim 64 --base 7 --residual 5 \
        --mycelium /path/to/mycelium --out report.json
"""
from __future__ import annotations
import argparse, json, subprocess, tempfile
from pathlib import Path
import numpy as np

def build_manifest(codec, kernel, dim):
    if kernel == "e8":
        return {
            "codec": "packed-residual-e8", "dim": int(dim),
            "base_bits": int(codec.base_bits), "residual_bits": int(codec.residual_bits),
            "base_nbytes": int(codec.base.nbytes), "residual_nbytes": int(codec.residual_nbytes),
            "base_offset": int(codec.base.offset), "residual_offset": int(codec.residual_offset),
            "base_center": np.asarray(codec.base.center, dtype=float).ravel().tolist(),
            "base_scale": np.asarray(codec.base.scale, dtype=float).tolist(),
            "n_blocks": int(dim) // 8, "code_nbytes": int(codec.nbytes),
        }
    return {
        "codec": "packed-d4", "dim": int(dim), "bits": int(codec.bits),
        "n_blocks": int(dim) // 4,
        "center": np.asarray(codec.center, dtype=float).ravel().tolist(),
        "scale": np.asarray(codec.scale, dtype=float).tolist(),
        "code_nbytes": int(codec.nbytes),
    }

NODE = r"""
const fs = require('fs');
const path = require('path');
const mod = require(process.argv[2]);
const meta = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
const vectors = JSON.parse(fs.readFileSync(process.argv[4], 'utf8'));
const codes = fs.readFileSync(process.argv[5]);
const n = meta.n, nb = meta.manifest.code_nbytes;
const enc = [], dec = [];
const out = new Float64Array(meta.manifest.dim);
for (let i = 0; i < n; i++) {
  const code = codes.subarray(i*nb, (i+1)*nb);
  const v = vectors[i];
  const e = mod.encodeVector(v, meta.manifest);
  enc.push(Buffer.from(e).toString('hex'));
  out.fill(0);
  mod.decodeInto(code, out, 0, meta.manifest);
  dec.push(Array.from(out));
}
process.stdout.write(JSON.stringify({encoded_hex: enc, decoded: dec}));
"""

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kernel", required=True); ap.add_argument("--dim", type=int, required=True)
    ap.add_argument("--base", type=int, required=True); ap.add_argument("--residual", type=int, default=0)
    ap.add_argument("--n", type=int, default=256); ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--mycelium", required=True); ap.add_argument("--out", required=True)
    args = ap.parse_args()
    from mycelium.store.lane_spec import LaneSpec
    spec = LaneSpec(args.kernel, args.dim, args.base, args.residual)
    vectors = np.random.default_rng(args.seed).normal(size=(args.n, args.dim))
    fitted = spec.make_transform().forward(vectors)
    codec = spec.make_codec(); codec.fit(fitted)
    codes = [codec.encode(v) for v in fitted]
    py_dec = np.asarray([codec.decode(c) for c in codes], dtype=np.float64)
    manifest = build_manifest(codec, args.kernel, args.dim)
    with tempfile.TemporaryDirectory(prefix="conf-") as td:
        td = Path(td)
        (td/"meta.json").write_text(json.dumps({"n": args.n, "manifest": manifest}))
        (td/"vectors.json").write_text(json.dumps(fitted.tolist()))
        (td/"codes.bin").write_bytes(b"".join(codes))
        (td/"node.js").write_text(NODE)
        snap = Path(args.mycelium)/"integrations/vant/lib/mycelium-snapshot.js"
        res = subprocess.run(["node", str(td/"node.js"), str(snap), str(td/"meta.json"),
                              str(td/"vectors.json"), str(td/"codes.bin")],
                             check=True, capture_output=True, text=True)
        node = json.loads(res.stdout)
    py_hex = [bytes(c).hex() for c in codes]
    enc_identical = py_hex == node["encoded_hex"]
    node_dec = np.asarray(node["decoded"], dtype=np.float64)
    max_diff = float(np.max(np.abs(node_dec - py_dec))) if py_dec.size else 0.0
    dec_exact = bool(np.array_equal(node_dec, py_dec))
    report = {
        "schema": "mycelium-lane-byte-conformance@1",
        "lane_id": spec.lane_id(), "kernel": args.kernel, "dim": args.dim,
        "base_bits": args.base, "residual_bits": args.residual,
        "count": args.n, "seed": args.seed, "code_nbytes": int(codec.nbytes),
        "python_encode_vs_node_encode_identical": enc_identical,
        "python_decode_vs_node_decode_exact": dec_exact,
        "decode_max_abs_diff": max_diff,
        "pass": bool(enc_identical and dec_exact),
    }
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))

if __name__ == "__main__":
    main()
