"""Property test: Python and Node agree bit-for-bit over the whole valid LaneSpec grid.

Draws every lane in ``generate_specs`` for dims 64/128/384/768 (d4 q2..q8 and e8 base/residual
2..8), fits each on a seeded corpus, encodes the same vectors in Python and in the repo's Node
codec core, and asserts:

* Python encode == Node encode (hex),
* Python decode == Node decode (exact float64),
* decode is total (finite, right shape),
* Python encode is deterministic.

A small committed golden set (``golden.json``) pins exact bytes for a few canonical lanes.

    python property_conformance.py --mycelium /workspace/mycelium --out report.json
    python property_conformance.py --mycelium /workspace/mycelium --write-golden golden.json
"""
from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

import numpy as np

NODE = r"""
const fs = require('fs');
const mod = require(process.argv[2]);
const data = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
const out = [];
for (const e of data.entries) {
  const buf = Buffer.from(e.codes_hex, 'hex');
  const nb = e.manifest.code_nbytes;
  const dim = e.manifest.dim;
  const enc = [], dec = [];
  for (let i = 0; i < e.vectors.length; i++) {
    const code = buf.subarray(i * nb, (i + 1) * nb);
    const o = new Float64Array(dim);
    enc.push(Buffer.from(mod.encodeVector(e.vectors[i], e.manifest)).toString('hex'));
    mod.decodeInto(code, o, 0, e.manifest);
    dec.push(Array.from(o));
  }
  out.push({lane_id: e.lane_id, encoded_hex: enc, decoded: dec});
}
process.stdout.write(JSON.stringify(out));
"""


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


def run_lanes(repo, lanes, seed=7, n=8):
    from mycelium.store.lane_spec import LaneSpec
    entries = []
    py = {}
    for kernel, dim, base, residual in lanes:
        spec = LaneSpec(kernel, dim, base, residual)
        vectors = np.random.default_rng(seed + dim + base).normal(size=(n, dim))
        fitted = spec.make_transform().forward(vectors)
        codec = spec.make_codec(); codec.fit(fitted)
        codes = [codec.encode(v) for v in fitted]
        assert all(codec.encode(v) == c for v, c in zip(fitted, codes)), "python encode not deterministic"
        decoded = np.asarray([codec.decode(c) for c in codes], dtype=np.float64)
        entries.append({
            "lane_id": spec.lane_id(),
            "manifest": build_manifest(codec, kernel, dim),
            "vectors": fitted.tolist(),
            "codes_hex": b"".join(codes).hex(),
        })
        py[spec.lane_id()] = {"hex": [bytes(c).hex() for c in codes], "dec": decoded,
                              "nbytes": int(codec.nbytes)}
    snap = Path(repo) / "integrations/vant/lib/mycelium-snapshot.js"
    with tempfile.TemporaryDirectory(prefix="prop-") as td:
        td = Path(td)
        (td / "in.json").write_text(json.dumps({"entries": entries}))
        (td / "node.js").write_text(NODE)
        res = subprocess.run(["node", str(td / "node.js"), str(snap), str(td / "in.json")],
                             check=True, capture_output=True, text=True)
        node = json.loads(res.stdout)
    return py, {row["lane_id"]: row for row in node}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mycelium", required=True)
    ap.add_argument("--out")
    ap.add_argument("--write-golden")
    ap.add_argument("--dims", default="64,128,384,768")
    args = ap.parse_args()

    golden_lanes = [("d4", 64, 8, 0), ("e8", 64, 6, 5), ("e8", 64, 4, 4),
                    ("e8", 128, 5, 6), ("d4", 128, 8, 0), ("e8", 384, 5, 6), ("d4", 768, 8, 0)]

    if args.write_golden:
        py, _ = run_lanes(args.mycelium, golden_lanes, seed=7, n=8)
        golden = {lid: {"hex": py[lid]["hex"], "code_nbytes": py[lid]["nbytes"]} for lid in py}
        Path(args.write_golden).write_text(json.dumps(golden, indent=2) + "\n")
        print("wrote", args.write_golden, "with", len(golden), "lanes")
        return

    from mycelium.store.lane_spec import LaneSpec
    lanes = []
    for dim in [int(x) for x in args.dims.split(",")]:
        for bits in range(2, 9):
            lanes.append(("d4", dim, bits, 0))
        for base in range(2, 9):
            for residual in range(2, 9):
                lanes.append(("e8", dim, base, residual))
    py, node = run_lanes(args.mycelium, lanes, seed=7, n=8)

    failures = []
    for lane in lanes:
        spec = LaneSpec(*lane)
        lid = spec.lane_id()
        p, q = py[lid], node[lid]
        if p["hex"] != q["encoded_hex"]:
            failures.append({"lane": lid, "check": "encode"})
        nd = np.asarray(q["decoded"], dtype=np.float64)
        if nd.shape != p["dec"].shape or not np.array_equal(nd, p["dec"]):
            failures.append({"lane": lid, "check": "decode"})
        if not np.all(np.isfinite(nd)):
            failures.append({"lane": lid, "check": "finite"})

    golden_path = Path(__file__).with_name("golden.json")
    golden_ok = None
    if golden_path.is_file():
        golden = json.loads(golden_path.read_text())
        gpy, _ = run_lanes(args.mycelium, golden_lanes, seed=7, n=8)
        golden_ok = all(golden[lid]["hex"] == gpy[lid]["hex"] for lid in golden)

    report = {
        "schema": "mycelium-lane-property-conformance@1",
        "dims": [int(x) for x in args.dims.split(",")],
        "specs_tested": len(lanes),
        "vectors_per_spec": 8,
        "failures": failures,
        "pass": not failures,
        "golden_present": golden_ok is not None,
        "golden_pass": golden_ok,
    }
    if args.out:
        Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("specs_tested", "pass", "failures", "golden_pass")}))


if __name__ == "__main__":
    main()
