"""Generate the 224-lane grid and run the browser JS codec conformance."""

from __future__ import annotations

import json
import subprocess
import tempfile
from pathlib import Path

import numpy as np

from mycelium.lane_lab import generate_specs

ROOT = Path("/workspace/mycelium")
DIMS = (64, 128, 384, 768)
FIT = 16
PROBES = 2


def main():
    rng = np.random.default_rng(20261215)
    corpora = {}
    cases = []
    for dim in DIMS:
        data = rng.normal(0.0, 1.0, (FIT + PROBES, dim)).astype(np.float32)
        fit, probes = data[:FIT], data[FIT:]
        corpora[str(dim)] = {"fit": fit.tolist(), "probes": probes.tolist()}
        for lane in generate_specs(dim):
            codec = lane.make_codec()
            codec.fit(fit.astype(float))
            codes = [
                codec.encode(np.asarray(vector, dtype=np.float32).astype(float))
                for vector in probes
            ]
            cases.append({
                "name": lane.lane_id(),
                "lane_id": lane.lane_id(),
                "dim": dim,
                "kernel": lane.kernel,
                "base_bits": lane.base_bits,
                "residual_bits": lane.residual_bits,
                "codes_hex": [code.hex() for code in codes],
                "decoded_hex": [
                    codec.decode(code).astype("<f4").tobytes().hex()
                    for code in codes
                ],
            })
    payload = {
        "schema": "mycelium-browser-grid@1",
        "dims": list(DIMS),
        "fit_count": FIT,
        "probe_count": PROBES,
        "corpora": corpora,
        "cases": cases,
    }
    with tempfile.TemporaryDirectory(prefix="mycelium-browser-") as directory:
        fixture = Path(directory) / "fixture.json"
        fixture.write_text(json.dumps(payload), encoding="utf-8")
        result = subprocess.run(
            [
                "node", str(ROOT / "experiments/lane_browser_conformance.mjs"),
                "--fixture", str(fixture), "--json",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
    summary = json.loads(result.stdout)
    Path("receipts/browser_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
