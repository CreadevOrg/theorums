"""Copy a thread into a public repository, where the certificate can be signed.

Packing Arena accepts a certificate only from a public repository of a personal account, so
the monorepo keeps the canonical files and this copies them out, one folder per case and one
workflow per case."""

import shutil
from pathlib import Path

WORKFLOW = """name: packing arena {id}
on: workflow_dispatch
jobs:
  certify:
    permissions:
      contents: read
      id-token: write
      attestations: write
    uses: Darkstorme697/PackingArena-Verify/.github/workflows/certify.yml@main
    with:
      family: {family}
      n: {n}
      kind: {kind}
      proof: cases/{id}/Proof.lean
"""


def run(folder, manifest, target):
    claim = manifest["claim"]
    case = claim["case"]
    kind = "optimal" if claim["kind"] == "optimality" else "lower_bound"
    proof = manifest["verify"]["proofs"][0]
    out = Path(target) / "cases" / manifest["id"]
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(folder / proof, out / "Proof.lean")
    flow = Path(target) / ".github" / "workflows" / ("packing-arena-%s.yml" % manifest["id"])
    flow.parent.mkdir(parents=True, exist_ok=True)
    flow.write_text(WORKFLOW.format(id=manifest["id"], family=claim["family"], n=case["n"], kind=kind))
    print("wrote %s and %s" % (out / "Proof.lean", flow))
    print("next: commit and push there, run the workflow, download the certificate artifact,")
    print("      paste it into %s, then: python3 -m tools.theorums submit %s --send"
          % (manifest["submit"]["payload"], manifest["id"]))
    return 0
