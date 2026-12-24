"""Recompute the crude rate floor for the registered profiles and write floor_data.json."""
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
_spec = importlib.util.spec_from_file_location("floor", ROOT / "projects" / "mycelium_db" / "floor.py")
floor = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(floor)

data = floor.compute()
Path(__file__).with_name("floor_data.json").write_text(json.dumps(data, indent=2) + "\n")
for profile, block in data.items():
    print(profile, "d=%d N=%d var=%.3f" % (block["dim"], block["N"], block["var"]))
    for row in block["lanes"]:
        print("  %-22s %4dB rec=%s floor=%.0f bits ratio=%.2f"
              % (row["lane_id"], row["bytes"], row["recall_at_10"], row["floor_bits"], row["ratio"]))
