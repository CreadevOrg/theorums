"""Issue #31 item 1: confirm the finite-decode fix and cover native/batch/verify."""

from __future__ import annotations

import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

from mycelium import MyceliumDB
from mycelium.lane_lab import build_corpus
from mycelium.store.lane_spec import LaneSpec

LANES = (
    "d4.v1.d64.b4.q8.t1-hadamard-s123",
    "e8.v1.d64.b8.q5.r5.t1-hadamard-s123",
    "e8.v1.d64.b8.q6.r5.t1-hadamard-s123",
)
FIT = build_corpus(64, 64, clusters=8, seed=3301)


def codes_offset(raw: bytes) -> int:
    offset = 6
    manifest_len = struct.unpack("<I", raw[offset : offset + 4])[0]
    offset += 4 + manifest_len
    return offset + 4


def fuzz_lane(lane: str, mode: str) -> dict:
    spec = LaneSpec.from_lane_id(lane)
    codec = spec.make_codec()
    codec.fit(FIT)
    row = {"lane": lane, "mode": mode, "bytes_per_code": int(codec.nbytes)}
    checks = {}
    for name, payload in {
        "zeros": b"\x00" * codec.nbytes,
        "ones": b"\xff" * codec.nbytes,
    }.items():
        try:
            out = codec.decode(payload)
            checks[name] = {"raised": False, "finite": bool(np.all(np.isfinite(out)))}
        except Exception as error:  # noqa: BLE001
            checks[name] = {"raised": True, "type": type(error).__name__}
    try:
        batch = codec.decode_batch([b"\xff" * codec.nbytes, b"\xff" * codec.nbytes])
        checks["batch_ones"] = {
            "raised": False,
            "finite": bool(np.all(np.isfinite(batch))),
        }
    except Exception as error:  # noqa: BLE001
        checks["batch_ones"] = {"raised": True, "type": type(error).__name__}
    rng = np.random.default_rng(7)
    raised = nonfinite = 0
    for _ in range(200):
        payload = rng.integers(0, 256, size=codec.nbytes, dtype=np.uint8).tobytes()
        try:
            out = codec.decode(payload)
            if not np.all(np.isfinite(out)):
                nonfinite += 1
        except Exception:  # noqa: BLE001
            raised += 1
    row["length_checks"] = checks
    row["random_codes"] = 200
    row["random_raised"] = raised
    row["random_nonfinite"] = nonfinite
    return row


def corrupt_snapshot_verify(dim: int = 64, bits: int = 8, residual: int = 5) -> dict:
    with tempfile.TemporaryDirectory(prefix="mycelium-verify-") as directory:
        root = Path(directory)
        db_path = root / "db.myc"
        snapshot = root / "snap.mycs"
        db = MyceliumDB.open(
            db_path,
            dim=dim,
            compact=True,
            compact_codec="packed-residual-e8",
            compact_bits=bits,
            residual_bits=residual,
            auto_flush=False,
        )
        rng = np.random.default_rng(3301)
        for index in range(8):
            db.put(f"k{index}", rng.normal(size=dim), {"index": index})
        db.flush()
        db.export_portable(snapshot, checksum=False)
        db.close()

        raw = bytearray(snapshot.read_bytes())
        offset = codes_offset(raw)
        width = 4 + (dim // 8) * (bits * 8 + 1) // 8 + (dim * residual) // 8
        raw[offset : offset + width] = b"\xff" * width
        snapshot.write_bytes(bytes(raw))

        result = {"width": width}
        try:
            MyceliumDB.open_portable(snapshot)
            result["open_corrupt"] = {"raised": False}
        except Exception as error:  # noqa: BLE001
            result["open_corrupt"] = {
                "raised": True,
                "type": type(error).__name__,
                "message": str(error),
            }

        clean = root / "clean.mycs"
        db = MyceliumDB.open(
            db_path,
            dim=dim,
            compact=True,
            compact_codec="packed-residual-e8",
            compact_bits=bits,
            residual_bits=residual,
            auto_flush=False,
        )
        db.export_portable(clean, checksum=False)
        db.close()
        reopened = MyceliumDB.open_portable(clean)
        try:
            reopened.store._codes[0] = b"\xff" * width
            result["verify_in_memory"] = {"raised": False, "ok": reopened.verify().get("ok")}
        except Exception as error:  # noqa: BLE001
            result["verify_in_memory"] = {
                "raised": True,
                "type": type(error).__name__,
                "message": str(error),
            }
        finally:
            reopened.close()
        return result


def native_availability() -> dict:
    out = {}
    for mode in ("off", "on", "shadow"):
        env = dict(os.environ, MYCELIUM_NATIVE=mode)
        result = subprocess.run(
            [sys.executable, "-c", "from mycelium.store import native; print(native.available())"],
            capture_output=True,
            text=True,
            env=env,
        )
        out[mode] = {
            "returncode": result.returncode,
            "stdout": result.stdout.strip(),
            "stderr": result.stderr.strip().splitlines()[-1] if result.stderr.strip() else "",
        }
    return out


def main():
    rows = []
    from mycelium.store import native as native_module

    for mode in ("off", "on", "shadow"):
        os.environ["MYCELIUM_NATIVE"] = mode
        if mode == "on" and not native_module.available():
            rows.append({"mode": "on", "error": "MYCELIUM_NATIVE=on but mycelium_core is not installed"})
            continue
        for lane in LANES:
            try:
                rows.append(fuzz_lane(lane, mode))
            except Exception as error:  # noqa: BLE001
                rows.append({"lane": lane, "mode": mode, "error": f"{type(error).__name__}: {error}"})
    report = {
        "schema": "mycelium-decode-native-fuzz@1",
        "native": native_availability(),
        "rows": rows,
        "verify_corrupt_snapshot": corrupt_snapshot_verify(),
    }
    Path("receipts/native_fuzz.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
