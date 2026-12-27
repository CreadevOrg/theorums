"""Fetch the checker: the pinned judge, or the live deposit rules.

The judge is pinned by commit (`verify.pins`), because a proof is judged by a known version of
Lean and Mathlib. The deposit gate is not: it decides from the live record, so it wants `main`
of the arena and the rules the site publishes with. Two checkouts, two purposes:

    python3 projects/packing_arena/fetch_checker.py                 # pinned, into vendor/
    python3 projects/packing_arena/fetch_checker.py --live          # main, sparse, for a deposit
"""

import argparse
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LIVE = ROOT / "vendor" / "packing-arena-main"
# What the deposit gate reads: the modules, the deposit rules, the families and Definitions.lean.
SPARSE = ("packing_verify", "tools", "/data/families.json", "/lean/Definitions.lean", "/lean/lean-toolchain")


def pinned():
    for manifest in sorted((ROOT / "threads" / "packing-arena").glob("*/thread.toml")):
        with open(manifest, "rb") as f:
            pins = tomllib.load(f)["verify"].get("pins", {})
        if pins.get("repo") and pins.get("commit"):
            return pins["repo"], pins["commit"]
    return None, None


def main(argv=None):
    parser = argparse.ArgumentParser(description="fetch the checker")
    repo, commit = pinned()
    parser.add_argument("--repo", default=repo)
    parser.add_argument("--commit", default=commit)
    parser.add_argument("--dir", help="where to put it (default: vendor/packing-arena-verify, or --live's folder)")
    parser.add_argument("--live", action="store_true",
                        help="main of the arena, sparse: the deposit rules and the live families")
    args = parser.parse_args(argv)
    if args.live:
        target = Path(args.dir or LIVE)
        if target.is_dir():
            print("already at %s" % target)
            return 0
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "-q", "--depth", "1", "--filter=blob:none", "--sparse",
                        "https://github.com/%s" % args.repo, str(target)], check=True)
        subprocess.run(["git", "-C", str(target), "sparse-checkout", "set", "--no-cone", *SPARSE], check=True)
        print("checked out %s at main into %s" % (args.repo, target))
        return 0
    if not args.commit:
        raise SystemExit("no pinned commit: give --repo and --commit")
    target = Path(args.dir or ROOT / "vendor" / "packing-arena-verify")
    if target.is_dir():
        print("already at %s" % target)
        return 0
    target.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "init", "-q", str(target)], check=True)
    subprocess.run(["git", "-C", str(target), "remote", "add", "origin",
                    "https://github.com/%s.git" % args.repo], check=True)
    subprocess.run(["git", "-C", str(target), "fetch", "-q", "--depth", "1", "origin", args.commit], check=True)
    subprocess.run(["git", "-C", str(target), "checkout", "-q", "FETCH_HEAD"], check=True)
    print("checked out %s at %s" % (args.repo, args.commit))
    return 0


if __name__ == "__main__":
    sys.exit(main())
