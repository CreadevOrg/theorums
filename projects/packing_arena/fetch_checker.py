"""Clone the pinned checker into vendor/, at the commit named in a thread manifest."""

import argparse
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def pinned():
    for manifest in sorted((ROOT / "threads" / "packing-arena").glob("*/thread.toml")):
        with open(manifest, "rb") as f:
            pins = tomllib.load(f)["verify"].get("pins", {})
        if pins.get("repo") and pins.get("commit"):
            return pins["repo"], pins["commit"]
    return None, None


def main(argv=None):
    parser = argparse.ArgumentParser(description="fetch the pinned checker")
    repo, commit = pinned()
    parser.add_argument("--repo", default=repo)
    parser.add_argument("--commit", default=commit)
    parser.add_argument("--dir", default=str(ROOT / "vendor" / "packing-arena-verify"))
    args = parser.parse_args(argv)
    if not args.commit:
        raise SystemExit("no pinned commit: give --repo and --commit")
    target = Path(args.dir)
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
