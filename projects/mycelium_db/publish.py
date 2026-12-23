"""Copy a codec-proposal thread into a mycelium checkout for maintainer review.

The mycelium repository keeps promotion in the maintainer's hands (``labs/LANE_DEFAULT.md``),
so this never edits a default lane, a release constant, or an existing collection. It writes a
new folder, ``labs/reports/lane-proposals/<thread-id>/``, and refuses to overwrite one. It
does not commit, push, or open a pull request.
"""

from __future__ import annotations

import shutil
from pathlib import Path

FILES = ("proposal.json", "report.json", "notes.md")


def run(folder, manifest, target):
    target = Path(target).resolve()
    if not (target / ".git").is_dir():
        raise SystemExit("%s is not a git repository" % target)
    folder = Path(folder)
    out = target / "labs" / "reports" / "lane-proposals" / manifest["id"]
    if out.exists() and any(out.iterdir()):
        raise SystemExit("%s already exists and is not empty; refusing to overwrite" % out)
    out.mkdir(parents=True, exist_ok=True)
    for name in FILES:
        source = folder / name
        if source.is_file():
            shutil.copyfile(source, out / name)
    receipts = folder / "receipts"
    if receipts.is_dir():
        shutil.copytree(receipts, out / "receipts", dirs_exist_ok=True)
    shutil.copyfile(folder / "thread.toml", out / "thread.toml")
    print("wrote %s" % out)
    print("next: a maintainer reviews the proposal and its receipts; promotion stays their call.")
    print("      this adapter never edits a default lane, commits, pushes, or opens a pull request.")
    return 0
