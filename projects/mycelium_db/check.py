"""Cheap check of a mycelium-db codec proposal.

Runs the pinned arena validator and an independent recomputation on ``proposal.json`` and
``report.json`` (see ``arena.validate``). No network, and no code from the thread is run.

Exit 0 when the numbers reproduce, or when no pinned mycelium checkout is present (pending,
the packing-arena convention). Exit non-zero when the checkout is present and the numbers do
not reproduce, or when ``THEORUMS_REQUIRE_MYCELIUM=1`` and the checkout is missing.
"""

from . import arena


def run(folder, manifest):
    code, _ = arena.validate(folder, manifest)
    return code
