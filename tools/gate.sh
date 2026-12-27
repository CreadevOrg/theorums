#!/bin/sh
# The whole gate in one command: thread lint, task store, container, keystone content.
set -e
cd "$(dirname "$0")/.."
python3 -m tools.theorums lint
PATH="/workspace/tooling/node_modules/.bin:$PATH" creadev-tasks check tasks
node "${DOTTHIS:-/workspace/dotthis}/scripts/doctor.cjs" .this
python3 tools/this_keystone.py --verify
