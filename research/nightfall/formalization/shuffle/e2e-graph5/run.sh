#!/usr/bin/env bash
set -euo pipefail
out="$(realpath -m "$1")"
mkdir -p "$out"
# Only this manuscript's final outstanding graph endpoint.
# Copy evidence even if the kernel or runner fails.
trap 'if [ -d graph-recovery ]; then cp -a graph-recovery/logs graph-recovery/receipt.json graph-recovery/*.lean "$out/" 2>/dev/null || true; fi' EXIT
curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)"
python3 research/nightfall/formalization/shuffle/recover_graph_shards.py 5 2>&1 | tee "$out/recovery.log"
cp graph-recovery/receipt.json graph-recovery/GraphTerminal5.lean "$out/"
cp -a graph-recovery/logs "$out/"
cp graph-recovery/objects/GraphTerminal5.olean "$out/"
git rev-parse HEAD > "$out/commit.txt"
sha256sum lean-toolchain research/nightfall/formalization/shuffle/recover_graph_shards.py graph-recovery/GraphTerminal5.lean > "$out/source.sha256"
