#!/usr/bin/env bash
set -euo pipefail
out="$(realpath -m "$1")"
mkdir -p "$out"/objects "$out"/logs
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)"
lean --version | tee "$out/lean-version.txt"
python3 - "$out/lean-version.txt" <<'PY'
import json,sys
from pathlib import Path
lock=json.loads(Path("docs/lean-compiler-lock.json").read_text())
assert lock["lean_source_commit"] in Path(sys.argv[1]).read_text()
assert lock["toolchain"]==Path("lean-toolchain").read_text().strip()
PY
gh api /repos/d3lefts/d3lefts/actions/artifacts/15358245017/zip > "$tmp/core.zip"
printf '%s  %s\n' e4d3d639fc5e5e07ae3e6a4efc00ad95f319ddfb1fcc0ca23e80ea583dcb614e "$tmp/core.zip" | sha256sum -c -
unzip -q "$tmp/core.zip" -d "$tmp/core"
export LEAN_PATH="$out/objects"
find "$tmp/core" -name '*.olean' -exec cp '{}' "$LEAN_PATH/" \;
test -s "$LEAN_PATH/ShuffleGraphCounts.olean"
src=research/nightfall/formalization/shuffle/ShuffleGraphSemantics.lean
lean -o "$LEAN_PATH/ShuffleGraphSemantics.olean" "$src" 2>&1 | tee "$out/logs/semantics.log"
python3 - "$out/logs/semantics.log" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
assert not re.search(r"sorryAx|Lean\.ofReduceBool|_native|error:",s)
for name in ("decodeRev_rankRev","decodeRev_nodup","deletion_standardize","cuts_inc_exists","cuts_dec_exists","exactMatch_correct"):
    full="Nightfall.Shuffle.Graph."+name
    m=re.search(r"^'"+re.escape(full)+r"' depends on axioms: \[([^\]]*)\]",s,re.M)
    assert (m and set(x.strip() for x in m.group(1).split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"}) or f"'{full}' does not depend on any axioms" in s, full
PY
git rev-parse HEAD > "$out/commit.txt"
sha256sum lean-toolchain docs/lean-compiler-lock.json "$src" > "$out/inputs.sha256"
