from pathlib import Path
import json, re
from collections import Counter

here = Path(__file__).parent
root = here.parent
ledger = json.loads((here / "GBC_V41_COVERAGE.json").read_text())
rows = ledger["obligations"]
by_id = {row["id"]: row for row in rows}
assert len(by_id) == len(rows)
assert ledger["numbered_groups"] == list(range(1, 10))

seen, active = set(), set()
def visit(key):
    assert key not in active, f"dependency cycle at {key}"
    if key in seen:
        return
    active.add(key)
    for dep in by_id[key]["depends_on"]:
        assert dep in by_id, f"unknown dependency {dep}"
        visit(dep)
    active.remove(key)
    seen.add(key)

for key in by_id:
    visit(key)

for row in rows:
    assert row["tex_lines"][0] <= row["tex_lines"][1]
    if row["status"] == "candidate_source":
        source = (root / "project" / f'{row["module"]}.lean').read_text()
        name = row["declaration"].split(".")[-1]
        assert re.search(r"\\btheorem\\s+" + re.escape(name) + r"\\b", source)

sources = list((root / "project").glob("*.lean"))
for source in sources:
    text = source.read_text()
    assert not re.search(r"^\\s*(axiom|sorry|admit)\\b", text, re.M)

counts = Counter(row["status"] for row in rows)
proof_candidates = sum(len(re.findall(r"^theorem\\s+", f.read_text(), re.M)) for f in sources)
print("Obligations:", len(rows), dict(counts))
print("Dependency DAG and source-presence checks: PASS")
print("Lean theorem candidates:", proof_candidates, "(not compiler or kernel validation)")
