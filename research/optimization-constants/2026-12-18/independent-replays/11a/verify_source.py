import hashlib, pathlib, re, subprocess, sys
root=pathlib.Path(sys.argv[1]).resolve()
def git(*args): return subprocess.check_output(("git","-C",str(root),*args))
rev="3acfd50db9c0bde9f3f80f08f254236f07416782"
if git("rev-parse", "HEAD").decode().strip()!=rev:
    raise ValueError("wrong pinned author source")
sharp="lean/sharp/"
allowed={sharp+"Poincare11b/FcBounds.lean",sharp+"Poincare11b/ZSeries.lean"}
d=set(git("diff","--name-only","HEAD").decode().splitlines())
if d!=allowed: raise ValueError(f"unexpected changed files: {d}")
authors=[p for p in git("ls-tree","-r","--name-only","HEAD","--",sharp).decode().splitlines() if p.endswith(".lean")]
def pieces(b):
    # In these two files the simple import commands all begin in col 1,
    # on a standalone line. Nothing else is removed.
    return b"".join(line for line in b.splitlines(keepends=True)
                    if not re.fullmatch(rb"import Mathlib(?:[.]\w+)*\r?\n",line))
for p in authors:
    orig=git("show",f"HEAD:{p}"); mod=(root/p).read_bytes()
    if p in allowed:
        if pieces(orig)!=pieces(mod): raise ValueError(f"non-import content changed: {p}")
    elif orig!=mod: raise ValueError(f"unapproved theorem source change: {p}")
    if pathlib.Path(p).name in {"Main.lean","LB3.lean","Defs.lean","Axioms.lean"}:
        print(p, "byte-identical SHA256", hashlib.sha256(orig).hexdigest())
print(len(authors),"author Lean files checked; exactly two import-only edits.")
