"""Axiom allowlist for the endpoints and a scan of the sources."""
from pathlib import Path
import re
root = Path(__file__).resolve().parents[1]
log = (root / "verification/axioms.log").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = re.findall(r"^#print axioms (.+)$", (root / "Audit.lean").read_text(), re.M)
assert {"IZ.main", "IZ.Dir.boffa_to_hza", "IZ.Dir.zf_to_hza", "IZ.Dir.Sh.inf"} <= set(names)
for n in names:
    m = re.search(r"'" + re.escape(n) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    assert m, "missing audit " + n
    used = {a.strip() for a in (m[1] or "").split(",") if a.strip()}
    assert used <= allowed, (n, used - allowed)
    print("PASS", n, sorted(used))
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|debug\.skipKernelTC)\b")
for p in [*sorted(root.glob("InternalZ/**/*.lean")), root / "InternalZ.lean", root / "Tests.lean"]:
    code = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S)
    code = re.sub(r"--.*", "", code)
    m = bad.search(code)
    assert not m, (p, m)
print("PASS: axiom allowlist and source scan")
