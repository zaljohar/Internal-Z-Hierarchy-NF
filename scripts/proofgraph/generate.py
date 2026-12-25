"""Build a self-contained Graphviz explorer from the checked Lean environment."""
import argparse
import base64
from collections import Counter, defaultdict, deque
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
ROOT = "IZ.results"
CONCLUSION_LABEL = "Main results"
STATEMENT = "NF has a model ⇔ the acyclic ℤ-hierarchy has a model; with the results on H_ℤ"
PROOF_LABELS = {"IZ." + n: label for n, label in {
    "acyclic_iff_nf": "Acyclicity theorem",
    "no_univ": "No universal set",
    "Sm.isHZA_strU": "Acyclic model from NF",
    "Sm.elem": "Stratified elementarity",
    "Sm.mover": "Moving bounded sets",
    "Sm.cut": "Cutting the chain",
    "hza_to_nf": "Acyclic theory gives NF",
    "con_main": "Equiconsistency, syntactic",
    "main": "Equiconsistency, for models",
    "nf_interprets_hz": "NF interprets H_ℤ",
    "hzb_interprets_nf": "H⁻_ℤ interprets NF",
    "hartogs": "Hartogs obstruction",
    "F_perm": "F is a permutation",
    "union_inter": "Union and intersection",
    "sep_tier": "Automatic stratification",
    "F_set_iff": "F is a set iff Counting",
    "isHZ_str": "Model of H_ℤ from NF",
    "isNF_tier": "Each tier is a model of NF",
    "infinity": "NF proves Infinity",
    "chain": "The chain is connected",
    "noFix": "T(m) + 1 ≠ m",
    "no_cycle": "The chain has no cycle",
    "translate": "Translation to the tiers",
    "g_inj": "g is injective off ∅",
    "sat_def": "Stratified satisfaction",
    "uniform_model": "Uniform definability",
    "FOL.complete": "Completeness theorem",
    "FOL.model_ex": "Model existence",
    "FOL.sound": "Soundness",
}.items()}
OVERVIEW = ["IZ." + n for n in ("acyclic_iff_nf", "no_univ", "Sm.isHZA_strU",
            "Sm.elem", "con_main", "nf_interprets_hz", "hzb_interprets_nf", "hartogs",
            "F_set_iff", "main", "isHZ_str", "isNF_tier", "chain", "infinity", "FOL.complete",
            "FOL.model_ex")]
MILESTONES = list(PROOF_LABELS)
BASE = {"Classical.choice", "propext", "Quot.sound"}
VIZ = "node_modules/@viz-js/viz/dist/viz-global.js"
FIELDS = ("typeDeps", "valueDeps", "extraDeps")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_rows(path):
    nodes = {}
    with path.open(encoding="utf8") as src:
        for i, line in enumerate(src, 1):
            row = json.loads(line)
            require(row["name"] not in nodes, f"Duplicate declaration {row['name']}")
            nodes[row["name"]] = row
    return nodes


def deps(row):
    return set().union(*(row[f] for f in FIELDS))


def traverse(nodes, root):
    """A breadth-first predecessor tree."""
    parent = {root: None}
    todo = deque([root])
    while todo:
        x = todo.popleft()
        for y in sorted(deps(nodes[x])):
            if y not in parent:
                parent[y] = x
                todo.append(y)
    return parent


def status(kind, axioms):
    if "sorryAx" in axioms:
        return "sorry"
    if set(axioms) - BASE:
        return "extra" if kind == "axiom" else "conditional"
    if kind == "axiom":
        return "standard"
    return "verified" if kind == "theorem" else "definition"


def classify(nodes):
    """Propagate axioms backwards along all references and compare with Lean's own answer."""
    rev = defaultdict(list)
    for name, row in nodes.items():
        for dep in deps(row):
            require(dep in nodes, f"Unresolved edge {name} -> {dep}")
            rev[dep].append(name)
    used = defaultdict(set)
    for n, row in nodes.items():
        if row["kind"] != "axiom":
            continue
        todo = [n]
        while todo:
            x = todo.pop()
            if n not in used[x]:
                used[x].add(n)
                todo.extend(rev[x])
    for name, row in nodes.items():
        if row["project"] and row["kind"] == "theorem":
            require(set(row["axioms"]) == used[name],
                    f"Axiom mismatch for {name}: Lean {row['axioms']}, graph {used[name]}")
        row["axioms"] = sorted(used[name])
        row["status"] = status(row["kind"], used[name])


def check_audit(nodes, project):
    targets = re.findall(r"^#print axioms (.+)$", (project / "Audit.lean").read_text(), re.M)
    root = nodes[ROOT]
    require(root["kind"] == "theorem" and root["status"] == "verified", "Root not verified")
    require(not root["hypotheses"], "The root must not have hypotheses")
    local = [n for n, r in nodes.items() if r["project"]]
    thms = [n for n in local if nodes[n]["kind"] == "theorem"]
    reachable = traverse(nodes, ROOT)
    for n in MILESTONES:
        require(n in reachable, "Unreachable milestone " + n)
    for n in targets:
        require(n in nodes and nodes[n]["status"] == "verified", "Missing audit theorem " + n)
    require(set(root["axioms"]) == BASE, "Unexpected root axioms")
    require(all(nodes[n]["status"] in {"verified", "definition"} for n in local), "Unexpected project axiom")
    return {"root": ROOT, "project": len(local), "theorems": len(thms), "total": len(nodes),
            "edges": sum(len(deps(r)) for r in nodes.values()), "reachable": len(reachable),
            "reachableTheorems": sum(n in reachable for n in thms),
            "statement": STATEMENT, "conclusionLabel": CONCLUSION_LABEL,
            "axioms": root["axioms"], "proofLabels": PROOF_LABELS,
            "statuses": dict(Counter(nodes[n]["status"] for n in local)),
            "targets": targets, "milestones": MILESTONES}


def add_sources(nodes, project):
    """Project sources are embedded in the page; core declarations link to Lean's repository."""
    version = (project / "lean-toolchain").read_text().strip().split(":")[-1]
    sources = {}
    for r in nodes.values():
        rel = r["module"].replace(".", "/") + ".lean"
        if r["project"]:
            if r["module"] not in sources:
                sources[r["module"]] = (project / rel).read_text()
            require(0 <= r["line"] <= len(sources[r["module"]].splitlines()), f"Invalid source for {r['name']}")
            r["source"] = ""
        else:
            r["source"] = (f"https://github.com/leanprover/lean4/blob/{version}/src/{quote(rel)}"
                           + (f"#L{r['line']}" if r["line"] else "")) if r["module"] else ""
    return sources


def trace(parents, targets):
    """The declarations on one shortest path to each target."""
    included = set()
    for name in targets:
        while name is not None and name not in included:
            included.add(name)
            name = parents[name]
    return included


def overview(nodes, parents):
    """The chosen results with all dependencies between them.  An edge is `direct` if one
    declaration refers to the other, and otherwise stands for a path through others."""
    keep = [ROOT, *OVERVIEW]
    reach = {n: set(traverse(nodes, n)) & set(keep) - {n} for n in keep}
    edges = []
    for a in keep:
        for b in sorted(reach[a]):
            if not any(b in reach[c] for c in reach[a]):
                edges.append([a, b, b in deps(nodes[a])])
    return edges


def module_graph(nodes, project):
    """References between modules, transitively reduced, with counts."""
    count = Counter()
    for r in nodes.values():
        if r["project"]:
            for d in deps(r):
                if nodes[d]["project"] and nodes[d]["module"] != r["module"]:
                    count[r["module"], nodes[d]["module"]] += 1
    mods = sorted({r["module"] for r in nodes.values() if r["project"]})
    succ = {m: {b for a, b in count if a == m} for m in mods}

    def reach(m):
        seen, todo = set(), list(succ[m])
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(succ[x])
        return seen
    closure = {m: reach(m) for m in mods}
    require(all(m not in closure[m] for m in mods), "Cyclic modules")
    edges = [[a, b, n] for (a, b), n in sorted(count.items())
             if not any(b in closure[c] for c in succ[a])]
    info = {}
    for m in mods:
        text = (project / (m.replace(".", "/") + ".lean")).read_text()
        doc = re.match(r"/-(.*?)-/", text, re.S)
        rows = [r for r in nodes.values() if r["module"] == m]
        info[m] = {"doc": " ".join(doc[1].split()) if doc else "", "lines": len(text.splitlines()),
                   "theorems": sum(r["kind"] == "theorem" for r in rows), "declarations": len(rows),
                   "uses": sorted(succ[m]), "usedBy": sorted(a for a in mods if m in succ[a])}
    return {"info": info, "edges": edges}


def script(text):
    """Inline JavaScript.  The closing tag must not occur in it."""
    return "<script>" + re.sub(r"</(script)", r"<\\/\1", text, flags=re.I) + "</script>"


def dot_quote(text):
    return json.dumps(text, ensure_ascii=False)


def static_svg(name, lines, out, title):
    dot = "\n".join(['digraph proof {', 'graph [ranksep=0.48,nodesep=0.26,pad=0.3,bgcolor="#fafbf9"];',
                     'node [style="filled,rounded",shape=box,fontname="Arial",fontsize=10,'
                     'fontcolor="#142c3a",color="#a2b5be",fillcolor="#e5edf4",margin="0.16,0.12"];',
                     'edge [color="#738695",arrowsize=0.65,fontname="Arial",fontsize=9];',
                     f'graph [labelloc=t,label={dot_quote(title)},fontname="Georgia",fontsize=15,'
                     'fontcolor="#143d38"];', *lines, "}"])
    (out / (name + ".dot")).write_text(dot)
    svg = subprocess.check_output(["node", str(HERE / "render.cjs")], input=dot.encode())
    require(b"</svg>" in svg, "Rendering failed: " + name)
    (out / (name + ".svg")).write_bytes(svg)


def declaration_lines(nodes, edges):
    colors = {"verified": "#d6f4e7", "standard": "#e9e3fa"}
    for n in sorted({n for e in edges for n in e[:2]}):
        title = PROOF_LABELS.get(n, CONCLUSION_LABEL if n == ROOT else nodes[n]["display"])
        yield (f'{dot_quote(n)} [label={dot_quote(title)},tooltip={dot_quote(n)},'
               f'fillcolor="{colors.get(nodes[n]["status"], "#e5edf4")}",URL={dot_quote("index.html#deps/" + quote(n))}];')
    for a, b, direct in edges:
        require(not direct or b in deps(nodes[a]), f"Nonexistent edge {a} -> {b}")
        yield f'{dot_quote(a)} -> {dot_quote(b)} [style={"solid" if direct else "dashed"}];'


def build_site(nodes, stats, sources, project, out):
    parents = traverse(nodes, ROOT)
    stats["overview"] = overview(nodes, parents)
    shown = trace(parents, stats["axioms"])
    stats["foundations"] = sorted((parents[n], n) for n in shown if parents[n])
    stats["modules"] = module_graph(nodes, project)
    static_svg("overview", declaration_lines(nodes, stats["overview"]), out, STATEMENT)
    static_svg("foundations", declaration_lines(nodes, [(a, b, True) for a, b in stats["foundations"]]),
               out, "One shortest path from the results to each axiom")
    short = lambda m: m.removeprefix("InternalZ.")
    static_svg("modules", [f'{dot_quote(short(m))} [URL="index.html#modules"];' for m in stats["modules"]["info"]] +
               [f'{dot_quote(short(a))} -> {dot_quote(short(b))};' for a, b, _ in stats["modules"]["edges"]],
               out, "Modules (transitively reduced)")
    raw = "".join(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n"
                  for _, row in sorted(nodes.items())).encode()
    compressed = gzip.compress(raw, compresslevel=6, mtime=0)
    stats["graphSha256"] = hashlib.sha256(compressed).hexdigest()
    (out / "graph.ndjson.gz").write_bytes(compressed)
    (out / "audit.json").write_text(json.dumps(stats, ensure_ascii=False, indent=2) + "\n")
    # One self-contained page: it can be opened from disk, sent by mail or put on a web server.
    data = ("const AUDIT=" + json.dumps(stats) + ";\nconst DATA='" + base64.b64encode(compressed).decode()
            + "';\nconst SOURCES=" + json.dumps(sources) + ";\n")
    page = (HERE / "index.html").read_text()
    mark = "data:image/svg+xml;base64," + base64.b64encode((HERE / "mark.svg").read_bytes()).decode()
    for old, new in (('<link rel="stylesheet" href="style.css">',
                      "<style>" + (HERE / "style.css").read_text() + "</style>"),
                     ('<script src="viz.js"></script>', script((HERE / VIZ).read_text())),
                     ('<script src="graph.js"></script>', script(data)),
                     ('<script src="explorer.js"></script>', script((HERE / "explorer.js").read_text()))):
        require(page.count(old) == 1, "Template: " + old)
        page = page.replace(old, new)
    (out / "index.html").write_text(page.replace('"mark.svg"', f'"{mark}"'))
    print(json.dumps({k: v for k, v in stats.items() if isinstance(v, int)}, indent=2))
    print("GRAPH_AUDIT_PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("project", "rows", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--repo", default="", help="owner/repository, if published")
    parser.add_argument("--sha", default="")
    args = parser.parse_args()
    require(not args.repo or re.fullmatch(r"[\w.-]+/[\w.-]+", args.repo), "Expected owner/repository")
    nodes = read_rows(args.rows)
    classify(nodes)
    stats = check_audit(nodes, args.project)
    stats.update(repo=args.repo, sha=args.sha,
                 lean=(args.project / "lean-toolchain").read_text().strip().split(":")[-1])
    args.out.mkdir(parents=True, exist_ok=True)
    sources = add_sources(nodes, args.project)
    build_site(nodes, stats, sources, args.project, args.out)


if __name__ == "__main__":
    main()
