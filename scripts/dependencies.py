#!/usr/bin/env -S python3 -I
"""Write docs/DEPENDENCIES.md: the graph of the dependencies between the results, read from the Lean proofs.

    scripts/dependencies.py [--check]

The library has to be compiled (`cd lean && lake build`). The nodes are the results of the paper listed in
`scripts/results.json` and the main internal results listed in `scripts/internal.json`. For every node
`lean/Audit/Dependencies.lean` finds the first nodes which one meets by following the constants of its statement and of
its proof. Nothing is declared by hand. With `--check` nothing is written: the exit code is 1 if the file is not up to
date.
"""
import json
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
RESULTS = json.loads((ROOT / "scripts/results.json").read_text())["results"]
INTERNAL = [tuple(x) for x in json.loads((ROOT / "scripts/internal.json").read_text())["results"]]


def main():
    nodes = ["ECGroups." + r[2] for r in RESULTS] + ["ECGroups." + r[0] for r in INTERNAL]
    template = (ROOT / "lean/Audit/Dependencies.lean").read_text()
    program = template.replace("/- TARGETS -/", ", ".join("`" + n for n in nodes))
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(program)
    try:
        run = subprocess.run(["lake", "env", "lean", f.name], cwd=ROOT / "lean", capture_output=True, text=True)
    finally:
        pathlib.Path(f.name).unlink()
    if run.returncode:
        sys.exit(run.stdout[-3000:] + run.stderr[-3000:])
    place, edges = {}, {n: [] for n in nodes}
    for line in run.stdout.splitlines():
        if line.startswith("@node"):
            _, name, module, row = line.split()
            place[name] = (module.replace(".", "/") + ".lean", row)
        elif line.startswith("@edge"):
            _, a, b = line.split()
            edges[a].append(b)
    short = lambda n: n.removeprefix("ECGroups.")
    number = {"ECGroups." + r[2]: r[0] for r in RESULTS}
    order = {n: i for i, n in enumerate(nodes)}

    def show(n):
        return f"`{short(n)}`" + (f" ({number[n]})" if n in number else "")

    def rows(names):
        for n in names:
            deps = ", ".join(show(d) for d in sorted(edges[n], key=order.get)) or "–"
            path, line = place[n]
            yield f"[`{short(n)}`](../lean/{path}#L{line})", deps

    out = ["# Dependencies", "",
           "Written by `scripts/dependencies.py`, which reads the dependencies from the compiled proofs: for every result it",
           "follows the constants of the statement and of the proof, through the auxiliary lemmas, until it meets another result",
           "of these tables. Definitions are not shown.", "",
           "The numbered results of Sections 3, 4 and 5 are deduced from internal results, which are more general or are",
           "formulated inside the ambient group. The main theorems are deduced from the same internal results, with two",
           "exceptions: Lemma 3.7 is not needed, and Lemma 5.2 is replaced by `exists_bookkeeping`. For this reason there is",
           "no arrow from the main theorems to the numbered results of those sections.", "",
           "## Results of the paper", "", "| No. | Label | Lean | Direct dependencies |", "|---|---|---|---|"]
    names = ["ECGroups." + r[2] for r in RESULTS]
    for r, (link, deps) in zip(RESULTS, rows(names)):
        out.append(f"| {r[0]} | {'`' + r[1] + '`' if r[1] else '–'} | {link} | {deps} |")
    out += ["", "## Internal results", "", "| Lean | Content | Direct dependencies |", "|---|---|---|"]
    names = ["ECGroups." + r[0] for r in INTERNAL]
    for r, (link, deps) in zip(INTERNAL, rows(names)):
        out.append(f"| {link} | {r[1]} | {deps} |")
    # the graph of what the two main theorems and their corollaries need
    ident = {n: f"n{i}" for i, n in enumerate(nodes)}
    main_results = ["ECGroups." + r[2] for r in RESULTS if r[3] == "Paper/Main.lean"]
    seen, todo = set(main_results), list(main_results)
    while todo:
        for d in edges[todo.pop()]:
            if d not in seen:
                seen.add(d)
                todo.append(d)
    out += ["", "## Graph of the main theorems", "",
            "An arrow goes from a result to those which its proof uses. The results of the paper are in round boxes.", "",
            "```mermaid", "flowchart LR"]
    for n in sorted(seen, key=order.get):
        out.append(f'  {ident[n]}("{number[n]}")' if n in number else f'  {ident[n]}["{short(n)}"]')
    for n in sorted(seen, key=order.get):
        for d in sorted(edges[n], key=order.get):
            out.append(f"  {ident[n]} --> {ident[d]}")
    out += ["```", ""]
    # no cycles: Lean excludes them, so this is a check on the program
    state = {}

    def visit(n):
        if state.get(n) == 1:
            sys.exit(f"cycle through {n}")
        if n not in state:
            state[n] = 1
            for d in edges[n]:
                visit(d)
            state[n] = 2
    for n in nodes:
        visit(n)
    path, text = ROOT / "docs/DEPENDENCIES.md", "\n".join(out)
    if "--check" in sys.argv:
        if not path.exists() or path.read_text() != text:
            sys.exit("FAIL: docs/DEPENDENCIES.md is not up to date (scripts/dependencies.py)")
    else:
        path.write_text(text)
    print(f"Dependencies: {len(nodes)} results, {sum(map(len, edges.values()))} arrows, no cycles.")


main()
