#!/usr/bin/env -S python3 -I
"""Write the files of the directory `lean` which can be deduced from the others.

    scripts/generate.py [--check] [LEAN_DIRECTORY]

* `ECGroups.lean` imports all the modules of the library.
* `Challenge/Main.lean` contains the definitions of `ECGroups/Defs.lean` and the statements of the results listed in
  `scripts/results.json`, copied from the library, with `sorry` instead of the proofs. It imports only Mathlib.
* `comparator.json` is the configuration of `lake comparator`.
* `Audit.lean` prints the axioms of the results listed in `scripts/results.json` and `scripts/internal.json`.
* `Audit/Tests.lean` checks the axioms of all the theorems of the directory `Tests`.
* `Audit/Theorems.lean` prints the names of the theorems of the library and of the tests.

With `--check` nothing is written: the exit code is 1 if one of the files is not up to date.

That the statements proved by the library are those of the Challenge is not decided by this script, but by
`lake comparator`, which compares the terms.
"""
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
ARGS = [a for a in sys.argv[1:] if a != "--check"]
LEAN = pathlib.Path(ARGS[0]).resolve() if ARGS else HERE.parent / "lean"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
RESULTS = json.loads((HERE / "results.json").read_text())["results"]
INTERNAL = json.loads((HERE / "internal.json").read_text())["results"]

LICENSE = """/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
"""

HEADER = LICENSE + """%s

/-!
# The statements

This file contains the statements of all the numbered results of

> M. Brescia, *Complete existentially closed groups at successor cardinals* (arXiv:2612.00501),

and of the assertions which the paper makes without a number, with all the definitions on which they depend. (The
theorems of other authors which the paper only mentions are not included, nor are the facts on groups acting on
trees recalled at the end of Section 2, which the proofs in Lean do not use: see the last section of
`docs/STATEMENTS.md`.) It imports only Mathlib, so that it can be read and judged without reading the library. The
proofs of the results are `sorry` on purpose: the library `ECGroups` proves theorems with the same names, and
`lake comparator` checks that the statements and the definitions coincide.

The file is written by `scripts/generate.py`, which copies the statements of the library.
`docs/STATEMENTS.md` compares them with those of the paper.
-/
"""

TESTS = LICENSE + """%s
import Lean

/-!
# Axioms of the tests

    lake env lean Audit/Tests.lean

fails if a theorem of the modules `Tests.*` depends on an axiom other than `propext`, `Classical.choice`,
`Quot.sound`. Written by `scripts/generate.py`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut theorems := 0
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Tests then
      for n in data.constNames do
        if env.find? n matches some (.thmInfo _) then
          theorems := theorems + 1
          for a in ← collectAxioms n do
            unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do throwError "{n} depends on the axiom {a}"
  logInfo m!"{theorems} theorems in the tests: no axiom besides the three standard ones."
"""

THEOREMS = LICENSE + """import ECGroups
%s
import Lean

/-!
# The theorems which are given to the proof checkers

    lake env lean Audit/Theorems.lean

prints the names of the public theorems of the modules `ECGroups.*` and `Tests.*`, one on each line.
`scripts/check_proofs.sh` gives them, with everything on which they depend, to the proof checkers. Written by
`scripts/generate.py`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot ∈ [`ECGroups, `Tests] then
      for n in data.constNames do
        if (env.find? n matches some (.thmInfo _)) && !n.isInternalDetail && !isPrivateName n then
          IO.println n
"""

START = re.compile(r"(/--|/-!|@\[|(private |noncomputable )*(theorem|lemma|def|structure|inductive|instance|abbrev)\b|"
                   r"section\b|end\b|variable\b|open\b|universe\b|namespace\b|infix|import\b)")


def commands(text):
    """The commands of a Lean file whose commands begin at the beginning of a line; docstrings stay with their
    declarations."""
    text = re.sub(r"\A/-\n.*?\n-/\n", "", text, flags=re.S)
    out, current, comment = [], [], False
    for line in text.split("\n"):
        if not comment and START.match(line) and not (current and current[0].startswith("/--") and not closed):
            if current:
                out.append("\n".join(current).rstrip())
            current = []
        if not current:
            closed = False
        current.append(line)
        if current[0].startswith("/--") and not closed:
            # the declaration which follows the docstring belongs to the same command
            if any(re.match(r"(private |noncomputable )*(theorem|lemma|def|structure|inductive|instance|abbrev)\b", l)
                   for l in current):
                closed = True
        if not comment and line.startswith(("/--", "/-!")) and "-/" not in line:
            comment = True
        elif comment and "-/" in line:
            comment = False
    if current:
        out.append("\n".join(current).rstrip())
    return [c for c in out if c.strip()]


def statement(command):
    """The command without the proof."""
    start = re.search(r"^(theorem|lemma)\b", command, re.M).start()
    depth = 0
    for i in range(start, len(command)):
        c = command[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and command.startswith(":=", i):
            return command[:i].rstrip() + " := by\n  sorry"
    raise SystemExit("no proof in: " + command[:200])


def main():
    prelude = (LEAN / "ECGroups/Prelude.lean").read_text()
    imports = "\n".join(re.findall(r"^public (import Mathlib\S*)$", prelude, re.M))
    parts = [HEADER % imports]
    # the definitions
    defs = commands((LEAN / "ECGroups/Defs.lean").read_text())
    body = [c for c in defs if not c.startswith("import")]
    body = [c for c in body if not (c.startswith("/-!") and "# Definitions" in c)]
    assert body[-1] == "end ECGroups", body[-1]
    parts += body[:-1]
    universes = {u for c in body if c.startswith("universe") for u in c.split()[1:]}
    # the statements
    wanted = {}
    for number, label, name, path in RESULTS:
        wanted.setdefault(path, []).append(name)
    found = []
    for path in ["Paper/Universes.lean", "Paper/Section2.lean", "Paper/Section3.lean", "Paper/Section4.lean",
                 "Paper/Section5.lean", "Paper/Main.lean", "Paper/Introduction.lean"]:
        section = pathlib.Path(path).stem
        parts.append("section " + section)
        for c in commands((LEAN / "ECGroups" / path).read_text()):
            if c.startswith(("import", "namespace")) or c == "end ECGroups":
                continue
            if c.startswith("universe"):
                if new := [u for u in c.split()[1:] if u not in universes]:
                    parts.append("universe " + " ".join(new))
                continue
            if c.startswith("/-!"):
                parts.append(c.replace("# ", "### ", 1) if "\n# " in c else c)
                continue
            m = re.search(r"^(?:private |noncomputable )*(theorem|lemma|def)\s+(\S+)", c, re.M)
            if not m:
                parts.append(c)
            elif m[1] == "def":
                parts.append(c)
            elif m[2] in wanted[path]:
                parts.append(statement(c))
                found.append(m[2])
        parts.append("end " + section)
    missing = [n for ns in wanted.values() for n in ns if n not in found]
    if missing:
        raise SystemExit(f"not found: {missing}")
    parts.append("end ECGroups")
    # headings under which nothing has remained
    parts = [c for c, following in zip(parts, parts[1:] + [""])
             if not (c.startswith("/-! ### ") and following.startswith(("/-! ### ", "end ")))]
    # sections in which nothing has remained
    i = 0
    while i < len(parts):
        if parts[i].startswith("section") and (j := next((j for j in range(i + 1, len(parts)) if not
                                                          parts[j].startswith(("variable", "open"))), None)):
            if parts[j].startswith("end") and not parts[i].startswith("section Section"):
                del parts[i:j + 1]
                continue
        i += 1
    challenge = "\n\n".join(parts) + "\n"
    config = json.dumps({
        "challenge_module": "Challenge.Main", "solution_module": "ECGroups",
        "theorem_names": ["ECGroups." + name for _, _, name, _ in RESULTS],
        "definition_names": [], "permitted_axioms": AXIOMS}, indent=2) + "\n"
    root = LICENSE + "".join(f"import {m}\n" for m in sorted(
        "ECGroups." + ".".join(p.relative_to(LEAN / "ECGroups").with_suffix("").parts)
        for p in (LEAN / "ECGroups").rglob("*.lean"))) + """
/-!
# Complete existentially closed groups at successor cardinals

A formalization of M. Brescia, *Complete existentially closed groups at successor cardinals*
(arXiv:2612.00501). The main theorems are in `ECGroups.Paper.Main`. This file imports all the modules of the
library.
-/
"""
    lines = [LICENSE + "import ECGroups", """/-!
# Axioms of the results

    lake env lean Audit.lean

The answers may contain only `propext`, `Classical.choice` and `Quot.sound`. `Audit/Axioms.lean` checks the same thing
for all the declarations of the library, and `scripts/verify.sh` runs both. Written by `scripts/generate.py`.
-/""", "/-! ## Results of the paper -/"]
    for number, label, name, _ in RESULTS:
        lines.append(f"-- {number}" + (f", `{label}`" if label else "") + f"\n#print axioms ECGroups.{name}")
    lines.append("/-! ## Internal results -/")
    lines += [f"#print axioms ECGroups.{name}" for name, _ in INTERNAL]
    audit = "\n\n".join(lines) + "\n"
    imports = "\n".join(f"import Tests.{p.stem}" for p in sorted((LEAN / "Tests").glob("*.lean")))
    status = 0
    for path, content in [(LEAN / "ECGroups.lean", root), (LEAN / "Challenge/Main.lean", challenge),
                          (LEAN / "comparator.json", config), (LEAN / "Audit.lean", audit),
                          (LEAN / "Audit/Tests.lean", TESTS % imports),
                          (LEAN / "Audit/Theorems.lean", THEOREMS % imports)]:
        if "--check" in sys.argv:
            if not path.exists() or path.read_text() != content:
                print(f"FAIL: {path.name} is not up to date (scripts/generate.py)")
                status = 1
        else:
            path.parent.mkdir(exist_ok=True)
            path.write_text(content)
    sys.exit(status)


main()
