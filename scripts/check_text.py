#!/usr/bin/env -S python3 -I
"""Checks on the text of the repository. No code of the library is run. Exit code 0 if everything is in order.

    scripts/check_text.py [--draft]

1. The versions of Lean and Mathlib are the pinned ones, and the configuration of Lake is the expected one.
2. No file of the library or of the tests contains `sorry`, an axiom, or one of the constructs by which a proof could
   avoid the kernel, run code during the compilation, or hide an assumption. `sorry` is allowed only in the Challenge.
3. The generated files are up to date (`scripts/generate.py --check`).
4. Every numbered result of the paper is in `scripts/results.json`, with its number and its label, and every result is
   mentioned in `docs/STATEMENTS.md`.
5. The files and the Lean names which are mentioned in the documentation exist.

With `--draft` the check 2 does not complain about `sorry`. These checks find mistakes and simple tricks; the axioms are
checked by `lean/Audit/Axioms.lean`, the proofs and the statements by `scripts/check_proofs.sh`.
"""
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
DRAFT = "--draft" in sys.argv
# SHA-256 of the file with the commits of Mathlib and of the packages on which it depends.
FIXED = {"lean/lake-manifest.json": "6782a42d8df800bf2a202fba808df935555f7dcf955a0667f503675a0a98e08c"}
TOOLCHAIN = "leanprover/lean4:v4.37.1"
# The configuration of Lake, without comments, and without name, version, description and keywords of the package.
LAKEFILE = """
defaultTargets = ["ECGroups"]
[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false
maxSynthPendingDepth = 3
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
[[lean_lib]]
name = "ECGroups"
[[lean_lib]]
name = "Challenge"
globs = ["Challenge.Main"]
allowNonModules = true
[[lean_lib]]
name = "Tests"
globs = ["Tests.+"]
allowNonModules = true
"""
# The files of the directory `lean`, besides those of the library and of the tests. No other file may be there, since
# Lean would compile it, or could find it in the place of a module of Mathlib, without the checks made here.
FILES = """ECGroups.lean Audit.lean Audit/Axioms.lean Audit/Dependencies.lean Audit/Tests.lean Audit/Theorems.lean
    Challenge/Main.lean comparator.json lake-manifest.json lakefile.toml lean-toolchain""".split()
# Names which occur in the documentation and are not declared in the library.
OTHER_NAMES = """propext Classical.choice Quot.sound sorryAx native_decide implemented_by
    IsMulCommutative Cardinal.powerlt Cardinal.IsRegular Monoid.PushoutI Monoid.Coprod""".split()
# The numbered results of the paper: label in its LaTeX source, and number.
PAPER = {
    "thm:shelah-type": "Theorem 1.1",
    "cor:shelah-type": "Corollary 1.2",
    "thm:kappa-ec-complete": "Theorem 1.3",
    "cor:zfc-existence": "Corollary 1.4",
    "cor:aleph-two": "Corollary 1.5",
    "prop:necessity": "Proposition 2.2",
    "lem:first-edge": "Lemma 3.1",
    "lem:abelian-amalgam": "Lemma 3.2",
    "prop:finite-amalgam": "Proposition 3.3",
    "prop:small-amalgam": "Proposition 3.4",
    "prop:centralizer-extension": "Proposition 3.5",
    "lem:limit-abelian": "Lemma 3.6",
    "lem:ec-extension": "Lemma 3.7",
    "lem:pair-normal-form": "Lemma 4.2",
    "lem:generic-escape": "Lemma 4.3",
    "lem:separation": "Lemma 4.4",
    "prop:automorphism-extension": "Proposition 4.5",
    "lem:rigid-family": "Lemma 4.6",
    "prop:rigid-extension": "Proposition 4.7",
    "lem:free-extension-chain": "Lemma 5.1",
    "lem:bk": "Lemma 5.2",
    "prop:completeness-criterion": "Proposition 5.3",
}
problems = []

# Not even as a part of another word.
PARTS = """_root_ sorry unsafe opaque implemented_by native bv_ ofReduce reduceBool reduceNat trustCompiler skipKernelTC run_
    eval% by_elab elab_ macro_ declare_ register_ initialize simproc propagator _suggestions polyrith unif_hint debug."""
# As words, or as parts of a name with points, outside the lines with `import`. The words with a capital letter are the
# names of what a program which extends Lean, or a tactic, is made of.
WORDS = """admit stop plausible axiom partial extern csimp elab macro syntax meta
    notation notation3 prefix postfix infixl infixr binder_predicate export deriving
    Lean Elab Meta IO System Init Std Lake Batteries Mathlib Aesop Qq Plausible ProofWidgets LeanSearchClient
    Tactic Linarith Parser Syntax Expr Name String Char"""
FORBIDDEN = re.compile("|".join(map(re.escape, PARTS.split())) + r"|(?<![A-Za-z_])(?:" + "|".join(WORDS.split())
                       + r")(?![A-Za-z0-9_'])" + r"|#[a-z]{2}\w*")
OPTIONS = re.compile(r"linter\.[\w.]+|maxHeartbeats|maxRecDepth|synthInstance\.\w+")
# The only namespaces which are opened, and the only attributes. An attribute can make a definition of the library a part
# of the program which reads the following files.
NAMESPACES = set("""Cardinal Classical Filter FirstOrder Function Monoid Monoid.Coprod Monoid.PushoutI Coprod PushoutI
    Order Ordinal commutatorElement""".split())
ATTRIBUTES = {"simp", "inherit_doc"}
# The notations of the library. No other string literal is allowed, since the text between two of them could look like a
# comment; for the same reason identifiers in quotation marks « » are not allowed.
NOTATIONS = {("ECGroups/Defs.lean", '@[inherit_doc] infix:50 " ≤ₛₘ " => SmLE'),
             ("ECGroups/Defs.lean", '@[inherit_doc] infix:50 " ≤ₜᵣ " => TrLE')}
# The instances of the library: they are group structures, not results.
INSTANCES = {("ECGroups/Defs.lean", "groupStructure"), ("ECGroups/Amalgam/Exists.lean", "factorGroup"),
             ("ECGroups/Internal.lean", "attribute [instance] ExtTask.group")}


def fail(message):
    problems.append(message)


def code(text):
    """The text of a Lean file without the comments; the line breaks are kept."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and text.startswith("--", i):
            i = text.find("\n", i)
            i = len(text) if i < 0 else i
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def check_versions():
    for name, digest in FIXED.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            fail(f"{name} is not the expected file")
    if (LEAN / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        fail(f"lean/lean-toolchain is not {TOOLCHAIN}")
    head, tables = (LEAN / "lakefile.toml").read_text().split("\n[", 1)
    head = re.sub(r'(?m)^((name|version|description) = "[^"\n]*"|keywords = \[[^\]]*\])$', "", head)
    if re.sub(r"(?m)^(#.*)?\n", "", head + "\n[" + tables) != LAKEFILE.lstrip():
        fail("lean/lakefile.toml is not the expected configuration")
    if (LEAN / ".lake/package-overrides.json").exists():
        fail("lean/.lake/package-overrides.json: Lake would use it")
    for top in LEAN.iterdir():
        for path in [top, *top.rglob("*")] if top.name not in [".lake", "Scratch", ".DS_Store"] else []:
            if path.name == ".DS_Store":  # written by the Finder
                continue
            name = path.relative_to(LEAN).as_posix()
            known = path.is_dir() or name in FILES or re.fullmatch(r"(ECGroups/(\w+/)?|Tests/)\w+\.lean", name)
            if path.is_symlink() or not known:
                fail(f"lean/{name}: unknown file")


def check_library():
    files = sorted((LEAN / "ECGroups").rglob("*.lean"))
    tests = sorted((LEAN / "Tests").rglob("*.lean"))
    for path in files + tests + [LEAN / "ECGroups.lean"]:
        name, text = str(path.relative_to(LEAN)), code(path.read_text())

        def error(position, what):
            fail(f"lean/{name}:{text.count(chr(10), 0, position) + 1}: `{what}` is not allowed")
        # Everything is declared in one namespace: so no name of the library can replace a name used in `lean/Audit`.
        space = "ECGroups.Tests" if path in tests else "ECGroups"
        before, _, inside = text.partition(f"\nnamespace {space}\n")
        after = re.split(r"\bend\s+ECGroups(?:\.Tests)?(?![\w.])", inside, maxsplit=1)[1:]
        if re.sub(r"(?m)^(module|(public )?import .*|open .*|universe( \w'*)+)$", "", "".join([before, *after])).strip():
            fail(f"lean/{name}: something is not in the namespace {space}")
        for m in re.finditer(r"(?m)^.*(?:[\"«»]|\binfix\b).*$", text):
            if (name, m[0]) not in NOTATIONS:
                error(m.start(), m[0].strip())
        for m in FORBIDDEN.finditer(re.sub(r"(?m)^.*\bimport\b.*$", lambda m: " " * len(m[0]), text)):
            if not (DRAFT and m[0] == "sorry"):
                error(m.start(), m[0])
        for m in re.finditer(r"set_option\s+(\S+)\s+(\S+)", text):
            if not OPTIONS.fullmatch(m[1]) or (m[1] == "maxHeartbeats" and int(m[2]) > 400000):
                error(m.start(), m[0])
        for m in re.finditer(r"(?<!\[)\binstance\b\s*(\S*)", text):
            if (name, m[1]) not in INSTANCES:
                error(m.start(), f"instance {m[1]}")
        for m in re.finditer(r"@\[([^\]]*)\]?", text):
            if m[1] not in ATTRIBUTES:
                error(m.start(), m[0])
        for m in re.finditer(r"(?m)^.*\battribute\b.*$", text):
            if (name, m[0]) not in INSTANCES:
                error(m.start(), m[0].strip())
        for m in re.finditer(r"\bopen\b(?: scoped\b)?(?:(.*) in$|(.*(?:\n[ \t].*)*))|\bscoped\b", text, re.M):
            if not m[0].startswith("open") or set(re.findall(r"[^\s()]+", m[1] or m[2])) - NAMESPACES:
                error(m.start(), m[0])
        for m in re.finditer(r"(?m)^.*\bimport\b.*$", text):
            if not re.fullmatch(r"(public )?import (Mathlib(\.\w+)+|ECGroups(\.\w+)*|Tests(\.\w+)+)", m[0]) or (
                    "import Tests" in m[0] and path not in tests):
                error(m.start(), m[0].strip())
        for i, line in enumerate(path.read_text().split("\n"), 1):
            if len(line) > 110:
                fail(f"lean/{name}:{i}: more than 110 characters")
    return len(files), len(tests)


def check_results():
    results = json.loads((ROOT / "scripts/results.json").read_text())["results"]
    table = {label: number for number, label, *_ in results if label}
    if table != PAPER or len(table) != sum(1 for r in results if r[1]):
        fail("scripts/results.json: the numbered results are not those of the paper, each of them once")
    statements = (ROOT / "docs/STATEMENTS.md").read_text()
    for _, label, name, _ in results:
        if f"`{name}`" not in statements or (label and f"`{label}`" not in statements):
            fail(f"docs/STATEMENTS.md does not mention {name}")
    return len(table), len(results)


def check_documentation():
    """The names of the declarations are read from the text of the library, with the namespaces in which they are."""
    names = set()
    for path in [*(LEAN / "ECGroups").rglob("*.lean"), *(LEAN / "Tests").rglob("*.lean")]:
        spaces, last = [], ""
        for line in code(path.read_text()).split("\n"):
            if m := re.match(r"(?:noncomputable )?(namespace|section|end)\b *(\S*)", line):
                spaces = spaces[:-1] if m[1] == "end" else spaces + [m[2] if m[1] == "namespace" else ""]
            elif m := re.match(r"(?:@\[.*?\] *)?(?:(?:private|protected|noncomputable) )*"
                               r"(?:theorem|lemma|def|abbrev|structure|inductive|instance) +([^\s({\[:]+)", line):
                last = ".".join([*filter(None, spaces), m[1]])
                names.add(last)
            elif m := re.match(r"  (?:\| )?([a-z]\w*)\b.* : ", line):
                names.add(f"{last}.{m[1]}")  # a field of a structure
    places = [ROOT, LEAN, LEAN / "ECGroups", ROOT / "docs", ROOT / "scripts", LEAN / "Challenge"]
    for path in [ROOT / "README.md", ROOT / "CLAUDE.md", *sorted((ROOT / "docs").glob("*.md"))]:
        text = re.sub(r"(?ms)^```.*?^```", lambda m: re.sub(r"[^\n]", "", m[0]), path.read_text())

        def error(m, what):
            fail(f"{path.relative_to(ROOT)}:{text.count(chr(10), 0, m.start()) + 1}: {what} does not exist")
        for m in re.finditer(r"\]\((?!https?:)([^)#]*)[^)]*\)", text):
            if m[1] and not (path.parent / m[1]).exists():
                error(m, m[1])
        for m in re.finditer(r"`([^`\n]+)`", text):
            word = m[1]
            if re.fullmatch(r"[\w./-]*(/|\.(lean|py|sh|md|toml|json|yml|tex|cff))", word):
                if not any((place / word).exists() for place in places) and not word.startswith("lean/Scratch"):
                    error(m, word)
            elif re.fullmatch(r"[A-Za-z][\w']+(\.[\w']+)*", word) and re.search(r"[._]|[a-z][A-Z]", word):
                # not a variable with an index, or a version
                if not re.fullmatch(r"\w[_\d.]\S{1,6}", word) and word not in OTHER_NAMES and not any(
                        ("." + n).endswith("." + word) for n in names) and not any(
                        (LEAN / d / (word.replace(".", "/") + e)).exists() for d in ["", "ECGroups"] for e in ["", ".lean"]):
                    error(m, word)


def main():
    check_versions()
    files, tests = check_library()
    labels, results = check_results()
    check_documentation()
    if subprocess.run([sys.executable, "-I", str(ROOT / "scripts/generate.py"), "--check"]).returncode:
        fail("the generated files are not up to date")
    for problem in problems:
        print("FAIL:", problem)
    if not problems:
        print(f"Text: in order ({files} modules, {tests} files of tests, {labels} numbered results of the paper, "
              f"{results} statements).")
    sys.exit(1 if problems else 0)


main()
