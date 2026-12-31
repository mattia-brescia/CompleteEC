#!/usr/bin/env -S python3 -I
"""Are the packages in `lean/.lake/packages` those of `lake-manifest.json`, without local changes?

    scripts/check_packages.py [--offline]

The release of Lean has to be that of Mathlib, and the program `lean` has to belong to it; Mathlib has to be at the
commit of `lake-manifest.json`; the other packages have to be at the commits which Mathlib requires. The files of a
package are compared with its commit by computing their hash as git does, since the settings and the index of git could
hide a change. Without `--offline` GitHub is asked whether the commit of Mathlib is the one of the tag with the name of
the release of Lean. So nothing has to be trusted but a release of Mathlib. Exit code 0 if everything is in order.
"""
import hashlib
import json
import os
import pathlib
import subprocess
import sys

LEAN = pathlib.Path(__file__).resolve().parent.parent / "lean"
PACKAGES = LEAN / ".lake/packages"


def git(directory, *arguments):
    """The output of git; the check fails if git does."""
    done = subprocess.run(["git", "-C", directory, *arguments], capture_output=True)
    if done.returncode:
        problems.append(f"git {arguments[0]} fails in {directory}: {done.stderr.decode().strip()}")
    return done.stdout


def digest(kind, data):
    """The hash which git gives to an object."""
    return hashlib.sha1(b"%s %d\0" % (kind, len(data)) + data).digest()


def tree(directory, skip=()):
    """The hash which git gives to the present content of a directory; none if it is empty."""
    entries = {}
    for path in directory.iterdir():
        name = os.fsencode(path.name)
        if path.is_symlink():
            entries[name] = b"120000 ", digest(b"blob", os.fsencode(os.readlink(path)))
        elif path.is_dir():
            if path.name not in skip and (content := tree(path)):
                entries[name + b"/"] = b"40000 ", content
        elif path.name != ".DS_Store" and path.suffix != ".hash":  # written by the Finder and by Lake
            entries[name] = b"100755 " if os.access(path, os.X_OK) else b"100644 ", digest(b"blob", path.read_bytes())
    return entries and digest(b"tree", b"".join(
        mode + name.rstrip(b"/") + b"\0" + content for name, (mode, content) in sorted(entries.items())))


def manifest(directory):
    return {p["name"]: p["rev"] for p in json.loads((directory / "lake-manifest.json").read_text())["packages"]}


problems = []
ours, theirs = manifest(LEAN), manifest(PACKAGES / "mathlib")
for name, commit in ours.items():
    head = git(PACKAGES / name, "cat-file", "commit", "HEAD")
    if digest(b"commit", head).hex() != commit:
        problems.append(f"{name} is not at the commit of lake-manifest.json")
    elif head.split()[1].decode() != tree(PACKAGES / name, skip=(".git", ".lake")).hex():
        problems.append(f"{name} has local changes")
    if name != "mathlib" and theirs.pop(name, None) != commit:
        problems.append(f"{name} is not at the commit required by Mathlib")
if theirs:
    problems.append(f"packages of Mathlib which are not in lake-manifest.json: {sorted(theirs)}")
lean = (LEAN / "lean-toolchain").read_text().strip()
if lean != (PACKAGES / "mathlib/lean-toolchain").read_text().strip():
    problems.append("the release of Lean is not that of Mathlib")
version = subprocess.run(["lean", "--version"], cwd=LEAN, capture_output=True, text=True).stdout
if f"version {lean.partition(':v')[2]}," not in version:
    problems.append(f"the program `lean` is not the one of the release {lean}: {version}")
tag = "refs/tags/" + lean.partition(":")[2]
if "--offline" not in sys.argv:
    answer = git(PACKAGES / "mathlib", "ls-remote", "https://github.com/leanprover-community/mathlib4", tag, tag + "^{}")
    # the last commit is that of the tag, if it is annotated
    commits = [line.split()[0] for line in answer.decode().splitlines()]
    if commits[-1:] != [ours["mathlib"]]:
        problems.append(f"the commit of Mathlib is not that of {tag}: {commits or 'no answer from GitHub'}")
for problem in problems:
    print("FAIL:", problem)
if not problems:
    print(f"Packages: in order ({len(ours)} packages, Mathlib {ours['mathlib'][:12]}"
          + (")." if "--offline" in sys.argv else f" = {tag})."))
sys.exit(1 if problems else 0)
