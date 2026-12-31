# How to check the formalization

There are two questions, and only the first one needs a reader.

1. **Are the formal statements those of the paper?** Read `lean/Challenge/Main.lean`: it contains all the
   definitions and all the statements, without the proofs, and imports only Mathlib. [STATEMENTS.md](STATEMENTS.md)
   compares each of them with the paper. `lean/Tests/` proves that the definitions are equivalent to more literal
   ones, with examples and counterexamples, and states almost all the numbered results again in elementary terms.
   [AUDIT.md](AUDIT.md) reports an independent comparison.
2. **Are they proved?** This is checked by programs.

## The script

```bash
scripts/verify.sh
```

It needs `git` and Python 3.9 or later. It copies the present sources to a new directory, checks and
compiles them there from scratch (only Mathlib and the packages on which it depends are taken already compiled), and reports on:

| Step | What it excludes |
|---|---|
| text of the repository (`check_text.py`) | a version of Lean or of Mathlib, or a configuration of Lake other than the expected ones; unknown files in `lean/`; `sorry`, axioms, `native_decide`, `unsafe`, `implemented_by`, metaprograms; attributes, instances and notations which are not in a short list; generated files which are not up to date; a numbered result of the paper which is missing in the list of the results; files and Lean names mentioned in the documentation which do not exist |
| packages (`check_packages.py`) | sources of Mathlib, or of the packages on which it depends, other than those of the pinned commits; a commit of Mathlib which is not the one of the release `v4.37.1`; another version of the program `lean` |
| build | errors; the final theorems are compiled together with everything they use, and nothing is taken from a cache of Lake |
| axioms of all the declarations (`Audit/Axioms.lean`, `Audit/Tests.lean`) | any axiom other than `propext`, `Classical.choice`, `Quot.sound`, in the library or in anything on which it depends |
| axioms of the results (`Audit.lean`) | the same, with `#print axioms`, for every result of the paper and the main internal results |
| dependencies (`dependencies.py`) | a graph in [DEPENDENCIES.md](DEPENDENCIES.md) which is not that of the compiled proofs, or a cycle |
| proofs (`check_proofs.sh`) | a result whose statement, or a definition in it, is not the one in `Challenge/Main.lean`; a proof which one of six proof checkers refuses |

In the last step all the public theorems of the library and of the tests are exported with everything on which they
depend, Mathlib included: about 26 500 declarations. `lake comparator --paranoid` gives them to the kernel of Lean and
to the other checkers which are distributed with Lean: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`,
`con-ron`. They start from an empty environment, and do not trust what was accepted during the compilation.

The script takes a few minutes on a recent computer, when the packages have already been downloaded. The copy contains the packages of Lake, 8 GB, which take no space on file systems with
copy-on-write (APFS, Btrfs, XFS). The script has been tested on macOS and on Linux (Ubuntu 26.04), on ARM
processors, and its checks on GitHub on x86-64 processors.

## What remains to be trusted

* **The statements**, as said above.
* **The definitions of Mathlib** which occur in them (groups, free products, cardinals, ordinals, cofinality, …),
  and the compiled files of Mathlib, which are used as they are downloaded. Their proofs are checked again, as far
  as they are used, but it is not checked that they were obtained from the sources. Whoever wants to exclude this can
  compile Mathlib and the packages on which it depends: delete the directories `lean/.lake/packages/*/.lake/build` and
  run `lake build` in `lean/`, which takes much longer.
* **The programs**: Lean's exporter and the six checkers, the comparison of the statements made by `lake`, and the
  scripts of this repository (`scripts/`, `lean/Audit/`).

A file of the library could run a program while it is being compiled, and this program could try to change the
statements, Mathlib or the following checks. There are two barriers.

* `check_text.py` accepts only the attributes, the namespaces, the instances, the notations and the files which are in
  its lists, and refuses the words with which such programs are written. This is a search in the text, and cannot be
  complete.
* On macOS the compilation and all that follows run in a sandbox (`sandbox-exec`): they have no network, cannot ask
  other programs to do something, and can write only the compiled files. The statements are compiled before the
  library, which cannot change them.

On other systems `verify.sh` has no sandbox. On Linux, if `bubblewrap` is installed, one can also run

```bash
(cd lean && rm -rf .lake/build && lake comparator --paranoid)
```

This compiles the Challenge and the library in a sandbox of its own (what has already been compiled would not be
compiled again), makes the same comparison, and gives to the same checkers the proofs of the results listed in
`lean/comparator.json`, with everything on which they depend. It is one of the jobs in `.github/workflows/ci.yml`, which
shows also how to allow the user namespaces needed by `bubblewrap`, if the system forbids them, as Ubuntu 24.04 does.

What is certified is provability in the type theory of Lean with the three axioms. Because of its universes this
theory is stronger than ZFC, in which the paper works. No hypothesis such as CH, GCH or `◇` is used, and every
set-theoretic condition is written in the statements.

## By hand

From the root directory of the repository:

```bash
(cd lean && lake exe cache get && lake build)
```

```bash
(cd lean && lake env lean Audit.lean)
```

The second command prints the axioms of every result.

```bash
(cd lean && lake build Tests && lake env lean Audit/Tests.lean)
```

This also compiles the tests, which `lake build` alone does not do, and checks their axioms.
