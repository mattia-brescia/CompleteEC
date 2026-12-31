#!/bin/bash
# Give the compiled proofs to six proof checkers. The library, the Challenge and the tests must have been compiled:
#
#     (cd lean && lake build ECGroups Challenge Tests) && scripts/check_proofs.sh
#
# All the public theorems of the library and of the tests are exported from the compiled files, together with everything
# on which they depend, Mathlib included. `lake comparator --paranoid` then checks that the results of the paper have the
# statements written in lean/Challenge/Main.lean, that no axiom is used besides the three standard ones, and gives all
# the exported proofs to the kernel of Lean, to its variant leanchecker-paranoid, and to the independent programs
# lean4lean, nanoda, con-leche and con-ron, which start from an empty environment. This takes less than a minute.
set -euo pipefail
cd "$(dirname "$0")/../lean"
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs.XXXXXX")
trap 'rm -rf "$work"' EXIT
# The comparator requires that both exports contain the axioms and the constants which are built into the kernels.
builtin="propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind Nat Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.mk String.ofList
  Char Char.ofNat List eagerReduce optParam autoParam outParam semiOutParam"
results=$(python3 -I -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"])')
theorems=$(lake env lean Audit/Theorems.lean)
lake env leanexport Challenge.Main -- $builtin $results > "$work/challenge" & challenge=$!
tests=$(ls Tests/*.lean | sed -E 's|/|.|; s|[.]lean$||')
lake env leanexport ECGroups $tests -- $builtin $theorems > "$work/library" & library=$!
wait $challenge
wait $library
count() { echo $#; }
echo "$(count $results) statements, $(count $theorems) theorems of the library and of the tests"
# Nothing is compiled here, so that there is nothing to put in a sandbox.
lake comparator --paranoid --inadvisably-no-sandbox --challenge-from-export="$work/challenge" \
  --solution-from-export="$work/library" 2>&1 | grep -v "Sandbox disabled\|con-leche: stats"
