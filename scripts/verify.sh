#!/bin/bash
# Verification of the formalization, from the sources. Exit code 0 if everything is in order.
#
#     scripts/verify.sh [--offline] [DIRECTORY]
#
# 1. the versions of Lean and Mathlib, forbidden constructs, generated files (scripts/check_text.py);
# 2. the packages of Lake are those of the manifest, without local changes (scripts/check_packages.py);
# 3. build of the Challenge, then of all the modules of the library and of the tests;
# 4. axioms of all the declarations of the library (lean/Audit/Axioms.lean) and of the tests (lean/Audit/Tests.lean),
#    axioms of each result (lean/Audit.lean);
# 5. the graph of the dependencies in docs/DEPENDENCIES.md is that of the compiled proofs;
# 6. the results have the statements of lean/Challenge/Main.lean, and six proof checkers accept all the public
#    theorems of the library and of the tests, with everything on which they depend, Mathlib included
#    (scripts/check_proofs.sh).
#
# Nothing which has been compiled before is used, except Mathlib and the packages on which it depends: the present
# sources are copied to a new directory in DIRECTORY (by default, the directory which contains the repository), where they
# are checked and compiled; the copy is removed at the end. It contains the packages of Lake, 8 GB, which take no space on
# file systems with copy-on-write (APFS, Btrfs, XFS). With --offline GitHub is not asked for the commit of the tag of
# Mathlib. The script needs git, as Lake does, and Python 3.9 or later.
#
# On macOS the steps from 3 to 6 run in a sandbox: they have no network and can write only the compiled files of the
# copy, so that no file of the library could change the statements, Mathlib, or the programs which make the checks. On
# other systems see docs/VERIFY.md.
set -uo pipefail
# The settings of the user must not change the programs, or let Lake take a compiled file from a cache.
unset ELAN_TOOLCHAIN LEAN_SYSROOT LEAN_PATH LEAN_SRC_PATH LEAN_AR LEAN_CC LAKE_HOME LAKE_OVERRIDE_LEAN LAKE_PKG_URL_MAP
export LAKE_ARTIFACT_CACHE=false
offline=
while [ $# -gt 0 ] && [ "$1" != "${1#--}" ]; do
  case $1 in
    --offline) offline=--offline ;;
    *) echo "unknown option $1"; exit 2 ;;
  esac
  shift
done
root=$(cd "$(dirname "$0")/.." && pwd -P)
parent=$(cd "${1:-$root/..}" && pwd -P) || exit 2
cd "$root" || exit 2
work=$(mktemp -d "$parent/verification.XXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
lake=$work/lean/.lake
clone=--reflink=auto
[ "$(uname)" = Darwin ] && clone=-c
names=() results=()

# clean WORDS: remove the messages of Lake which say nothing, and count the `sorry` of the Challenge. The result is 1 if
# the output does not contain WORDS.
clean() {
  awk -v words="$1" '
       BEGIN { said = words == "" }
       index($0, words) { said = 1 }
       /declaration uses .sorry./ { sub(/^warning: /, ""); sub(/:.*/, ""); n[$0]++; next }
       /^(✔|ℹ|⚠|trace|info|$)/ { next }
       { print }
       END { for (f in n) print "statements with `sorry` instead of a proof: " n[f] " in " f; exit !said }'
}

# step NAME WORDS COMMAND...: run the command, show its output, note the result. The command must end without errors, and
# it must say WORDS: a program which does nothing is not a success.
step() {
  local name=$1 words=$2 start=$SECONDS result
  shift 2
  echo; echo "== $name"
  "$@" 2>&1 | clean "$words"
  [ "${PIPESTATUS[*]}" = "0 0" ]; result=$?
  names+=("$name ($((SECONDS - start)) s)")
  results+=("$result")
  return "$result"
}

# report [complete]: the results of the steps. Without `complete` the verification has stopped before its end.
report() {
  local status=1 i
  [ "${1:-}" = complete ] && status=0
  echo; echo "== Report"
  for i in "${!names[@]}"; do
    if [ "${results[i]}" = 0 ]; then echo "ok      ${names[i]}"; else echo "FAILED  ${names[i]}"; status=1; fi
  done
  echo
  [ $status = 0 ] && echo "Everything is in order." || echo "SOMETHING IS WRONG."
  exit $status
}

# A copy of the sources, that is, of all the files which are not excluded by .gitignore, and of the packages of Lake. The
# files are listed by means of an empty repository, so that it does not matter whether the directory is a repository.
copy() {
  mkdir -p "$lake" && git init -q "$lake/empty" &&
    git --git-dir="$lake/empty/.git" --work-tree="$root" ls-files -z --others --exclude-per-directory=.gitignore |
    tar --null -T - -cf - | tar -xf - -C "$work" && cp -R $clone lean/.lake/packages "$lake/packages"
}

# confined FILES COMMAND...: run the command, on macOS in a sandbox: it cannot use the network, nor ask other programs to
# do something, and it can write only FILES and temporary files in a directory of its own.
confined() {
  local files=$1 tmp sandbox=()
  shift
  tmp=$(mktemp -d "$work/lean/.lake/tmp.XXXXXX") || return 1
  [ "$(uname)" = Darwin ] && sandbox=(sandbox-exec -p "(version 1) (allow default) (deny network*) (deny mach-lookup)
    (deny appleevent-send) (deny job-creation) (deny signal (target others)) (deny file-write*)
    (allow file-write* (literal \"/dev/null\") (subpath \"$tmp\") $files)")
  cd "$work/lean" && TMPDIR=$tmp "${sandbox[@]}" "$@"
}

# The SHA-256 of the files of the copy, without the packages and the compiled files. They must not change.
sources() {
  find "$work" -path "$work/lean/.lake" -prune -o ! -type d -print0 | sort -z | xargs -0 python3 -I -c '
import hashlib, sys
for name in sys.argv[1:]:
    print(hashlib.sha256(open(name, "rb").read()).hexdigest(), name)'
}
unchanged() { [ "$(sources)" = "$original" ] || { echo "the sources have changed"; return 1; }; }

challenge() { unchanged && confined "(subpath \"$lake/config\") (subpath \"$lake/build\")" lake build Challenge; }
library() {
  # the library cannot change the compiled statements
  unchanged &&
    confined "(require-all (subpath \"$lake/build\") (require-not (subpath \"$lake/build/lib/lean/Challenge\")))" \
      lake build ECGroups Tests
}
axioms() { unchanged && confined "" lake env lean "Audit/$1.lean"; }
results() {
  local answers= axiom='(propext|Classical\.choice|Quot\.sound)'
  unchanged && answers=$(confined "" lake env lean Audit.lean 2>&1) || { echo "$answers"; return 1; }
  # one answer on each line
  answers=$(tr -s '\n ' ' ' <<< "$answers" |
    grep -oE "'[^']*' (depends on axioms: \[[^]]*\]|does not depend on any axioms)")
  sed -E "s/^'[^']*' //" <<< "$answers" | sort | uniq -c
  # there is an answer for every result, with no axiom besides the three standard ones
  [ "$(grep -c '^#print axioms' "$work/lean/Audit.lean")" = "$(grep -cE \
    "^'[^']*' (does not depend on any axioms|depends on axioms: \[$axiom(, $axiom)*\])$" <<< "$answers")" ]
}
dependencies() { unchanged && confined "" "$work/scripts/dependencies.py" --check; }
proofs() { unchanged && confined "" "$work/scripts/check_proofs.sh" && unchanged; }

if [ "$(git rev-parse --show-toplevel 2>/dev/null)" = "$root" ]; then
  echo "Commit $(git rev-parse HEAD)$([ -z "$(git status --porcelain)" ] || echo ", with local changes")"
fi
echo "$(date -u '+%Y-%m-%d %H:%M UTC'), $(uname -sm)"
(cd lean && lean --version)

if [ ! -e lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]; then
  step "Mathlib: compiled files" "" sh -c "cd lean && lake exe cache get" || report
fi
# From here on everything concerns the copy, whatever happens to the repository in the meantime.
step "Copy of the sources and of the packages" "" copy || report
original=$(sources) && [ -n "$original" ] || report
step "Versions, forbidden constructs, generated files" "Text: in order" "$work/scripts/check_text.py" || report
step "Packages" "Packages: in order" "$work/scripts/check_packages.py" $offline || report
step "Build of the Challenge" "Build completed successfully" challenge || report
step "Build of the library and of the tests" "Build completed successfully" library || report
step "Axioms of the library" "constants visited" axioms Axioms
step "Axioms of the tests" "no axiom besides the three standard ones" axioms Tests
step "Axioms of the results" "depends on axioms" results
step "Dependencies" "no cycles" dependencies
step "Statements of the Challenge, six proof checkers" "Your solution is okay!" proofs
report complete
