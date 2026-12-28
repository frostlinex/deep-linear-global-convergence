#!/bin/sh
# Builds the Lean library, prints the axioms of the main theorems and runs Lean's comparator.
# On Linux the comparator uses bubblewrap as a sandbox. On other systems it runs without one.
set -eu
cd "$(dirname "$0")/../lean"
if grep -rnE '(^|[^A-Za-z_`])(sorry|admit|native_decide|implemented_by|extern)([^A-Za-z_`]|$)|^ *axiom ' \
    --include='*.lean' LinearFlow LinearFlow.lean DeepLinearSolution.lean; then
  echo "The files above contain a forbidden word."; exit 1
fi
lake exe cache get
lake build
lake env lean Axioms.lean
if [ "$(uname)" = Linux ]; then lake comparator; else lake comparator --inadvisably-no-sandbox; fi
