#!/bin/sh
# Run from the directory containing lakefile.lean. Does not delete any cache.
set -eu
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
lean --version
lake --fail-fast --no-cache --rehash build AA_Statement
lake env lean -j 1 CheckQuestion.lean
lake env lean -j 1 AA_Verify.lean
lake env lean -j 1 --run ReplayProof.lean
