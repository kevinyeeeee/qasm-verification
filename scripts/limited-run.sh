#!/usr/bin/env bash
# Hard per-process limits, inherited by every child. Build with -j1.
set -euo pipefail
ulimit -Sv 2097152
ulimit -Hv 2097152
ulimit -St 60
ulimit -Ht 60
ulimit -c 0
# Limit Haskell heap use as well as total virtual memory. Do not put -N in
# GHCRTS: some tools (ghc-pkg, runghc) use the non-threaded runtime.
export GHCRTS="-M512m"
exec timeout --kill-after=3s 75s nice -n 10 "$@"
