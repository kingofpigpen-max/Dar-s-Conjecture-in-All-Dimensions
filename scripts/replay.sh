#!/bin/sh
# Run the Lean kernel on one module per process, including the root import.
set -eu
cd "$(dirname "$0")/.."
if [ "${1:-}" != "--in-lake" ]; then
  lake build Dar
  exec lake env sh scripts/replay.sh --in-lake "$@"
fi
shift

replay_module() {
  DAR_REPLAY_MODULE="$1" LEAN_NUM_THREADS=1 lean scripts/Replay.lean
}

if [ "$#" -gt 0 ]; then
  for module in "$@"; do replay_module "$module"; done
else
  for file in Dar/*.lean; do
    name=${file#Dar/}
    replay_module "Dar.${name%.lean}"
  done
  replay_module Dar
fi
