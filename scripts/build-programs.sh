#!/usr/bin/env bash
# Builds every program in theorems/programs into theorems/tests/fixtures, where the theorems load it.
# Run after changing a program: the theorems test the committed .so, not the source.
set -euo pipefail
cd "$(dirname "$0")/.."

out=theorems/tests/fixtures
for manifest in theorems/solana-programs/*/Cargo.toml; do
    cargo build-sbf --manifest-path "$manifest" --sbf-out-dir "$out"
done
# build-sbf also writes a deploy keypair per program; the theorems need only the .so.
rm -f "$out"/*-keypair.json
