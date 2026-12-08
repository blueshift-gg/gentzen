#!/usr/bin/env bash
# Builds theorems/solana-programs/* and Vector's Ed25519 program into theorems/tests/fixtures.
# Run after changing a program: the theorems test the committed .so, not the source.
set -euo pipefail
cd "$(dirname "$0")/.."

out=theorems/tests/fixtures
# build-sbf also writes a deploy keypair per program; the theorems need only the .so.
trap 'rm -f "$out"/*-keypair.json' EXIT

# Vector (blueshift-gg/vector) must be checked out next to gentzen, clean, at the pinned rev.
vector=../vector
rev=$(sed -n 's/^vector-core = .*rev = "\([0-9a-f]*\)".*/\1/p' theorems/Cargo.toml)
if [ "$(git -C "$vector" rev-parse HEAD)" != "$rev" ] || [ -n "$(git -C "$vector" status --porcelain)" ]; then
    echo "check out $vector at $rev with no local changes first" >&2
    exit 1
fi

for manifest in theorems/solana-programs/*/Cargo.toml; do
    cargo build-sbf --manifest-path "$manifest" --sbf-out-dir "$out"
done
cargo build-sbf --manifest-path "$vector/programs/ed25519/Cargo.toml" --sbf-out-dir "$out"
