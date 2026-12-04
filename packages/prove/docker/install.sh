#!/usr/bin/env bash
# Install the pinned prove toolchain into $PROVE_HOME (default ~/.leansvm-prove). Used by the Docker image,
# by `lean-solana prove setup` on WSL or Linux, and by CI. Idempotent: finished steps are skipped.
# Cold run: ~41 min and ~16 GB (Mathlib clone, Charon build, miri sysroot). Pins match SPIKE-PROVE.md.
set -euo pipefail

AENEAS_TAG=nightly-2026.12.03-bdd300b
CHARON_REV=c15e066e00d7e4968a743d5095aa8e14e5a7c530
NODE_VERSION=v24.11.1
PROVE_HOME=${PROVE_HOME:-$HOME/.leansvm-prove}
SRC=$PROVE_HOME/src
mkdir -p "$PROVE_HOME/bin" "$SRC"
step() { echo "== $1"; }

if command -v apt-get >/dev/null && { ! command -v git || ! command -v curl || ! command -v cc; } >/dev/null; then
  step "apt packages"
  export DEBIAN_FRONTEND=noninteractive
  apt-get update -qq
  apt-get install -y -qq --no-install-recommends ca-certificates curl git build-essential pkg-config libgmp-dev unzip zstd xz-utils >/dev/null
fi

if ! command -v node >/dev/null; then
  step "node $NODE_VERSION"
  curl -sSfL "https://nodejs.org/dist/$NODE_VERSION/node-$NODE_VERSION-linux-x64.tar.xz" | tar -xJ -C "$SRC"
  ln -sf "$SRC/node-$NODE_VERSION-linux-x64/bin/node" "$PROVE_HOME/bin/node"
fi

if [ ! -x "$HOME/.elan/bin/lake" ]; then
  step "elan"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH=$PROVE_HOME/bin:$HOME/.elan/bin:$HOME/.cargo/bin:$PATH

if [ ! -x "$PROVE_HOME/bin/aeneas" ]; then
  step "aeneas $AENEAS_TAG"
  mkdir -p "$SRC/aeneas"
  curl -sSfL "https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_TAG/aeneas-linux-x86_64.tar.gz" | tar -xz -C "$SRC/aeneas"
  A=$(dirname "$(find "$SRC/aeneas" -name aeneas -type f -perm -u+x | head -1)")
  # The release ships the prebuilt Aeneas Lean library as an archive inside backends/lean/.lake.
  ( cd "$A/backends/lean/.lake" && [ -d build ] || tar -xzf lean-build-aeneas-x86_64-unknown-linux-gnu.tar.gz )
  ln -sfn "$A/backends/lean" "$PROVE_HOME/aeneas-lean"
  ln -sf "$A/aeneas" "$PROVE_HOME/bin/aeneas"
fi

if [ ! -x "$PROVE_HOME/bin/charon" ]; then
  step "charon $CHARON_REV (rustup nightly + cargo build, ~9 min)"
  command -v rustup >/dev/null || curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none
  [ -d "$SRC/charon" ] || git clone -q https://github.com/AeneasVerif/charon "$SRC/charon"
  git -C "$SRC/charon" checkout -q "$CHARON_REV"
  # Charon builds crates/minirust from a git submodule; a plain clone leaves it empty.
  git -C "$SRC/charon" submodule update --init --recursive -q
  ( cd "$SRC/charon/charon" && CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-4} cargo build --release -q )
  ln -sf "$SRC/charon/charon/target/release/charon" "$PROVE_HOME/bin/charon"
  ln -sf "$SRC/charon/charon/target/release/charon-driver" "$PROVE_HOME/bin/charon-driver"
fi

WS=$PROVE_HOME/ws
if [ ! -f "$WS/lake-manifest.json" ] || [ ! -d "$WS/.lake/packages/mathlib" ]; then
  step "lean workspace: lake update + Mathlib cache (~17 min)"
  mkdir -p "$WS"
  cp "$PROVE_HOME/aeneas-lean/lean-toolchain" "$WS/"
  printf 'name = "leansvm_prove"\n\n[[require]]\nname = "aeneas"\npath = "../aeneas-lean"\n' > "$WS/lakefile.toml"
  ( cd "$WS" && lake update )
  # The first Mathlib cache fetch can miss files; retry.
  ( cd "$WS" && for i in 1 2 3; do lake exe cache get && break; sleep 5; done )
fi

if [ ! -f "$PROVE_HOME/.charon-warm" ]; then
  step "prewarm charon (one-time miri core sysroot, ~12 min)"
  T=$(mktemp -d)
  mkdir -p "$T/src"
  printf '[package]\nname = "warm"\nversion = "0.0.0"\nedition = "2021"\n' > "$T/Cargo.toml"
  echo 'pub fn f(a: u64) -> Option<u64> { a.checked_add(1) }' > "$T/src/lib.rs"
  ( cd "$T" && charon cargo --preset=aeneas >/dev/null )
  rm -rf "$T"
  touch "$PROVE_HOME/.charon-warm"
fi

echo "charon: $(charon version)"
echo "aeneas: $(aeneas -version)"
echo "lean:   $(cd "$WS" && lean --version)"
echo "PROVE_SETUP_DONE"
