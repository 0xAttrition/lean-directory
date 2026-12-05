# bash -s <fixture dir> <Audit.lean>: compile the stand-in crate, CustomSpec, Expected and Bridge modules with
# plain Lean (no Aeneas, no Mathlib) and run Audit.lean on them twice: the spec file as written, then with an
# unused `sorry` theorem appended to it.
set -e
FIX="$1"; AUDIT="$2"
export PATH="$HOME/.elan/bin:$PATH"
LEAN=$(cd "$HOME/.leansvm-prove/ws" && elan which lean)
# Audit.lean's findSysroot runs `lean` from PATH, so the workspace toolchain goes first.
export PATH="$(dirname "$LEAN"):$PATH"
"$LEAN" --version
REF=my_crate.ledger.debit
ARGS="ledger_debit_refines=$REF wrapped_refines=$REF vacuous_refines=$REF other_refines=$REF taut_refines=$REF impossible_refines=$REF missing_refines=$REF"
for scenario in clean sneak; do
  D=$(mktemp -d)
  for m in Crate CustomSpec Expected Bridge; do tr -d '\r' < "$FIX/$m.lean" > "$D/$m.lean"; done
  if [ "$scenario" = sneak ]; then printf '\ntheorem CustomSpec.sneak : False := sorry\n' >> "$D/CustomSpec.lean"; fi
  for m in Crate CustomSpec Expected Bridge; do (cd "$D" && LEAN_PATH="$D" "$LEAN" -o "$D/$m.olean" "$D/$m.lean"); done
  echo "@@SCENARIO@@ $scenario"
  (cd "$D" && LEAN_PATH="$D" "$LEAN" --run "$AUDIT" $ARGS)
  rm -rf "$D"
done
