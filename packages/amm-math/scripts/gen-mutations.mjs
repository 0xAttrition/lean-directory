// Regenerate every mutations/*.lean from its production module and one-line
// change. Run after editing a production module: node scripts/gen-mutations.mjs
import fs from "node:fs";
import path from "node:path";
import { mutationText, PKG_ROOT } from "../test/lean-harness.mjs";
import { AMM_MUTATIONS } from "../src/index.mjs";

for (const m of AMM_MUTATIONS) {
  fs.writeFileSync(path.join(PKG_ROOT, m.file), mutationText(m));
  console.log(`wrote ${m.file}`);
}
