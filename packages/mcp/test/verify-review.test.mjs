// Astra F1 (ops/strategy/2026-12-09-verify): verify_program's text counts only completed checks.
import test from 'node:test';
import assert from 'node:assert/strict';
import { TOOLS } from '../src/tools.mjs';
import { fakeChain, upgradeable, TOURNAMENT_PD } from '../../../apps/workbench/test/fake-chain.mjs';

const STAKE = 'Stake11111111111111111111111111111111111111';

test('Astra F1: MCP excludes open obligations from completed checks', async () => {
  const { fetchImpl } = fakeChain({ accounts: upgradeable(STAKE, TOURNAMENT_PD) });
  const result = await TOOLS.find((t) => t.name === 'verify_program').run({ programId: STAKE }, { env: {}, fetchImpl });
  const completed = result.structured.checked.filter((c) => c.level !== 'open').length;
  const open = result.structured.checked.length - completed;
  assert.ok(open > 0, 'the fixture has open obligations');
  assert.equal(Number(/(\d+) machine-checked fact/.exec(result.text)[1]), completed);
  assert.match(result.text, new RegExp(`${open} open`));
});
