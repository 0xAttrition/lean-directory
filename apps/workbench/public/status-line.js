// The footer status line, from a GET /v1/status body. Pure, so the expiry can be tested with a fake clock.
// Ages come from the server's evaluatedAt plus the time since the body arrived (receivedAt, this
// browser's clock), so a wrong local clock cannot keep a check fresh. A shown check turns stale on
// its own once its window passes, even if every refresh fails.

const ago = (ms) => {
  const m = Math.max(0, Math.floor(ms / 60_000));
  return m < 1 ? 'under a minute ago' : m < 120 ? `${m} min ago` : `${Math.floor(m / 60)} h ago`;
};
const names = (cs) => cs.map((c) => c.label).join(', ');

/**
 * Time since rec ({ wall, mono } taken when the body arrived), as the larger of the wall and monotonic
 * clocks: a wall clock set back cannot shrink it, nor can a monotonic clock that paused during a suspend.
 */
export const elapsedSince = (rec, wall = Date.now(), mono = performance.now()) => Math.max(wall - rec.wall, mono - rec.mono);

/** { state: 'up' | 'degraded' | 'down' | 'stale', text } */
export function statusLine(body, receivedAt, now) {
  const evaluated = Date.parse(body?.evaluatedAt);
  const raw = Array.isArray(body?.checks) ? body.checks : [];
  if (!Number.isFinite(evaluated) || raw.length === 0) return { state: 'stale', text: 'Live checks: no report from the external monitor.' };
  const elapsed = Math.max(0, now - receivedAt);
  const checks = raw.map((c) => {
    const age = evaluated - Date.parse(c.lastCheckedAt) + elapsed;
    const fresh = (c.state === 'up' || c.state === 'down') && age <= c.staleAfterMinutes * 60_000;
    return { label: String(c.label), state: fresh ? c.state : 'stale', age };
  });
  const up = checks.filter((c) => c.state === 'up');
  const down = checks.filter((c) => c.state === 'down');
  const stale = checks.filter((c) => c.state === 'stale');
  const state = up.length === checks.length ? 'up' : down.length === checks.length ? 'down' : down.length ? 'degraded' : 'stale';
  const fresh = checks.filter((c) => c.state !== 'stale');
  if (!fresh.length) return { state, text: 'Live checks: no recent report from the external monitor.' };
  const parts = [state === 'up' ? `All ${checks.length} live checks passing.` : `${up.length} of ${checks.length} live checks passing.`];
  if (down.length) parts.push(`Failing: ${names(down)}.`);
  if (stale.length) parts.push(`Overdue: ${names(stale)}.`);
  parts.push(`Last check ${ago(Math.min(...fresh.map((c) => c.age)))}.`);
  return { state, text: parts.join(' ') };
}
