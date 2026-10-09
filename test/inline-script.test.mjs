import { readFileSync } from 'node:fs';
import { Script, runInNewContext } from 'node:vm';
import { it } from 'node:test';
import assert from 'node:assert/strict';

it('the rendered dashboard contains valid JavaScript', () => {
  // Il parse del file server non vede gli escape persi nel template HTML.
  const source = readFileSync(new URL('../dashboard.mjs', import.meta.url), 'utf8');
  const start = source.indexOf('function renderHTML() {');
  const marker = '</html>`;';
  const end = source.indexOf(marker, start) + marker.length;
  assert.ok(start >= 0 && end > start);
  const render = runInNewContext(`(${source.slice(start, end)}\n})`, {
    SESSION_AWAITING_THRESHOLD: 30000, PROJECT_VERSION: 'test',
  });
  const scripts = [...render().matchAll(/<script[^>]*>([\s\S]*?)<\/script>/g)];
  assert.ok(scripts.length > 0);
  for (const [, script] of scripts) assert.doesNotThrow(() => new Script(script));
});
