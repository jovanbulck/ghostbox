// Run with:  node test.js
// Checks the semantics against the traces in the paper / slides, and the
// non-interference verdicts for every example.
'use strict';
const M = require('./engine.js');
const EX = require('./examples.js');
const assert = require('assert');

let failures = 0;
function check(name, fn) {
  try { fn(); console.log('  ok   ' + name); }
  catch (e) { failures++; console.log('  FAIL ' + name + '\n       ' + e.message); }
}
const cfg = { robSize: 6, obsPc: true, obsMem: true };
function load(id) {
  const ex = EX.find(e => e.id === id);
  const p = M.parseProgram(ex.program), i = M.parseInit(ex.init);
  assert.deepStrictEqual(p.errors, []); assert.deepStrictEqual(i.errors, []);
  return { ex, prog: p.prog, init: i };
}
const regs = s => Object.fromEntries(Object.entries(s.rho).map(([k, v]) => [k, v.v]));
const run2 = (ex, init) => {
  const o = {};
  for (const k of init.secrets) o[k] = ex.run2 && k in ex.run2 ? ex.run2[k] : 0;
  return o;
};

console.log('semantics');
check('sum loop ends with sum = 9 (in-order)', () => {
  const { prog, init, ex } = load('sum');
  const r = M.replay('inorder', prog, M.initialState(init), cfg, Array(14).fill('s'));
  assert.strictEqual(r.error, null);
  const last = r.states[r.states.length - 1];
  assert.ok(M.halted('inorder', last, prog), 'program halted');
  assert.strictEqual(last.rho.sum.v, 9);
});

check('Fig. 5/6 trace of the paper', () => {
  const { prog, init, ex } = load('ooo');
  const r = M.replay('ooo', prog, M.initialState(init), cfg, ex.traces.ooo.split(' '));
  assert.strictEqual(r.error, null);
  const S = r.states;
  // after 3 fetches + execute 0 + commit: (3) pc=1, i=4
  assert.strictEqual(S[5].pc, 1); assert.strictEqual(S[5].rho.i.v, 4);
  // (4) fetch with prediction: @3 : pc <- 5
  assert.deepStrictEqual([S[6].rob[2].k, S[6].rob[2].spec, S[6].rob[2].target, S[6].rob[2].src], ['pc', true, 5, 3]);
  // (5) execute entry 3: i <- 5
  assert.strictEqual(S[8].rob[3].val.v, 5);
  // (6) execute 0 and 1: n <- 7 (leak 12), r0 <- 1
  assert.deepStrictEqual(M.obsVisible(r.steps[8].obs, cfg)[0], { k: 'mem', a: 12, t: false });
  assert.strictEqual(S[10].rob[0].val.v, 7); assert.strictEqual(S[10].rob[1].val.v, 1);
  // (7) two commits: pc=3, n=7, r0=1, i=4
  assert.deepStrictEqual([S[12].pc, regs(S[12])], [3, { i: 4, n: 7, r0: 1 }]);
  // (8) misprediction detected: squash, pc = 4, i stays 4
  assert.deepStrictEqual([S[13].pc, S[13].rob.length, S[13].rho.i.v], [4, 0, 4]);
  assert.strictEqual(r.steps[12].info.rule, 'Commit-squash');
});

check('Spectre v1 leaks 1234 transiently (Fig. 8)', () => {
  const { prog, init, ex } = load('v1');
  const r = M.replay('ooo', prog, M.initialState(init), cfg, ex.traces.ooo.split(' '));
  assert.strictEqual(r.error, null);
  assert.deepStrictEqual(r.steps[5].obs[0], { k: 'mem', a: 3, t: false });
  assert.deepStrictEqual(r.steps[6].obs[0], { k: 'mem', a: 1234, t: true });
  const last = r.states[r.states.length - 1];
  assert.strictEqual(last.pc, 5); assert.strictEqual(last.rho.r0.v, 0);
  assert.ok(M.halted('ooo', last, prog));
});

check('Spectre v4: store bypass, then squash and re-execute', () => {
  const { prog, init, ex } = load('v4');
  const r = M.replay('ooo', prog, M.initialState(init), cfg, ex.traces.ooo.split(' '));
  assert.strictEqual(r.error, null);
  assert.ok(r.states[6].rob[1].spec, 'load tagged speculative');
  assert.deepStrictEqual(r.steps[6].obs[0], { k: 'mem', a: 1234, t: true });
  assert.strictEqual(r.steps[9].info.rule, 'Commit-squash');
  const last = r.states[r.states.length - 1];
  assert.deepStrictEqual([last.pc, last.rho.r1.v, last.mem[7].v], [4, 0, 0]);
});

check('Spectre v2: attacker-chosen jump target', () => {
  const { prog, init, ex } = load('v2');
  const r = M.replay('ooo', prog, M.initialState(init), cfg, ex.traces.ooo.split(' '));
  assert.strictEqual(r.error, null);
  assert.deepStrictEqual(r.steps[5].obs[0], { k: 'mem', a: 1234, t: true });
  const last = r.states[r.states.length - 1];
  assert.deepStrictEqual([last.pc, last.rho.r0.v], [3, 0]);
});

check('fence blocks younger instructions', () => {
  const { prog, init } = load('v1fence');
  const r = M.replay('ooo', prog, M.initialState(init), cfg, 'f f fN f f f'.split(' '));
  const o = M.oooOptions(r.states[6], prog, cfg);
  assert.ok(!o.exec[4].ok && /fence/.test(o.exec[4].reason));
});

check('commit only the oldest, resolved entry; ROB size respected', () => {
  const { prog, init } = load('ooo');
  const c1 = { ...cfg, robSize: 2 };
  const r = M.replay('ooo', prog, M.initialState(init), c1, 'f f f'.split(' '));
  assert.ok(/ROB full/.test(r.error));
  const o = M.oooOptions(r.states[2], prog, c1);
  assert.ok(!o.commit.ok);
  assert.ok(o.exec[1].ok, 'load[12] has no dependencies'); assert.ok(!o.exec[0].done);
});

check('hlt ends execution; fetching stops at hlt, also on a mispredicted path', () => {
  const prog = M.parseProgram('beqz r0 3\nx <- 1\nhlt\ny <- 2\nhlt').prog;
  const s0 = M.initialState(M.parseInit('r0 = 1'));
  // in-order: not taken -> x <- 1 -> halted at the hlt at address 2
  const a = M.replay('inorder', prog, s0, cfg, ['s', 's']);
  assert.strictEqual(a.error, null);
  assert.ok(M.halted('inorder', a.states[2], prog));
  assert.deepStrictEqual(M.directives('inorder', a.states[2], prog, cfg), []);
  // out-of-order: mispredict taken, fetch y <- 2, then fetching stops at the hlt at 4
  const b = M.replay('ooo', prog, s0, cfg, ['fT', 'f']);
  const o = M.oooOptions(b.states[2], prog, cfg);
  assert.ok(!o.fetch.ok && /hlt/.test(o.fetch.reason));
  assert.ok(!M.halted('ooo', b.states[2], prog), 'not halted while the ROB is non-empty');
  // squash, then the correct path runs to the hlt at 2
  const c = M.replay('ooo', prog, s0, cfg, ['fT', 'f', 'c', 'f', 'c']);
  assert.strictEqual(c.error, null);
  const last = c.states[c.states.length - 1];
  assert.deepStrictEqual([last.pc, last.rho.x.v, (last.rho.y || M.ZERO).v], [2, 1, 0]);
  assert.ok(M.halted('ooo', last, prog));
});

check('password checks: correct result; the leaky one leaks through pc or memory, but finishing alone is not visible', () => {
  for (const id of ['pwleak', 'pwct']) {
    const { prog, init } = load(id);
    for (const [pw, want] of [[[1, 2], 1], [[1, 5], 0], [[7, 2], 0]]) {
      const s0 = M.initialState(init, { 'm:20': pw[0], 'm:21': pw[1] });
      const r = M.replay('inorder', prog, s0, cfg, Array(40).fill('s'));
      const last = r.states[r.states.length - 1];
      assert.ok(M.halted('inorder', last, prog), id + ' halts');
      assert.strictEqual(last.rho.r.v, want, `${id} with password ${pw}`);
    }
  }
  const { prog, init, ex } = load('pwleak');
  const nis = c => M.search('inorder', prog, M.initialState(init), M.initialState(init, run2(ex, init)), { ...cfg, ...c }, {});
  assert.ok(nis({ obsPc: false }).found, 'the number of loads reveals the early return');
  const blind = nis({ obsPc: false, obsMem: false });
  assert.ok(!blind.found && blind.complete, 'without pc observation, a finished run just idles');
});

check('only memory cells can be secret', () => {
  assert.strictEqual(M.parseInit('k = 5 secret').errors.length, 1);
  assert.deepStrictEqual(M.parseInit('[3] = 5 secret').secrets, ['m:3']);
});

check('every example trace replays', () => {
  for (const ex of EX) {
    const p = M.parseProgram(ex.program), i = M.parseInit(ex.init);
    assert.deepStrictEqual(p.errors, [], ex.id); assert.deepStrictEqual(i.errors, [], ex.id);
    for (const [sem, t] of Object.entries(ex.traces)) {
      assert.ok(ex.sems.includes(sem), ex.id + ': trace for a semantics it is not listed under');
      const r = M.replay(sem, p.prog, M.initialState(i), cfg, t.split(' '));
      assert.strictEqual(r.error, null, ex.id + ': ' + r.error);
    }
  }
});

check('run to end: out-of-order with the fixed strategy ends in the same state as in-order', () => {
  for (const ex of EX) {
    const p = M.parseProgram(ex.program), i = M.parseInit(ex.init);
    if (!p.prog.length) continue;
    const run = sem => {
      let s = M.initialState(i), n = 0, d, squashes = 0;
      while ((d = M.autoDirective(sem, s, p.prog, cfg)) && n++ < 5000) {
        const r = M.step(sem, s, p.prog, d, cfg);
        if (r.info.rule === 'Commit-squash') squashes++;
        s = r.state;
      }
      assert.ok(M.halted(sem, s, p.prog), `${ex.id} / ${sem} finishes`);
      return { s, squashes };
    };
    const a = run('inorder').s, { s: b, squashes } = run('ooo');
    assert.deepStrictEqual(regs(b), regs(a), ex.id + ': registers');
    assert.deepStrictEqual(Object.fromEntries(Object.entries(b.mem).map(([k, v]) => [k, v.v])),
      Object.fromEntries(Object.entries(a.mem).map(([k, v]) => [k, v.v])), ex.id + ': memory');
    if (ex.id === 'sum') assert.strictEqual(squashes, 1, 'the sum loop mispredicts once, at its exit');
  }
});

check('run to end: every prepared example run, continued with the fixed strategy, finishes', () => {
  for (const ex of EX.filter(e => e.traces && e.traces.ooo)) {
    const p = M.parseProgram(ex.program);
    let s = M.initialState(M.parseInit(ex.init)), n = 0, d;
    for (const x of ex.traces.ooo.split(/\s+/)) s = M.step('ooo', s, p.prog, x, cfg).state;
    while ((d = M.autoDirective('ooo', s, p.prog, cfg)) && n++ < 5000) s = M.step('ooo', s, p.prog, d, cfg).state;
    assert.ok(M.halted('ooo', s, p.prog), ex.id);
  }
});

console.log('non-interference (bounded exhaustive search)');
const expect = {
  sum: { inorder: false, ooo: false },
  branch: { inorder: true, ooo: true },
  v1: { inorder: false, ooo: true },
  v1mask: { inorder: false, ooo: false },
  v1fence: { inorder: false, ooo: false },
  v2: { inorder: false, ooo: true },
  v4: { inorder: false, ooo: true },
  pwleak: { inorder: true, ooo: true },
  pwct: { inorder: false, ooo: false },
};
for (const id of Object.keys(expect)) {
  for (const sem of ['inorder', 'ooo']) {
    check(`${id} / ${sem}: ${expect[id][sem] ? 'counterexample' : 'secure'}`, () => {
      const { prog, init, ex } = load(id);
      const t0 = Date.now();
      const res = M.search(sem, prog, M.initialState(init), M.initialState(init, run2(ex, init)), cfg, {});
      const ms = Date.now() - t0;
      assert.strictEqual(res.found, expect[id][sem], JSON.stringify(res));
      if (!res.found) assert.ok(res.complete, 'search should be exhaustive: ' + JSON.stringify(res));
      process.stdout.write(`       (${res.explored} state pairs, ${ms} ms${res.found ? ', trace: ' + res.trace.join(' ') : ''})\n`);
    });
  }
}

console.log(failures ? `\n${failures} FAILED` : '\nall tests passed');
process.exit(failures ? 1 : 0);
