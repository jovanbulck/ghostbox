/*
 * Formal model of a simple ISA with in-order and out-of-order/speculative
 * semantics, following F. Piessens, "Transient Execution Attacks",
 * IEEE S&P Magazine 2023, and the DSS lecture slides.
 *
 * Pure functions, no DOM. Loadable in the browser (window.Model) and in node.
 *
 * Values carry a taint bit (t) that records whether they were derived from a
 * location marked secret. Taint is only used for highlighting; the authoritative
 * security check is non-interference (compare two runs).
 */
(function (root) {
  'use strict';

  const ZERO = Object.freeze({ v: 0, t: false });
  const KEYWORDS = new Set(['load', 'store', 'jmp', 'beqz', 'fence', 'hlt', 'leak', 'pc']);
  const IDENT = "[A-Za-z_][A-Za-z0-9_']*";
  const ARROW = '(?:<-|←|:=)';

  // ------------------------------------------------------------------ parsing

  function checkReg(r) {
    if (r === 'pc') throw new Error('pc is not a general-purpose register (pc ∉ Regs)');
    if (KEYWORDS.has(r)) throw new Error(`'${r}' is a keyword, not a register name`);
    if (!new RegExp('^' + IDENT + '$').test(r)) throw new Error(`'${r}' is not a valid register name`);
  }

  function tokenize(src) {
    const toks = [];
    let i = 0;
    while (i < src.length) {
      const rest = src.slice(i);
      let m;
      if ((m = rest.match(/^\s+/))) { i += m[0].length; continue; }
      if ((m = rest.match(/^\d+/))) { toks.push({ t: 'num', v: parseInt(m[0], 10) }); i += m[0].length; continue; }
      if ((m = rest.match(new RegExp('^' + IDENT)))) { toks.push({ t: 'id', v: m[0] }); i += m[0].length; continue; }
      if ((m = rest.match(/^(<=|>=|==|!=|≤|≥|≠|<|>|\+|-|\*|×|%|&|\||\^|\(|\))/))) {
        const norm = { '×': '*', '≤': '<=', '≥': '>=', '≠': '!=' };
        toks.push({ t: 'op', v: norm[m[0]] || m[0] });
        i += m[0].length;
        continue;
      }
      throw new Error(`unexpected character '${rest[0]}' in expression`);
    }
    return toks;
  }

  // precedence levels, lowest first
  const LEVELS = [['<', '<=', '>', '>=', '==', '!='], ['|'], ['^'], ['+', '-'], ['*', '%', '&']];
  function precOf(op) { return LEVELS.findIndex(l => l.includes(op)); }

  function parseExpr(src) {
    const toks = tokenize(src);
    if (!toks.length) throw new Error('empty expression');
    let p = 0;
    const peek = () => toks[p];
    function level(n) {
      if (n === LEVELS.length) return atom();
      let a = level(n + 1);
      while (peek() && peek().t === 'op' && LEVELS[n].includes(peek().v)) {
        const op = toks[p++].v;
        const b = level(n + 1);
        a = { k: 'bin', op, a, b };
      }
      return a;
    }
    function atom() {
      const t = toks[p++];
      if (!t) throw new Error('expression ends unexpectedly');
      if (t.t === 'num') return { k: 'num', v: t.v };
      if (t.t === 'id') { checkReg(t.v); return { k: 'reg', r: t.v }; }
      if (t.v === '(') {
        const e = level(0);
        if (!peek() || peek().v !== ')') throw new Error("missing ')'");
        p++;
        return e;
      }
      throw new Error(`unexpected '${t.v}' in expression`);
    }
    const e = level(0);
    if (p < toks.length) throw new Error(`unexpected '${toks[p].v}' in expression`);
    return e;
  }

  function parseInstr(s) {
    let m;
    if (/^fence$/.test(s)) return { op: 'fence' };
    if (/^hlt$/.test(s)) return { op: 'hlt' };
    if ((m = s.match(new RegExp(`^leak\\s+(${IDENT})$`)))) {
      checkReg(m[1]);
      // leak r is a pseudo-instruction for  dummy <- load[r]
      return { op: 'load', r: 'dummy', e: { k: 'reg', r: m[1] }, leak: m[1] };
    }
    if ((m = s.match(/^jmp\s+(.+)$/))) return { op: 'jmp', e: parseExpr(m[1]) };
    if ((m = s.match(new RegExp(`^beqz\\s+(${IDENT})\\s*,?\\s*(\\d+)$`)))) {
      checkReg(m[1]);
      return { op: 'beqz', r: m[1], v: parseInt(m[2], 10) };
    }
    if (/^beqz\b/.test(s)) throw new Error('syntax: beqz r v   (v must be a constant code address)');
    if ((m = s.match(new RegExp(`^store\\s*\\[(.+)\\]\\s*${ARROW}\\s*(\\S+)$`)))) {
      checkReg(m[2]);
      return { op: 'store', e: parseExpr(m[1]), r: m[2] };
    }
    if (/^store\b/.test(s)) throw new Error('syntax: store[e] <- r   (r must be a register)');
    if ((m = s.match(new RegExp(`^(${IDENT})\\s*${ARROW}\\s*load\\s*\\[(.+)\\]$`)))) {
      checkReg(m[1]);
      return { op: 'load', r: m[1], e: parseExpr(m[2]) };
    }
    if ((m = s.match(new RegExp(`^(\\S+)\\s*${ARROW}\\s*(.+)$`)))) {
      checkReg(m[1]);
      return { op: 'asg', r: m[1], e: parseExpr(m[2]) };
    }
    throw new Error(`cannot parse instruction '${s}'`);
  }

  function stripComment(line) { return line.replace(/[;#].*$/, '').trim(); }

  /** Parse a program text. Returns {prog, errors:[{line, msg}]}. Each instruction gets .line (0-based text line). */
  function parseProgram(text) {
    const prog = [];
    const errors = [];
    const labels = [];
    text.split('\n').forEach((raw, ln) => {
      let s = stripComment(raw);
      let m;
      let label = null;
      if ((m = s.match(/^(\d+)\s*:\s*(.*)$/))) { label = parseInt(m[1], 10); s = m[2].trim(); }
      if (!s || s === '...' || s === '…') return;
      try {
        const ins = parseInstr(s);
        ins.line = ln;
        const cm = raw.match(/[;#]\s*(.*)$/);
        if (cm && cm[1].trim()) ins.comment = cm[1].trim();
        labels.push({ label, ln, addr: prog.length });
        prog.push(ins);
      } catch (err) {
        errors.push({ line: ln, msg: err.message });
      }
    });
    if (!errors.length) {
      for (const l of labels) {
        if (l.label !== null && l.label !== l.addr)
          errors.push({ line: l.ln, msg: `label ${l.label}: but this is instruction number ${l.addr} (labels are optional)` });
      }
    }
    return { prog, errors };
  }

  /**
   * Parse the initial state. Lines like
   *   i = 2            a register
   *   [3] = 1234 secret   a memory cell, marked secret
   * Several assignments may be separated by commas.
   */
  function parseInit(text) {
    const regs = {}, mem = {}, secrets = [], errors = [];
    text.split('\n').forEach((raw, ln) => {
      const s = stripComment(raw);
      if (!s) return;
      for (const part of s.split(',').map(x => x.trim()).filter(Boolean)) {
        let m;
        if ((m = part.match(/^(?:mem\s*)?\[\s*(-?\d+)\s*\]\s*=\s*(-?\d+)\s*(secret)?$/i))) {
          const a = parseInt(m[1], 10);
          mem[a] = parseInt(m[2], 10);
          if (m[3]) secrets.push('m:' + a);
        } else if ((m = part.match(new RegExp(`^(${IDENT})\\s*=\\s*(-?\\d+)\\s*(secret)?$`, 'i')))) {
          try { checkReg(m[1]); } catch (e) { errors.push({ line: ln, msg: e.message }); continue; }
          regs[m[1]] = parseInt(m[2], 10);
          if (m[3]) errors.push({ line: ln, msg: 'only memory cells can be secret; registers hold the (public) inputs' });
        } else {
          errors.push({ line: ln, msg: `cannot parse '${part}' (expected  r = 5  or  [3] = 1234 secret)` });
        }
      }
    });
    return { regs, mem, secrets, errors };
  }

  /** Build an initial program state. overrides: {'m:3': 0} replaces secret memory values (used for run 2). Only memory can be secret. */
  function initialState(init, overrides) {
    overrides = overrides || {};
    const sec = new Set(init.secrets);
    const rho = {}, mem = {};
    for (const r of Object.keys(init.regs)) rho[r] = { v: init.regs[r], t: false };
    for (const a of Object.keys(init.mem)) {
      const key = 'm:' + a;
      mem[a] = { v: key in overrides ? overrides[key] : init.mem[a], t: sec.has(key) };
    }
    return { pc: 0, rho, mem, rob: [] };
  }

  // --------------------------------------------------------------- evaluation

  function binop(op, x, y) {
    switch (op) {
      case '+': return x + y;
      case '-': return x - y;
      case '*': return x * y;
      case '%': return y === 0 ? 0 : ((x % y) + y) % y;
      case '&': return x & y;
      case '|': return x | y;
      case '^': return x ^ y;
      case '<': return +(x < y);
      case '<=': return +(x <= y);
      case '>': return +(x > y);
      case '>=': return +(x >= y);
      case '==': return +(x === y);
      case '!=': return +(x !== y);
    }
    throw new Error('unknown operator ' + op);
  }

  function evalE(e, get) {
    switch (e.k) {
      case 'num': return { v: e.v, t: false };
      case 'reg': return get(e.r);
      case 'bin': {
        const a = evalE(e.a, get), b = evalE(e.b, get);
        return { v: binop(e.op, a.v, b.v), t: a.t || b.t };
      }
    }
  }

  function exprRegs(e, acc) {
    acc = acc || [];
    if (e.k === 'reg') { if (!acc.includes(e.r)) acc.push(e.r); }
    else if (e.k === 'bin') { exprRegs(e.a, acc); exprRegs(e.b, acc); }
    return acc;
  }

  /** Register names used by a program, in order of first appearance. */
  function programRegs(prog) {
    const acc = [];
    const add = r => { if (!acc.includes(r)) acc.push(r); };
    for (const ins of prog) {
      if (ins.r) add(ins.r);
      if (ins.e) exprRegs(ins.e).forEach(add);
    }
    return acc;
  }

  const readMem = (s, a) => s.mem[a] || ZERO;
  const readReg = (s, r) => s.rho[r] || ZERO;

  function clone(s) {
    return { pc: s.pc, rho: Object.assign({}, s.rho), mem: Object.assign({}, s.mem), rob: s.rob.slice() };
  }

  // ------------------------------------------------------- in-order semantics

  // A state is final when pc is at a hlt instruction (or outside the program).
  const atHalt = (prog, a) => !prog[a] || prog[a].op === 'hlt';
  function inorderHalted(s, prog) { return atHalt(prog, s.pc); }

  function stepInOrder(s, prog) {
    const ins = prog[s.pc];
    if (atHalt(prog, s.pc)) throw new Error('program has terminated');
    const get = r => readReg(s, r);
    const n = clone(s);
    const obs = [];
    let pcT = false, info;
    switch (ins.op) {
      case 'asg': {
        const v = evalE(ins.e, get);
        n.rho[ins.r] = v; n.pc = s.pc + 1;
        info = { rule: 'Assign', msg: `${ins.r} := ${v.v}` };
        break;
      }
      case 'load': {
        const a = evalE(ins.e, get);
        const m = readMem(s, a.v);
        n.rho[ins.r] = { v: m.v, t: m.t || a.t }; n.pc = s.pc + 1;
        obs.push({ k: 'mem', a: a.v, t: a.t });
        info = { rule: ins.leak ? 'Leak' : 'Load', msg: `${ins.r} := mem[${a.v}] = ${m.v}` };
        break;
      }
      case 'store': {
        const a = evalE(ins.e, get), v = get(ins.r);
        n.mem[a.v] = v; n.pc = s.pc + 1;
        obs.push({ k: 'mem', a: a.v, t: a.t });
        info = { rule: 'Store', msg: `mem[${a.v}] := ${v.v}` };
        break;
      }
      case 'jmp': {
        const a = evalE(ins.e, get);
        n.pc = a.v; pcT = a.t;
        info = { rule: 'Jump', msg: `pc := ${a.v}` };
        break;
      }
      case 'beqz': {
        const c = get(ins.r);
        n.pc = c.v === 0 ? ins.v : s.pc + 1; pcT = c.t;
        info = { rule: 'Branch', msg: `${ins.r} = ${c.v}, so the branch is ${c.v === 0 ? 'taken' : 'not taken'}: pc := ${n.pc}` };
        break;
      }
      case 'fence': {
        n.pc = s.pc + 1;
        info = { rule: 'Fence', msg: 'no effect in the sequential semantics' };
        break;
      }
    }
    if (n.pc !== s.pc) obs.push({ k: 'pc', pc: n.pc, t: pcT });   // the pc is observed when it changes
    return { state: n, obs, info };
  }

  // -------------------------------------------------- out-of-order semantics
  //
  // ROB entries (in-flight instructions):
  //   {k:'asg',   r, e, val?}            r <- e      (resolved when val is set)
  //   {k:'load',  r, e, val?, addr, spec} r <- load[e]; after execution r <- v,
  //                                      or @src: r <- v when speculative
  //   {k:'store', e, r, addr?, val?}     store[e] <- r; after execution store[a] <- v
  //   {k:'pc',    target, spec}          pc <- v, or @src: pc <- v when predicted
  //   {k:'fence'}
  // Every entry records src, the code address of the instruction it came from.

  function resolved(en) {
    if (en.k === 'asg' || en.k === 'load') return en.val !== undefined;
    if (en.k === 'store') return en.addr !== undefined;
    return true;
  }

  /** Address of the next instruction to fetch: replay the ROB starting from the architectural pc. */
  function fetchPc(s) {
    let p = s.pc;
    for (const en of s.rob) p = en.k === 'pc' ? en.target : p + 1;
    return p;
  }

  /** Value of register r as seen by ROB entry i: the youngest older entry writing r, else the register file. */
  function lookup(s, i, r) {
    for (let j = i - 1; j >= 0; j--) {
      const en = s.rob[j];
      if ((en.k === 'asg' || en.k === 'load') && en.r === r)
        return en.val !== undefined ? { ok: true, val: en.val, from: j } : { ok: false, dep: j };
    }
    return { ok: true, val: readReg(s, r), from: null };
  }

  function operandRegs(en) {
    if (en.k === 'asg' || en.k === 'load') return exprRegs(en.e);
    if (en.k === 'store') { const a = exprRegs(en.e); if (!a.includes(en.r)) a.push(en.r); return a; }
    return [];
  }

  function execCheck(s, i) {
    const en = s.rob[i];
    if (en.k === 'pc' || en.k === 'fence') return { ok: false, done: true, reason: '' };
    if (resolved(en)) return { ok: false, done: true, reason: 'executed' };
    for (let j = 0; j < i; j++)
      if (s.rob[j].k === 'fence') return { ok: false, reason: `blocked by the fence in ROB entry ${j}` };
    for (const r of operandRegs(en)) {
      const l = lookup(s, i, r);
      if (!l.ok) return { ok: false, reason: `waits for ${r} (ROB entry ${l.dep})` };
    }
    return { ok: true };
  }

  function oooHalted(s, prog) { return s.rob.length === 0 && atHalt(prog, s.pc); }

  /** Everything the attacker may (or may not) do in state s, with reasons. */
  function oooOptions(s, prog, cfg) {
    const out = { fetch: null, exec: [], commit: null };
    const l = fetchPc(s);
    const ins = prog[l];
    if (!ins) out.fetch = { ok: false, l, reason: l === prog.length ? 'end of program' : `no instruction at address ${l}` };
    else if (ins.op === 'hlt') out.fetch = { ok: false, l, ins, reason: 'fetching stops at hlt' };
    else if (s.rob.length >= cfg.robSize) out.fetch = { ok: false, l, ins, reason: `ROB full (size ${cfg.robSize})` };
    else {
      let choices;
      if (ins.op === 'beqz') {
        choices = [
          { d: 'fT', target: ins.v, label: `predict taken (pc ← ${ins.v})` },
          { d: 'fN', target: l + 1, label: `predict not taken (pc ← ${l + 1})` },
        ];
      } else if (ins.op === 'jmp' && ins.e.k !== 'num') {
        choices = prog.map((_, t) => ({ d: 'f@' + t, target: t, label: `predict target ${t}` }));
      } else {
        choices = [{ d: 'f', label: 'fetch' }];
      }
      out.fetch = { ok: true, l, ins, choices };
    }
    out.exec = s.rob.map((_, i) => execCheck(s, i));
    if (!s.rob.length) out.commit = { ok: false, reason: 'ROB empty' };
    else if (!resolved(s.rob[0])) out.commit = { ok: false, reason: 'oldest ROB entry (0) not executed yet' };
    else out.commit = { ok: true };
    return out;
  }

  function oooDirectives(s, prog, cfg) {
    const o = oooOptions(s, prog, cfg);
    const ds = [];
    if (o.fetch.ok) o.fetch.choices.forEach(c => ds.push(c.d));
    o.exec.forEach((c, i) => { if (c.ok) ds.push('e' + i); });
    if (o.commit.ok) ds.push('c');
    return ds;
  }

  function stepOoO(s, prog, d, cfg) {
    const n = clone(s);
    const obs = [];
    let info, pcT = false;
    if (d[0] === 'f') {
      const o = oooOptions(s, prog, cfg).fetch;
      if (!o.ok) throw new Error('cannot fetch: ' + o.reason);
      if (!o.choices.some(c => c.d === d)) throw new Error(`invalid fetch directive ${d} for instruction ${o.l}`);
      const l = o.l, ins = o.ins;
      let en, msg = `fetched instruction ${l} into ROB entry ${s.rob.length}`;
      switch (ins.op) {
        case 'asg':
          en = { k: 'asg', r: ins.r, e: ins.e, src: l };
          if (ins.e.k === 'num') en.val = { v: ins.e.v, t: false };
          break;
        case 'load': en = { k: 'load', r: ins.r, e: ins.e, src: l }; break;
        case 'store': en = { k: 'store', e: ins.e, r: ins.r, src: l }; break;
        case 'fence': en = { k: 'fence', src: l }; break;
        case 'jmp':
          if (ins.e.k === 'num') { en = { k: 'pc', target: ins.e.v, spec: false, src: l }; msg += '; the jump target is a constant, so nothing is predicted'; }
          else {
            const t = parseInt(d.slice(2), 10);
            en = { k: 'pc', target: t, spec: true, src: l };
            msg += `; the jump target is not known yet, so it is predicted to be ${t} (choice of the attacker)`;
          }
          break;
        case 'beqz': {
          const t = d === 'fT' ? ins.v : l + 1;
          en = { k: 'pc', target: t, spec: true, src: l };
          msg += `; the branch is predicted ${d === 'fT' ? 'taken' : 'not taken'} (choice of the attacker); fetching continues at ${t}`;
          break;
        }
      }
      n.rob.push(en);
      obs.push({ k: 'fetch', a: l, t: false });   // the fetched instruction's address leaks (instruction cache)
      info = { rule: en.spec ? 'Fetch-predict' : 'Fetch', msg, changed: s.rob.length };
    } else if (d[0] === 'e') {
      const i = parseInt(d.slice(1), 10);
      if (!(i >= 0 && i < s.rob.length)) throw new Error(`no ROB entry ${i}`);
      const c = execCheck(s, i);
      if (!c.ok) throw new Error(`cannot execute ROB entry ${i}: ${c.reason || 'nothing to execute'}`);
      const en = s.rob[i];
      const get = r => lookup(s, i, r).val;
      if (en.k === 'asg') {
        const val = evalE(en.e, get);
        n.rob[i] = Object.assign({}, en, { val });
        info = { rule: 'Execute', msg: `executed ROB entry ${i}, instruction ${en.src}: ${en.r} ← ${val.v}`, changed: i };
      } else if (en.k === 'load') {
        const a = evalE(en.e, get);
        let spec = false, fwd = null;
        for (let j = i - 1; j >= 0; j--) {
          const st = s.rob[j];
          if (st.k !== 'store') continue;
          if (st.addr === undefined) { spec = true; continue; }
          if (st.addr === a.v) { fwd = j; break; }
        }
        const m = fwd !== null ? s.rob[fwd].val : readMem(s, a.v);
        const val = { v: m.v, t: m.t || a.t };
        n.rob[i] = Object.assign({}, en, { val, addr: a.v, spec });
        obs.push({ k: 'mem', a: a.v, t: a.t });
        let msg = `executed ROB entry ${i}, instruction ${en.src}: load from address ${a.v}`;
        msg += fwd !== null ? `, value ${m.v} forwarded from the store in ROB entry ${fwd}` : `, value ${m.v} read from memory`;
        if (spec) msg += `. An older store has an unknown address, so the load speculatively bypasses it; the entry is tagged @${en.src} so the value is checked again at commit`;
        info = { rule: spec ? 'Execute-load-bypass' : 'Execute-load', msg, changed: i };
      } else if (en.k === 'store') {
        const a = evalE(en.e, get), v = get(en.r);
        n.rob[i] = Object.assign({}, en, { addr: a.v, at: a.t, val: v });
        obs.push({ k: 'mem', a: a.v, t: a.t });   // the store's address leaks when it executes (its cache line is fetched)
        info = { rule: 'Execute-store', msg: `executed ROB entry ${i}, instruction ${en.src}: address ${a.v} and value ${v.v} are now known (memory is written only at commit)`, changed: i };
      }
    } else if (d === 'c') {
      if (!s.rob.length) throw new Error('cannot commit: ROB empty');
      const en = s.rob[0];
      if (!resolved(en)) throw new Error('cannot commit: oldest ROB entry not executed yet');
      n.rob = s.rob.slice(1);
      const squash = (rule, msg, pc) => {
        n.rob = []; n.pc = pc;
        info = { rule, msg, squashed: s.rob.slice(en.k === 'load' ? 0 : 1) };
      };
      switch (en.k) {
        case 'asg':
          n.rho[en.r] = en.val; n.pc = s.pc + 1;
          info = { rule: 'Commit', msg: `committed instruction ${en.src}: ${en.r} := ${en.val.v}` };
          break;
        case 'load': {
          if (en.spec) {
            const actual = readMem(s, en.addr);
            pcT = actual.t || en.val.t;
            if (actual.v !== en.val.v) {
              squash('Commit-squash', `the speculative load read ${en.val.v}, but mem[${en.addr}] is now ${actual.v}: wrong value, so all in-flight instructions are squashed and execution restarts at instruction ${en.src}`, en.src);
              break;
            }
          }
          n.rho[en.r] = en.val; n.pc = s.pc + 1;
          info = { rule: en.spec ? 'Commit-check' : 'Commit', msg: `committed instruction ${en.src}: ${en.r} := ${en.val.v}` + (en.spec ? ' (the speculatively loaded value was correct)' : '') };
          break;
        }
        case 'store':
          n.mem[en.addr] = en.val; n.pc = s.pc + 1;
          info = { rule: 'Commit-store', msg: `committed instruction ${en.src}: mem[${en.addr}] := ${en.val.v}` };
          break;
        case 'fence':
          n.pc = s.pc + 1;
          info = { rule: 'Commit', msg: `committed instruction ${en.src}; younger instructions may now execute` };
          break;
        case 'pc': {
          if (!en.spec) { n.pc = en.target; info = { rule: 'Commit', msg: `committed instruction ${en.src}: pc := ${en.target}` }; break; }
          const ins = prog[en.src];
          const get = r => readReg(s, r);
          let correct;
          if (ins.op === 'jmp') { const a = evalE(ins.e, get); correct = a.v; pcT = a.t; }
          else { const c = get(ins.r); correct = c.v === 0 ? ins.v : en.src + 1; pcT = c.t; }
          if (correct === en.target) {
            n.pc = en.target;
            info = { rule: 'Commit-check', msg: `the prediction for instruction ${en.src} was correct: pc := ${en.target}` };
          } else {
            squash('Commit-squash', `misprediction: instruction ${en.src} actually goes to ${correct}, not ${en.target}. All in-flight instructions are squashed and pc := ${correct}`, correct);
          }
          break;
        }
      }
    } else throw new Error('unknown directive ' + d);
    if (n.pc !== s.pc) obs.push({ k: 'pc', pc: n.pc, t: pcT });   // the pc is observed when it changes
    return { state: n, obs, info };
  }

  // ----------------------------------------------------------- generic layer

  function halted(sem, s, prog) { return sem === 'inorder' ? inorderHalted(s, prog) : oooHalted(s, prog); }
  function directives(sem, s, prog, cfg) {
    if (sem === 'inorder') return inorderHalted(s, prog) ? [] : ['s'];
    return oooDirectives(s, prog, cfg);
  }
  function step(sem, s, prog, d, cfg) {
    if (sem === 'inorder') { if (d !== 's') throw new Error('in-order directive must be s'); return stepInOrder(s, prog); }
    return stepOoO(s, prog, d, cfg);
  }

  /** Observations visible to the attacker, as a comparable string. */
  function obsVisible(obs, cfg) {
    return obs.filter(o => (o.k === 'mem' && cfg.obsMem) || ((o.k === 'pc' || o.k === 'fetch') && cfg.obsPc));
  }
  function obsKey(obs, cfg) {
    return obsVisible(obs, cfg).map(o => o.k === 'mem' ? '@' + o.a : o.k === 'fetch' ? 'fetch@' + o.a : 'pc=' + o.pc).join(' ');
  }

  /** Replay a directive trace. Stops at the first impossible directive. */
  function replay(sem, prog, s0, cfg, trace) {
    const states = [s0], steps = [];
    let error = null;
    for (const d of trace) {
      try {
        const r = step(sem, states[states.length - 1], prog, d, cfg);
        states.push(r.state);
        steps.push({ d, obs: r.obs, info: r.info });
      } catch (e) { error = e.message; break; }
    }
    return { states, steps, error };
  }

  /**
   * One lock-step move of two runs under directive d. A directive that is possible
   * in only one run counts as a difference the attacker can observe (timing); the
   * other run then stays where it is. Exception: the attacker sees that a run has
   * finished only through the program counter. Without pc observation, a finished
   * run just idles (observing nothing) while the other run continues.
   */
  const IDLE = s => ({ state: s, obs: [], idle: true, info: { rule: 'finished', msg: 'this run has already finished, so nothing happens' } });
  function pairDirectives(sem, a, b, prog, cfg) {
    const da = directives(sem, a, prog, cfg), db = directives(sem, b, prog, cfg);
    return da.concat(db.filter(x => !da.includes(x)));
  }
  function pairStep(sem, prog, cfg, a, b, d) {
    const run = s => directives(sem, s, prog, cfg).includes(d) ? step(sem, s, prog, d, cfg)
      : (!cfg.obsPc && halted(sem, s, prog) ? IDLE(s) : null);
    const ra = run(a), rb = run(b);
    const same = !!(ra && rb) && obsKey(ra.obs, cfg) === obsKey(rb.obs, cfg);
    return { d, a: ra, b: rb, okA: !!ra, okB: !!rb, same };
  }

  /** Run two executions in lock-step, both driven by the same attacker directives (see pairStep). */
  function replayPair(sem, prog, sA, sB, cfg, trace) {
    const A = [sA], B = [sB], steps = [];
    let error = null, firstDiff = -1;
    for (const d of trace) {
      const a = A[A.length - 1], b = B[B.length - 1];
      if (!pairDirectives(sem, a, b, prog, cfg).includes(d)) { error = `directive ${d} is not possible in either run`; break; }
      const st = pairStep(sem, prog, cfg, a, b, d);
      A.push(st.a ? st.a.state : a);
      B.push(st.b ? st.b.state : b);
      if (!st.same && firstDiff < 0) firstDiff = steps.length;
      steps.push(st);
    }
    return { A, B, steps, error, firstDiff };
  }

  function stateKey(s) {
    const r = Object.keys(s.rho).filter(k => s.rho[k].v !== 0).sort().map(k => k + '=' + s.rho[k].v).join(',');
    const m = Object.keys(s.mem).filter(k => s.mem[k].v !== 0).sort().map(k => k + '=' + s.mem[k].v).join(',');
    const rob = s.rob.map(e => [e.k, e.src, e.val ? e.val.v : '', e.addr === undefined ? '' : e.addr, e.spec ? 1 : 0, e.target === undefined ? '' : e.target].join(':')).join(';');
    return s.pc + '|' + r + '|' + m + '|' + rob;
  }

  /**
   * Breadth-first search for a shortest attacker directive sequence after which
   * the observations of the two runs differ. Bounded by depth and node count.
   * complete = true means every reachable pair of states was explored (for this
   * ROB size), so there is no counterexample at all in this configuration.
   */
  function search(sem, prog, sA, sB, cfg, opts) {
    const maxDepth = (opts && opts.maxDepth) || 200;
    const maxNodes = (opts && opts.maxNodes) || 300000;
    const nodes = [{ a: sA, b: sB, parent: -1, d: null, depth: 0 }];
    const seen = new Set([stateKey(sA) + '#' + stateKey(sB)]);
    let head = 0, cut = false;
    const path = (idx, d) => {
      const t = [d];
      for (let k = idx; nodes[k].parent >= 0; k = nodes[k].parent) t.unshift(nodes[k].d);
      return t;
    };
    while (head < nodes.length) {
      const node = nodes[head];
      for (const d of pairDirectives(sem, node.a, node.b, prog, cfg)) {
        const { a: ra, b: rb, same } = pairStep(sem, prog, cfg, node.a, node.b, d);
        if (!same) return { found: true, trace: path(head, d), explored: nodes.length };
        if (node.depth + 1 >= maxDepth) { cut = true; continue; }
        const key = stateKey(ra.state) + '#' + stateKey(rb.state);
        if (seen.has(key)) continue;
        seen.add(key);
        nodes.push({ a: ra.state, b: rb.state, parent: head, d, depth: node.depth + 1 });
        if (nodes.length >= maxNodes) return { found: false, complete: false, explored: nodes.length, limit: 'nodes' };
      }
      head++;
    }
    return { found: false, complete: !cut, explored: nodes.length, limit: cut ? 'depth' : null };
  }

  /**
   * A fixed attacker strategy, used for "Run to end". Out-of-order: fetch while the ROB
   * has room (static prediction: a branch is predicted not taken, a computed jump to
   * fall through), otherwise execute the oldest entry that is ready, otherwise commit.
   * Returns null when the run has finished.
   */
  function autoDirective(sem, s, prog, cfg) {
    if (halted(sem, s, prog)) return null;
    if (sem === 'inorder') return 's';
    const o = oooOptions(s, prog, cfg);
    if (o.fetch.ok) {
      const c = o.fetch.choices;
      return (c.find(x => x.d === 'f' || x.d === 'fN' || x.d === 'f@' + (o.fetch.l + 1)) || c[0]).d;
    }
    const i = o.exec.findIndex(x => x.ok);
    if (i >= 0) return 'e' + i;
    return o.commit.ok ? 'c' : null;
  }

  const API = {
    ZERO, parseProgram, parseInit, parseExpr, initialState, programRegs, exprRegs, precOf,
    evalE, resolved, fetchPc, lookup, execCheck, oooOptions, directives, step, halted,
    obsVisible, obsKey, replay, replayPair, pairStep, search, stateKey, autoDirective,
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  else root.Model = API;
})(this);
