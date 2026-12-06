/* UI for the transient execution playground. Plain DOM, no dependencies. */
(function () {
  'use strict';
  const M = window.Model, EX = window.EXAMPLES;
  const $ = id => document.getElementById(id);
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

  // ------------------------------------------------------------- app state
  const S = { ex: 'ooo', sem: 'ooo', ni: false, prog: '', init: { regs: {}, mem: {}, secrets: [] }, rob: 6, obsPc: true, obsMem: true, r2: {}, trace: [], pos: 0 };
  let P = null;          // parsed program / init
  let R = null;          // replay result
  let searchMsg = null;  // {html, cls}
  let notice = null;

  const cfg = () => ({ robSize: S.rob, obsPc: S.obsPc, obsMem: S.obsMem });
  const sem = () => S.sem;
  const exById = id => EX.find(e => e.id === id);
  const isModified = ex => ex.program !== S.prog || JSON.stringify(initFromText(ex.init)) !== JSON.stringify(S.init);
  // a prepared run of the (unmodified) example, used by "Run to end" when starting from scratch
  const exTrace = ex => ex && ex.traces && ex.traces[S.sem] && !isModified(ex) ? ex.traces[S.sem].split(/\s+/).filter(Boolean) : null;

  // ------------------------------------------------------------ formatting
  const OPS = { '*': '×', '<=': '≤', '>=': '≥', '!=': '≠', '-': '−' };
  const AR = '<span class="arrow">←</span>';
  const kw = k => `<b class="kw">${k}</b>`;
  const ic = (n, cls) => `<i class="fa-solid fa-${n}${cls ? ' ' + cls : ''}" aria-hidden="true"></i>`;
  function regH(r) {
    const m = r.match(/^([A-Za-z_]+?)(\d+)$/);
    return m ? `<i class="reg">${esc(m[1])}<sub>${m[2]}</sub></i>` : `<i class="reg">${esc(r)}</i>`;
  }
  function exprH(e, parentPrec, right) {
    if (e.k === 'num') return `<span class="num">${e.v}</span>`;
    if (e.k === 'reg') return regH(e.r);
    const p = M.precOf(e.op);
    const s = `${exprH(e.a, p, false)} ${esc(OPS[e.op] || e.op)} ${exprH(e.b, p, true)}`;
    return parentPrec !== undefined && (p < parentPrec || (right && p === parentPrec)) ? `(${s})` : s;
  }
  const valH = v => `<span class="num">${v.v}</span>`;
  function entH(en) {
    const tag = en.spec ? `<span class="spectag">@${en.src}</span> : ` : '';
    switch (en.k) {
      case 'asg': return `${regH(en.r)} ${AR} ${en.val ? valH(en.val) : exprH(en.e)}`;
      case 'load': return en.val ? `${tag}${regH(en.r)} ${AR} ${valH(en.val)}` : `${regH(en.r)} ${AR} ${kw('load')}[${exprH(en.e)}]`;
      case 'store': return en.addr !== undefined
        ? `${kw('store')}[<span class="num">${en.addr}</span>] ${AR} ${valH(en.val)}`
        : `${kw('store')}[${exprH(en.e)}] ${AR} ${regH(en.r)}`;
      case 'pc': return `${tag}<i class="reg">pc</i> ${AR} <span class="num">${en.target}</span>`;
      case 'fence': return kw('fence');
    }
  }
  function obsH(obs) {
    // all observations look the same: what the attacker sees, regardless of where it came from
    return M.obsVisible(obs, cfg()).map(o => {
      const [txt, what] = o.k === 'mem' ? [`access @${o.a}`, 'this memory access']
        : o.k === 'fetch' ? [`fetch @${o.a}`, 'this instruction fetch'] : [`pc=${o.pc}`, 'the program counter'];
      return `<span class="tag" title="the attacker observes ${what}">${ic('eye')}${txt}</span>`;
    }).join('');
  }
  // committing a speculative (@) entry also checks its prediction
  const commitLabel = states => states.some(s => s.rob[0] && s.rob[0].spec) ? 'commit ROB entry 0 and check prediction' : 'commit ROB entry 0';
  function dirLabel(d, short) {
    if (d === 's') return 'step';
    if (d === 'f') return 'fetch';
    if (d === 'fT') return short ? 'fetch (taken)' : 'fetch & predict taken';
    if (d === 'fN') return short ? 'fetch (not taken)' : 'fetch & predict not taken';
    if (d.startsWith('f@')) return short ? `fetch (→${d.slice(2)})` : `fetch & predict target ${d.slice(2)}`;
    if (d[0] === 'e') return `execute ${d.slice(1)}`;
    if (d === 'c') return 'commit';
    return d;
  }

  // ------------------------------------------------------- parse & replay
  function parseAll() {
    const p = M.parseProgram(S.prog), i = S.init;
    // fixed order: first appearance in the program (editing a value never moves a register);
    // registers that only appear in the initial state come last
    const regs = M.programRegs(p.prog).filter(r => r !== 'dummy');
    Object.keys(i.regs).forEach(r => regs.includes(r) || regs.push(r));
    P = { prog: p.prog, perr: p.errors, init: i, regs, ok: !p.errors.length && p.prog.length > 0 };
  }
  const secretVal = k => P.init.mem[k.slice(2)] || 0;   // secrets are memory cells, keyed 'm:<addr>'
  const initFromText = text => { const i = M.parseInit(text); return { regs: i.regs, mem: i.mem, secrets: i.secrets }; };

  // ---- editing the initial state (only in sigma_0)
  function setInitValue(key, v, run) {
    if (run === 2) S.r2[key] = v;
    else if (key[0] === 'r') S.init.regs[key.slice(2)] = v;
    else S.init.mem[key.slice(2)] = v;
  }
  function toggleSecret(key) {
    const sec = S.init.secrets, i = sec.indexOf(key);
    if (i >= 0) { sec.splice(i, 1); delete S.r2[key]; }
    else sec.push(key);
  }
  function removeMem(a) { const k = 'm:' + a; delete S.init.mem[a]; S.init.secrets = S.init.secrets.filter(x => x !== k); delete S.r2[k]; }
  const altVal = k => (k in S.r2 ? S.r2[k] : (secretVal(k) !== 0 ? 0 : 1));
  function run2() { const o = {}; P.init.secrets.forEach(k => { o[k] = altVal(k); }); return o; }

  function replayAll() {
    if (!P.ok) { R = null; return; }
    const s0 = M.initialState(P.init);
    if (S.ni) {
      const r = M.replayPair(sem(), P.prog, s0, M.initialState(P.init, run2()), cfg(), S.trace);
      R = { ni: true, A: r.A, B: r.B, steps: r.steps, error: r.error, firstDiff: r.firstDiff };
    } else {
      const r = M.replay(sem(), P.prog, s0, cfg(), S.trace);
      R = { ni: false, A: r.states, steps: r.steps, error: r.error };
    }
    if (R.error) {
      notice = `The rest of the trace was dropped: ${R.error}.`;
      S.trace = S.trace.slice(0, R.steps.length);
    }
    S.pos = Math.max(0, Math.min(S.pos, R.steps.length));
  }

  // the program and initial state can only be edited before execution has started
  const initEditable = () => S.trace.length === 0;
  function stateTitle(k, what, run) {
    const t = `${k === 0 ? 'Initial ' + what.toLowerCase() : what}`;
    if (k !== 0) return t;
    return t + editHint(run === 2 ? `(only the secret ${ic('lock')} values are editable)` : '(editable)');
  }
  const editHint = (hint = '(editable)') => initEditable() ? ` <span class="edit-hint">${hint}</span>` : '';
  // in a two-run trace, a directive can be impossible in one run: usually because that run has already finished
  const finishedBefore = (run, j) => M.halted(sem(), (run === 0 ? R.A : R.B)[j], P.prog);
  // tag for a run in which the step's directive was not possible (s: that run's state, unchanged by the step)
  const finishedTag = `<span class="tag muted-tag">${ic('flag-checkered')}finished</span>`;
  const noStepTag = s => M.halted(sem(), s, P.prog) ? finishedTag : `<span class="tag leak">${ic('ban')}directive not possible</span>`;
  // tags for one run's step: what it observes, or why it did not move
  const runTags = (ok, r, s) => !ok ? noStepTag(s) : r.idle ? finishedTag : obsH(r.obs);
  const statesAt = k => (R.ni ? [R.A[k], R.B[k]] : [R.A[k]]);

  // ----------------------------------------------------------------- actions
  function update() { replayAll(); render(); }
  // non-interference needs two runs that really differ: at least one secret with a different value in run 2
  const niReady = () => !S.ni || P.init.secrets.some(k => altVal(k) !== secretVal(k));
  const NI_NOT_READY = () => `${ic('triangle-exclamation')} The two runs are identical, so there is nothing to compare. Mark a memory cell as secret (${ic('lock')} in run 1) and give it a different value in run 2.`;
  function act(d) {
    if (!niReady()) return;
    if (S.trace[S.pos] === d) S.pos++;
    else { S.trace = S.trace.slice(0, S.pos).concat([d]); S.pos = S.trace.length; searchMsg = null; }
    notice = null;
    update();
  }
  function goto(k) { S.pos = k; notice = null; update(); }
  function resetTrace() { S.trace = []; S.pos = 0; searchMsg = null; notice = null; }
  function setSem(x) {
    if (S.sem === x) return;
    S.sem = x;          // the program stays; only the trace depends on the semantics
    resetTrace();
    update();
  }
  function setNi(on) { S.ni = on; resetTrace(); update(); }   // switching between one and two runs always starts over
  // continue the trace from the current step with a fixed attacker strategy (see M.autoDirective)
  const RUN_LIMIT = 2000;
  function runToEnd() {
    const prepared = S.trace.length === 0 ? exTrace(exById(S.ex)) : null;
    S.trace = prepared || S.trace.slice(0, S.pos);
    if (prepared) { S.pos = S.trace.length; replayAll(); if (R.error) S.trace = S.trace.slice(0, S.pos = 0); }
    let [a, b] = statesAt(S.pos), k = 0;
    for (; k < RUN_LIMIT; k++) {
      const d = M.autoDirective(sem(), a, P.prog, cfg()) || (b && M.autoDirective(sem(), b, P.prog, cfg()));
      if (!d) break;
      S.trace.push(d);
      if (b) { const st = M.pairStep(sem(), P.prog, cfg(), a, b, d); a = st.a ? st.a.state : a; b = st.b ? st.b.state : b; }
      else a = M.step(sem(), a, P.prog, d, cfg()).state;
    }
    S.pos = S.trace.length;
    notice = k === RUN_LIMIT ? `Stopped after ${RUN_LIMIT} steps: the program may not terminate.` : null;
    update();
  }
  function loadExample(id) {
    const ex = exById(id) || EX[0];
    Object.assign(S, { ex: ex.id, prog: ex.program, init: initFromText(ex.init), ni: !!ex.ni, r2: Object.assign({}, ex.run2 || {}), rob: 6 });
    if (!ex.sems.includes(S.sem)) S.sem = ex.sems[0];
    resetTrace();
    $('prog').value = S.prog;
    parseAll(); update();
  }
  function runSearch() {
    if (!niReady()) return;
    searchMsg = { html: 'Searching…', cls: '' };
    render();
    setTimeout(() => {
      const t0 = performance.now();
      const res = M.search(sem(), P.prog, M.initialState(P.init), M.initialState(P.init, run2()), cfg(), { maxNodes: 300000 });
      const ms = Math.round(performance.now() - t0);
      if (res.found) {
        S.trace = res.trace; S.pos = res.trace.length; notice = null;
        searchMsg = { cls: 'bad', found: true, html: `${ic('user-secret')} <b>The search found a shortest attack</b> of ${res.trace.length} directive${res.trace.length > 1 ? 's' : ''} (${res.explored} state pairs explored, ${ms} ms). It is loaded in the trace below; step through it with the step buttons.` };
      } else if (res.complete) {
        searchMsg = { cls: 'good', html: `${ic('shield-halved')} <b>No counterexample for these two initial states.</b> All ${res.explored} reachable pairs of states were explored (${sem() === 'ooo' ? 'ROB size ' + S.rob + ', ' : ''}${ms} ms): whatever the attacker does, the observations of both runs are identical. This is not a proof of non-interference: other initial states${sem() === 'ooo' ? ' or a larger ROB' : ''} may still leak.` };
      } else {
        searchMsg = { cls: '', html: `No counterexample within the search bound (${res.explored} state pairs explored, ${ms} ms). This is <i>not</i> a proof.` };
      }
      update();
    }, 30);
  }

  // ----------------------------------------------------------------- render
  function render() {
    renderTop();
    renderAbout();
    renderControls();
    renderView();
    renderStepInfo();
    renderNI();
    renderFilm();
    writeHash();
  }

  function renderTop() {
    document.querySelectorAll('#tabs button').forEach(b => b.classList.toggle('active', b.dataset.sem === S.sem));
    $('niToggle').checked = S.ni;
    renderExampleList();
    $('obsPc').checked = S.obsPc; $('obsMem').checked = S.obsMem;
    // gutter: code addresses, plus where execution currently is
    const lines = S.prog.split('\n');
    const addr = {}; P.prog.forEach((ins, a) => { addr[ins.line] = a; });
    const errL = {}; P.perr.forEach(e => { errL[e.line] = e.msg; });
    const ooo = sem() === 'ooo';
    const cur = R ? statesAt(S.pos) : [];
    const pcs = cur.map(s => s.pc), fps = ooo ? cur.map(s => M.fetchPc(s)) : [];
    const inflight = new Set(); if (ooo) cur.forEach(s => s.rob.forEach(e => inflight.add(e.src)));
    const runs = (list, a) => list.map((p, i) => (p === a ? i + 1 : 0)).filter(Boolean);
    const pcLines = new Set();
    $('gutter').innerHTML = lines.map((_, ln) => {
      if (ln in errL) return `<div class="gerr" title="${esc(errL[ln])}">!</div>`;
      if (!(ln in addr)) return '<div></div>';
      const a = addr[ln], cls = [], tip = [];
      const rp = runs(pcs, a), rf = runs(fps, a);
      if (rp.length) { cls.push('gpc'); pcLines.add(ln); tip.push('architectural pc' + (R.ni ? ' (run ' + rp.join(', ') + ')' : '')); }
      if (rf.length) { cls.push('gfetch'); tip.push('next fetch' + (R.ni ? ' (run ' + rf.join(', ') + ')' : '')); }
      if (inflight.has(a)) { cls.push('ginfl'); tip.push('in the reorder buffer'); }
      return `<div class="${cls.join(' ')}"${tip.length ? ` title="${tip.join('; ')}"` : ''}>${a}</div>`;
    }).join('');
    $('progErr').innerHTML = P.perr.map(e => `<div>line ${e.line + 1}: ${esc(e.msg)}</div>`).join('') + (!P.prog.length && !P.perr.length ? '<div>The program is empty.</div>' : '');
    $('progHL').innerHTML = hlProgram(S.prog, new Set(P.perr.map(e => e.line)), pcLines);
    $('prog').readOnly = !initEditable();
    $('progCard').classList.toggle('locked', !initEditable());
    $('progTitle').innerHTML = 'Program' + editHint();
    autosize($('prog'));
    syncScroll('prog');
  }
  // ------------------------------------------------- syntax highlighting
  const KW = new Set(['load', 'store', 'jmp', 'beqz', 'fence', 'hlt', 'leak']);
  const span = (c, t) => `<span class="${c}">${esc(t)}</span>`;
  function hlLine(code, tok) {
    // tok(match) -> html for each token; text between tokens is escaped
    const re = /(<-|←|:=)|([A-Za-z_][A-Za-z0-9_']*)|(\d+)|(<=|>=|==|!=|[-+*×%&|^<>=!≤≥≠()\[\],])/g;
    let out = '', last = 0, m;
    while ((m = re.exec(code))) { out += esc(code.slice(last, m.index)) + tok(m); last = re.lastIndex; }
    return out + esc(code.slice(last));
  }
  function splitComment(line) { const i = line.search(/[;#]/); return i < 0 ? [line, ''] : [line.slice(0, i), line.slice(i)]; }
  function hlProgram(text, errLines, pcLines) {
    return text.split('\n').map((line, ln) => {
      let [code, cm] = splitComment(line);
      let pre = '';
      const lm = code.match(/^(\s*\d+\s*:)/);
      if (lm) { pre = span('l', lm[1]); code = code.slice(lm[1].length); }
      let h = pre + hlLine(code, m => m[1] ? span('a', m[1]) : m[2] ? (KW.has(m[2]) ? span('k', m[2]) : m[2] === 'pc' ? span('pc', m[2]) : span('r', m[2]))
        : m[3] ? span('n', m[3]) : span('o', m[4]));
      if (errLines.has(ln)) h = `<span class="err">${h || ' '}</span>`;
      h += cm ? span('c', cm) : '';
      return `<span class="ln${pcLines.has(ln) ? ' lpc' : ''}">${h || ' '}</span>`;
    }).join('');
  }
  function syncScroll(id) { $(id + 'HL').scrollLeft = $(id).scrollLeft; }

  function autosize(ta) { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + (ta.scrollWidth > ta.clientWidth ? 16 : 2) + 'px'; }

  // the example list only offers examples that make sense for the chosen semantics
  function renderExampleList() {
    const list = EX.filter(e => e.sems.includes(S.sem));
    const cur = exById(S.ex);
    let h = '';
    if (!list.includes(cur)) h += `<option value="" selected disabled>${cur ? esc(cur.title) + ' (loaded)' : 'Choose an example…'}</option>`;
    h += list.map(e => `<option value="${e.id}"${e === cur ? ' selected' : ''}>${esc(e.title)}</option>`).join('');
    $('example').innerHTML = h;
  }

  function renderAbout() {
    const ex = exById(S.ex);
    if (!ex) { $('about').innerHTML = ''; return; }
    $('about').innerHTML = `<div class="about-head"><h2>${esc(ex.title)}${isModified(ex) ? ' <span class="muted">(modified)</span>' : ''}</h2>` +
      `</div><p>${ex.desc}</p>`;
  }

  function renderControls() {
    const el = $('controls');
    if (!R) { el.innerHTML = '<p class="errors">Fix the errors in the program first.</p>'; return; }
    const n = R.steps.length, k = S.pos;
    let h = `<div class="navrow"><div class="nav">
      <button class="icon" data-nav="first" ${k === 0 ? 'disabled' : ''} title="initial state">${ic('backward-fast')}</button>
      <button class="icon" data-nav="back" ${k === 0 ? 'disabled' : ''} title="step back (←)">${ic('backward-step')}</button>
      <span class="stepno">step <b>${k}</b> / ${n}</span>
      <button class="icon" data-nav="fwd" ${k >= n ? 'disabled' : ''} title="redo the next recorded step (→)">${ic('forward-step')}</button>
      <button class="icon" data-nav="last" ${k >= n ? 'disabled' : ''} title="last recorded step">${ic('forward-fast')}</button>
      <button class="ghost" data-nav="reset" ${n === 0 ? 'disabled' : ''} title="back to the initial state, discarding the trace">${ic('rotate-left')} Reset</button></div>`;
    h += `</div><div class="dirs"><span class="dirs-label">${ic('user-secret')} Attacker:</span>`;
    const cur = statesAt(k);
    if (!niReady()) { el.innerHTML = h + `<span class="warn">${NI_NOT_READY()}</span></div>`; return; }
    if (sem() === 'inorder') {
      const live = cur.some(s => !M.halted('inorder', s, P.prog));
      h += live ? `<button class="primary" data-d="s">${ic('forward-step')} Step</button><button data-nav="end">${ic('forward-fast')} Run to end</button>` : '<span class="muted">The program has terminated.</span>';
      h += '<span class="muted small">(with sequential execution, the only choice is to take the next step)</span>';
    } else {
      const opts = cur.map(s => M.oooOptions(s, P.prog, cfg()));
      const fo = (opts.find(o => o.fetch.ok) || opts[0]).fetch;
      // all three moves live here, in the order fetch, execute, commit; one bar drives both runs
      const fname = fo.ins ? `fetch instruction ${fo.l}` : 'fetch';
      const fx = fo.ins ? ` data-fetch="${fo.l}"` : '';
      h += '<span class="group">';
      if (!fo.ok) h += `<button disabled${fx}>${ic('download')} ${fname}</button><span class="muted small">${esc(fo.reason)}</span>`;
      else if (fo.choices.length === 1) h += `<button class="primary" data-d="f"${fx}>${ic('download')} ${fname}</button>`;
      else if (fo.choices.length > 2)
        h += `<button class="primary" id="fetchJmp"${fx}>${ic('download')} ${fname} and predict</button><select id="jmpTarget" title="predicted jump target">${fo.choices.map(c => `<option value="${c.d}">pc ← ${c.target}</option>`).join('')}</select>`;
      else h += fo.choices.map(c => `<button class="primary" data-d="${c.d}"${fx}>${ic('download')} ${fname} and ${esc(c.label)}</button>`).join('');
      h += '</span><span class="group">';
      const ready = [...new Set(opts.flatMap(o => o.exec.map((x, i) => x.ok ? i : -1)).filter(i => i >= 0))].sort((x, y) => x - y);
      h += ready.length ? ready.map(i => `<button class="primary" data-d="e${i}" data-entry="${i}">${ic('gear')} execute ROB entry ${i}</button>`).join('')
        : `<button disabled>${ic('gear')} execute</button><span class="muted small">no ROB entry is ready</span>`;
      h += '</span><span class="group">';
      h += opts.some(o => o.commit.ok)
        ? `<button class="primary" data-d="c" data-entry="0">${ic('check')} ${commitLabel(cur)}</button>`
        : `<button disabled>${ic('check')} commit</button><span class="muted small">${esc(opts[0].commit.reason)}</span>`;
      h += `</span><button data-nav="end"${cur.every(s => M.halted('ooo', s, P.prog)) ? ' disabled' : ''} title="${S.trace.length === 0 && exTrace(exById(S.ex)) ? 'replay the prepared example run, then continue' : 'continue'} with a fixed strategy: fetch while the ROB has room (predicting not taken), else execute the oldest ready entry, else commit">${ic('forward-fast')} Run to end</button>`;
    }
    h += '</div>';
    if (notice) h += `<p class="notice">${esc(notice)}</p>`;
    el.innerHTML = h;
  }

  function memAddrs(k) {
    const set = new Set(Object.keys(P.init.mem).map(Number));
    for (const s of statesAt(k)) Object.keys(s.mem).forEach(a => set.add(Number(a)));
    for (let j = 0; j < k; j++) {
      const st = R.steps[j];
      const obs = R.ni ? [].concat(st.a ? st.a.obs : [], st.b ? st.b.obs : []) : st.obs;
      obs.forEach(o => { if (o.k === 'mem') set.add(o.a); });
    }
    return [...set].sort((x, y) => x - y);
  }

  // in sigma_0 a value is an input field; run 2 may only change secrets
  function editCell(key, v, run, opts) {
    const secret = P.init.secrets.includes(key);
    let h = run === 2 && !secret
      ? `<td class="editcell" title="not secret, so always equal to run 1"><div class="wrap"><span class="cell-ro">${valH(v)}</span>`
      : `<td class="editcell"><div class="wrap"><input class="cell" type="text" inputmode="numeric" data-edit="${key}" data-run="${run}" value="${v.v}" aria-label="initial value">`;
    if (key[0] === 'm') h += `<button class="lock${secret ? ' on' : ''}" data-secret="${key}" title="${secret ? 'secret (click to make public)' : 'public (click to mark secret)'}">${ic(secret ? 'lock' : 'lock-open')}</button>`;
    if (run === 1 && opts && opts.del) h += `<button class="del" data-delmem="${key.slice(2)}" title="remove this memory cell">${ic('xmark')}</button>`;
    return h + '</div></td>';
  }

  function machineHtml(s, prev, step, run) {
    const ooo = sem() === 'ooo';
    const info = step && step.info;
    const edit = S.pos === 0 && initEditable();
    let h = '<table class="regs">';
    h += `<tr class="pcrow${prev && prev.pc !== s.pc ? ' changed' : ''}"><th><i>pc</i></th><td class="num">${s.pc}</td></tr>`;
    for (const r of P.regs) {
      const v = s.rho[r] || M.ZERO, pv = prev && (prev.rho[r] || M.ZERO);
      const cls = [pv && pv.v !== v.v ? 'changed' : '', edit ? 'editrow' : ''].join(' ');
      h += `<tr class="${cls}"><th>${regH(r)}</th>${edit ? editCell('r:' + r, v, run + 1) : `<td>${valH(v)}</td>`}</tr>`;
    }
    h += '</table>';
    let rob = '';
    if (ooo) {
      let h = '';
      const o = M.oooOptions(s, P.prog, cfg());
      const firstSpec = s.rob.findIndex(e => e.spec);
      const size = run === 0 && initEditable() ? `<input class="robsize" type="number" min="1" max="16" value="${S.rob}" data-robsize title="size of the reorder buffer">` : S.rob;
      h += `<div class="rob"><div class="rob-head">${ic('layer-group')} reorder buffer <span class="muted">${s.rob.length} / ${size}</span></div><table>`;
      if (!s.rob.length) h += '<tr><td class="muted empty-rob" colspan="3">empty</td></tr>';
      s.rob.forEach((en, i) => {
        const cls = [];
        if (info && info.changed === i) cls.push('changed');
        if (firstSpec >= 0 && i > firstSpec) cls.push('specpath');
        if (en.spec) cls.push('specentry');
        // status only: the moves themselves are in the attacker bar
        const c = o.exec[i];
        const status = c.ok ? '<span class="ready">ready to execute</span>' : c.reason ? `<span class="why">${esc(c.reason)}</span>` : '';
        h += `<tr class="${cls.join(' ')}" data-row="${i}"><td class="idx">${i}</td><td class="math">${entH(en)}</td><td class="act">${status}</td></tr>`;
      });
      h += '</table>';
      if (info && info.squashed && info.squashed.length) {
        h += `<div class="squashed"><div class="muted small">${ic('trash-can')} squashed:</div>` + info.squashed.map(en =>
          `<div><span class="math strike">${entH(en)}</span>${` <span class="transient">${ic('ghost')} ${M.resolved(en) ? 'executed' : 'fetched'} transiently</span>`}</div>`).join('') + '</div>';
      }
      h += '</div>';
      rob = h;
    }
    return { regs: h, rob };
  }

  function memHtml(s, prev, k, lastObs, run) {
    const addrs = memAddrs(k);
    const edit = k === 0 && initEditable();
    const sec = new Set(P.init.secrets.filter(x => x[0] === 'm').map(x => Number(x.slice(2))));
    const touched = new Set(lastObs.filter(o => o.k === 'mem').map(o => o.a));
    let h = '<table class="mem">';
    addrs.forEach((a, i) => {
      if (i > 0 && a - addrs[i - 1] > 1) h += '<tr class="gap"><td>⋮</td><td></td></tr>';
      const v = s.mem[a] || M.ZERO, pv = prev && (prev.mem[a] || M.ZERO);
      const cls = [sec.has(a) ? 'secret' : '', pv && pv.v !== v.v ? 'changed' : '', touched.has(a) ? 'touched' : ''].join(' ');
      h += `<tr class="${cls}${edit ? ' editrow' : ''}"><th>${a}</th>${edit ? editCell('m:' + a, v, run + 1, { del: true })
        : `<td><div class="wrap">${valH(v)}${sec.has(a) ? ic('lock', 'sec-ic') : ''}</div></td>`}</tr>`;
    });
    if (edit && run === 0) h += '<tr><td colspan="2"><input class="addmem" type="text" inputmode="numeric" data-addmem placeholder="+ add memory address"></td></tr>';
    else if (!addrs.length) h += '<tr><td class="muted">all 0</td></tr>';
    return h + '</table>';
  }

  function renderView() {
    const el = $('view');
    $('viewgrid').className = `viewgrid ${S.ni ? 'ni' : ''} ${sem()}`;
    if (!R) { el.innerHTML = ''; return; }
    const k = S.pos;
    const st = k > 0 ? R.steps[k - 1] : null;
    let h = '';
    if (!R.ni) {
      const s = R.A[k], prev = k > 0 ? R.A[k - 1] : null;
      h += `<div class="card machine"><div class="card-head"><h2>${ic('microchip')}${stateTitle(k, 'State')} <span class="sig">σ<sub>${k}</sub></span></h2><div class="tags">${st ? obsH(st.obs) : ''}</div></div>${(m => m.regs + m.rob)(machineHtml(s, prev, st, 0))}</div>`;
      h += `<div class="card memory"><h2>${ic('memory')}${stateTitle(k, 'Memory')}</h2>${memHtml(s, prev, k, st ? st.obs : [], 0)}</div>`;
    } else {
      ['A', 'B'].forEach((X, i) => {
        const s = R[X][k], prev = k > 0 ? R[X][k - 1] : null;
        const sub = st ? (i === 0 ? st.a : st.b) : null;
        const ok = !st || (i === 0 ? st.okA : st.okB);
        const tags = st ? runTags(ok, sub, s) : '';
        h += `<div class="card machine run${i + 1}${st && !st.same ? ' diff' : ''}"><div class="card-head"><h2>${ic('microchip')}Run ${i + 1}: ${stateTitle(k, 'State', i + 1)} <span class="muted sig">σ<sub>${k}</sub></span></h2><div class="tags">${tags}</div></div>` +
          (m => `<div class="runbody"><div>${m.regs}</div><div class="memwrap">${memHtml(s, prev, k, sub ? sub.obs : [], i)}</div></div>${m.rob}</div>`)(machineHtml(s, prev, sub, i));
      });
    }
    el.innerHTML = h;
  }

  function renderStepInfo() {
    const el = $('stepinfo');
    if (!R) { el.innerHTML = ''; return; }
    const k = S.pos;
    const cur = statesAt(k);
    const done = cur.every(s => M.halted(sem(), s, P.prog));
    if (k === 0) {
      el.innerHTML = `<p><b>Initial state.</b> ${initEditable() ? `Click a register or memory value to edit it; ${ic('lock')} marks a secret${R.ni ? ' (run 2 may only differ in the secrets)' : ''}. ` : ''}${sem() === 'ooo'
        ? 'You are the attacker: choose the processor\'s next move (fetch, execute, or commit). The model only allows moves that respect the rules.'
        : ''}</p>`;
      return;
    }
    const st = R.steps[k - 1];
    // in-order: also say which instruction was executed (at the pc of the previous state)
    const what = prev => sem() === 'inorder' && P.prog[prev.pc] ? `instruction ${prev.pc}: ` : '';
    // every 'instruction N' in a message is followed by its source code
    const srcOf = a => S.prog.split('\n')[P.prog[a].line].replace(/[;#].*$/, '').replace(/^\s*\d+\s*:/, '').trim();
    const withCode = html => html.replace(/instruction (\d+)/g, (m, a) => P.prog[a] ? `${m} <code class="ins">${esc(srcOf(+a))}</code>` : m);
    const one = (r, prev, label = '', run = 0) => r && r.idle
      ? `<div class="info">${label}<span class="rule done">finished</span> this run has already finished, so nothing happens.</div>`
      : r
      ? `<div class="info">${label}<span class="rule">${esc(r.info.rule)}</span> ${withCode(esc(what(prev) + r.info.msg))}. ` +
        (obsH(r.obs) ? `<span class="observed">The attacker observes: ${obsH(r.obs)}</span>` : '') + '</div>'
      : finishedBefore(run, k - 1)
        ? `<div class="info">${label}<span class="rule done">finished</span> this run has already finished, while the other run is still going: the attacker sees this through the program counter.</div>`
        : `<div class="info">${label}<span class="rule bad">directive not possible</span> in this run, but it is in the other run.</div>`;
    let h = `<p class="stephead"><span class="steplabel">What happened in step ${k}</span>` +
      (sem() === 'ooo' ? `: the attacker chose <b>${esc(dirLabel(st.d))}</b>` : '') + '</p>';
    if (!R.ni) h += one(st, R.A[k - 1]);
    else h += one(st.a, R.A[k - 1], '<b>Run 1</b> ', 0) + one(st.b, R.B[k - 1], '<b>Run 2</b> ', 1);
    if (done) h += '<p class="muted">Execution has finished.</p>';
    el.innerHTML = h;
  }

  function renderNI() {
    const el = $('ni');
    if (!R || !R.ni) { el.style.display = 'none'; return; }
    el.style.display = '';
    const k = S.pos;
    const diffAt = R.firstDiff >= 0 && R.firstDiff < k ? R.firstDiff : -1;
    let verdict;
    if (!niReady()) verdict = `<div class="verdict warn">${NI_NOT_READY()}</div>`;
    else if (diffAt >= 0) {
      const st = R.steps[diffAt];
      const found = searchMsg && searchMsg.found ? ` The search found this shortest attack (${R.steps.length} directive${R.steps.length > 1 ? 's' : ''}).` : '';
      let what;
      if (st.okA && st.okB) {
        const o = r => M.obsKey(r.obs, cfg()) || 'nothing';
        what = `After step ${diffAt + 1}${sem() === 'ooo' ? ` (${esc(dirLabel(st.d))})` : ''}, the attacker observes <code>${esc(o(st.a))}</code> in run 1
          but <code>${esc(o(st.b))}</code> in run 2.`;
      } else {
        const no = st.okA ? 1 : 0, yes = 1 - no;
        what = finishedBefore(no, diffAt)
          ? `After ${diffAt} step${diffAt === 1 ? '' : 's'}, run ${no + 1} has finished but run ${yes + 1} has not, and the attacker sees this through the program counter.`
          : `In step ${diffAt + 1}, <b>${esc(dirLabel(st.d))}</b> is possible in run ${yes + 1} but not in run ${no + 1}, so the attacker can tell them apart by timing.`;
      }
      verdict = `<div class="verdict bad">${ic('triangle-exclamation')} <b>Non-interference is broken.</b> ${what} The runs differ only in secrets, so this leaks information about them.${found}</div>`;
    } else if (searchMsg) verdict = `<div class="verdict ${searchMsg.cls}">${searchMsg.html}</div>`;
    else if (k > 0) verdict = '<div class="verdict">So far the attacker sees exactly the same observations in both runs.</div>';
    else verdict = '<div class="verdict">Drive both runs with the same attacker directives, or let the search find a counterexample.</div>';
    let h = `<div class="ni-head"><h2>${ic('scale-balanced')}Non-interference</h2><button class="primary" id="search"${niReady() ? '' : ' disabled'}>${ic('magnifying-glass')} Search for a counterexample</button></div>${verdict}`;
    if (R.steps.length) {
      h += '<table class="obs-table"><tr><th>step</th><th>directive</th><th>run 1 observes</th><th>run 2 observes</th></tr>';
      R.steps.forEach((st, j) => {
        const c = (ok, r, run) => runTags(ok, r, (run === 0 ? R.A : R.B)[j + 1]) || '<span class="muted">nothing</span>';
        h += `<tr data-k="${j + 1}" class="${st.same ? '' : 'diff'}${j + 1 === k ? ' current' : ''}${j + 1 > k ? ' future' : ''}"><td>${j + 1}</td><td>${esc(dirLabel(st.d, true))}</td><td>${c(st.okA, st.a, 0)}</td><td>${c(st.okB, st.b, 1)}</td></tr>`;
      });
      h += '</table>';
    }
    el.innerHTML = h;
  }

  function miniHtml(s, step, run) {
    const ooo = sem() === 'ooo';
    const obs = step ? (R.ni ? (run === 0 ? (step.okA ? step.a.obs : null) : (step.okB ? step.b.obs : null)) : step.obs) : [];
    const sub = step && R.ni ? (run === 0 ? step.a : step.b) : null;
    let h = `<div class="mtags">${obs === null ? noStepTag(s) : sub && sub.idle ? finishedTag : obsH(obs)}</div><table class="mregs">`;
    h += `<tr class="pcrow"><th><i>pc</i></th><td>${s.pc}</td></tr>`;
    P.regs.forEach(r => { h += `<tr><th>${regH(r)}</th><td>${valH(s.rho[r] || M.ZERO)}</td></tr>`; });
    h += '</table>';
    if (ooo) h += `<div class="mrob">${s.rob.length ? s.rob.map(en => `<div class="math">${entH(en)}</div>`).join('') : '&nbsp;'}</div>`;
    return h;
  }

  function renderFilm() {
    const el = $('film');
    if (!R) { el.innerHTML = ''; return; }
    let h = '';
    for (let k = 0; k <= R.steps.length; k++) {
      const st = k > 0 ? R.steps[k - 1] : null;
      if (st) h += `<div class="farrow${R.ni && !st.same ? ' diff' : ''}"><span>${esc(dirLabel(st.d, true))}</span>→</div>`;
      const cls = `fstate${k === S.pos ? ' current' : ''}${k > S.pos ? ' future' : ''}`;
      h += `<div class="${cls}" data-k="${k}"><div class="fhead">σ<sub>${k}</sub></div>`;
      if (R.ni) h += `<div class="mini">${miniHtml(R.A[k], st, 0)}</div><div class="mini run2">${miniHtml(R.B[k], st, 1)}</div>`;
      else h += `<div class="mini">${miniHtml(R.A[k], st, 0)}</div>`;
      h += '</div>';
    }
    el.innerHTML = h;
    // give every state's tags and ROB the same height (per run), so the states line up
    const equalize = sel => {
      const boxes = [...el.querySelectorAll(sel)];
      const tallest = Math.max(0, ...boxes.map(b => b.offsetHeight));
      boxes.forEach(b => { b.style.boxSizing = 'border-box'; b.style.height = tallest + 'px'; });
    };
    ['.mtags', '.mini:not(.run2) .mrob', '.mini.run2 .mrob'].forEach(equalize);
    const c = el.querySelector('.fstate.current');
    if (c) el.scrollLeft = Math.max(0, c.offsetLeft - el.clientWidth / 2 + c.offsetWidth / 2);
  }

  // -------------------------------------------------------------- URL hash
  function b64e(str) {
    const bytes = new TextEncoder().encode(str);
    let bin = ''; bytes.forEach(b => { bin += String.fromCharCode(b); });
    return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  }
  function b64d(s) {
    const bin = atob(s.replace(/-/g, '+').replace(/_/g, '/'));
    return new TextDecoder().decode(Uint8Array.from(bin, c => c.charCodeAt(0)));
  }
  function writeHash() {
    const o = { ex: S.ex, s: S.sem, ni: +S.ni, p: S.prog, i: S.init, rob: S.rob, op: +S.obsPc, om: +S.obsMem, r2: S.r2, t: S.trace.join(' '), k: S.pos };
    history.replaceState(null, '', '#' + b64e(JSON.stringify(o)));
  }
  function readHash() {
    if (location.hash.length < 2) return false;
    try {
      const o = JSON.parse(b64d(location.hash.slice(1)));
      Object.assign(S, {
        ex: o.ex || 'scratch', sem: o.s === 'inorder' ? 'inorder' : 'ooo', ni: !!o.ni,
        prog: String(o.p || ''), init: typeof o.i === 'string' ? initFromText(o.i) : { regs: (o.i && o.i.regs) || {}, mem: (o.i && o.i.mem) || {}, secrets: ((o.i && o.i.secrets) || []).filter(k => /^m:-?\d+$/.test(k)) }, rob: Math.min(16, Math.max(1, o.rob | 0 || 6)), obsPc: !!o.op, obsMem: !!o.om,
        r2: o.r2 || {}, trace: String(o.t || '').split(/\s+/).filter(Boolean), pos: o.k | 0,
      });
      return true;
    } catch (e) { return false; }
  }

  // ---------------------------------------------------------------- events
  function init() {
    if (readHash()) { $('prog').value = S.prog; parseAll(); update(); }
    else loadExample('ooo');

    $('example').addEventListener('change', e => loadExample(e.target.value));
    $('tabs').addEventListener('click', e => { const b = e.target.closest('button[data-sem]'); if (b) setSem(b.dataset.sem); });
    $('niToggle').addEventListener('change', e => setNi(e.target.checked));
    $('prog').addEventListener('input', e => { S.prog = e.target.value; resetTrace(); parseAll(); update(); });
    $('prog').addEventListener('scroll', () => syncScroll('prog'));
    // inline edits of the initial state; re-render on change and keep the focus where the user tabbed to
    $('view').addEventListener('change', e => {
      const t = e.target, next = document.activeElement && document.activeElement !== t && document.activeElement.dataset ? document.activeElement : null;
      const nextSel = next && next.dataset.edit ? `[data-edit="${next.dataset.edit}"][data-run="${next.dataset.run}"]` : next && next.dataset.addmem !== undefined ? '[data-addmem]' : null;
      const v = parseInt(String(t.value).trim(), 10);
      if (t.dataset.edit) { if (!isNaN(v)) setInitValue(t.dataset.edit, v, +t.dataset.run); }
      else if (t.dataset.addmem !== undefined) { if (!isNaN(v) && !(v in S.init.mem)) S.init.mem[v] = 0; }
      else if (t.dataset.robsize !== undefined && initEditable()) { S.rob = Math.min(16, Math.max(1, v || 6)); }
      else return;
      searchMsg = null; parseAll(); update();
      if (nextSel) { const n = $('view').querySelector(nextSel); if (n) n.focus(); }
    });
    $('view').addEventListener('keydown', e => { if (e.key === 'Enter' && e.target.matches('input')) e.target.blur(); });
    $('obsPc').addEventListener('change', e => { S.obsPc = e.target.checked; searchMsg = null; update(); });
    $('obsMem').addEventListener('change', e => { S.obsMem = e.target.checked; searchMsg = null; update(); });
    $('share').addEventListener('click', () => {
      writeHash();
      const done = () => { $('share').innerHTML = `${ic('check')} Link copied`; setTimeout(() => { $('share').innerHTML = `${ic('link')} Copy shareable link`; }, 1500); };
      if (navigator.clipboard) navigator.clipboard.writeText(location.href).then(done, () => prompt('Copy this link:', location.href));
      else prompt('Copy this link:', location.href);
    });
    $('helpBtn').addEventListener('click', () => $('help').showModal());
    // hovering an execute or commit button highlights its ROB entry
    // ... and hovering a fetch button highlights the instruction it fetches
    const hoverEntry = (e, on) => {
      const b = e.target.closest && e.target.closest('[data-entry]');
      if (b) document.querySelectorAll(`.rob tr[data-row="${b.dataset.entry}"]`).forEach(tr => tr.classList.toggle('hover', on));
      const f = e.target.closest && e.target.closest('[data-fetch]');
      const ins = f && P.prog[f.dataset.fetch];
      if (ins) { const ln = $('progHL').children[ins.line]; if (ln) ln.classList.toggle('hover', on); }
    };
    $('controls').addEventListener('mouseover', e => hoverEntry(e, true));
    $('controls').addEventListener('mouseout', e => hoverEntry(e, false));

    document.addEventListener('click', e => {
      const t = e.target.closest('button, [data-k]');
      if (!t || t.disabled) return;
      if (t.dataset.d) return act(t.dataset.d);
      if (t.dataset.secret) { toggleSecret(t.dataset.secret); searchMsg = null; parseAll(); return update(); }
      if (t.dataset.delmem) { removeMem(t.dataset.delmem); searchMsg = null; parseAll(); return update(); }
      if (t.dataset.nav) {
        const n = R ? R.steps.length : 0;
        ({ first: () => goto(0), back: () => goto(S.pos - 1), fwd: () => goto(S.pos + 1), last: () => goto(n),
          reset: () => { resetTrace(); update(); }, end: runToEnd })[t.dataset.nav]();
        return;
      }
      if (t.id === 'fetchJmp') return act($('jmpTarget').value);
      if (t.id === 'search') return runSearch();
      if (t.dataset.k !== undefined && t.closest('#film, #ni')) return goto(parseInt(t.dataset.k, 10));
    });
    document.addEventListener('keydown', e => {
      if (e.target.closest('textarea, input, select') || !R) return;
      if (e.key === 'ArrowLeft' && S.pos > 0) { goto(S.pos - 1); e.preventDefault(); }
      if (e.key === 'ArrowRight' && S.pos < R.steps.length) { goto(S.pos + 1); e.preventDefault(); }
    });
  }
  init();
})();
