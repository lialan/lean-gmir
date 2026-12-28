'use strict';
const one = s => document.querySelector(s);
const all = s => [...document.querySelectorAll(s)];
const root = document.documentElement;
const local = (en, zh) => root.lang === 'zh' ? zh : en;

function showTab() {
  const tabs = all('main.wrap > section');
  if (!tabs.length) return;
  const active = tabs.find(tab => '#' + tab.id === location.hash) || tabs[0];
  for (const tab of tabs) tab.hidden = active !== tab;
  for (const a of all('nav a')) {
    if (a.hash === '#' + active.id) a.setAttribute('aria-current', 'page');
    else a.removeAttribute('aria-current');
  }
  window.scrollTo(0, 0);
}

function sample(broken) {
  for (const b of all('[data-sample]')) {
    b.hidden = false;
    b.setAttribute('aria-pressed', String((b.dataset.sample === 'mutant') === broken));
  }
  one('#operand').textContent = broken ? '127' : '255';
  one('#verdict').classList.toggle('bad', broken);
  one('#verdict').textContent = broken ? local('× Counterexample', '× 反例') : '✓ PROVED · Function';
  one('#explain').textContent = broken
    ? local('With inputs 127 and 1, the original returns 128. Masking with 127 returns 0. This is a simulated edit.',
            '输入 127 和 1 时，原程序返回 128。将掩码改成 127 后返回 0。这是模拟的改动。')
    : local('Forward refinement holds. The low eight bits of the wide sum match the original byte addition.',
            '正向精化成立。32 位加法结果的低八位与原来的 8 位加法结果一致。');
}

function evaluateBranch() {
  const [x, y] = ['#x', '#y'].map(id => one(id).valueAsNumber);
  const pred = one('#predicate').value;
  one('#pred').textContent = pred;
  const output = one('#comparison');
  if (![x, y].every(v => Number.isInteger(v) && v >= 0 && v <= 4294967295)) {
    one('#oldPath').textContent = one('#newPath').textContent = '—';
    output.textContent = local('Enter two unsigned 32-bit integers.', '请输入两个 32 位无符号整数。');
    output.classList.add('bad');
    return;
  }
  const path = first => first ? ['bb.1', (x + 1) >>> 0] : ['bb.2', (y - 1) >>> 0];
  const before = path(!(x < y));
  const after = path(pred === 'uge' ? x >= y : x > y);
  one('#oldPath').textContent = before.join(' → ');
  one('#newPath').textContent = after.join(' → ');
  const equal = before[1] === after[1];
  output.classList.toggle('bad', !equal);
  output.textContent = equal ? local('Same result for this input', '这组输入的结果相同')
                             : local('Different results for this input', '这组输入的结果不同');
}

function setLanguage(lang) {
  root.lang = lang === 'zh' ? 'zh' : 'en';
  if (one('#operand')) sample(one('[data-sample=mutant]').getAttribute('aria-pressed') === 'true');
  if (one('.lab')) evaluateBranch();
  for (const b of all('.copy')) b.title = b.ariaLabel = local('Copy code', '复制代码');
}

for (const pre of all('pre:not(.listing):not(.pair pre)')) {
  const wrap = document.createElement('div');
  wrap.className = 'snippet';
  const button = document.createElement('button');
  button.className = 'copy';
  const icon = '<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" aria-hidden="true"><rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 5V3H3v13h2"/></svg>';
  button.innerHTML = icon;
  button.onclick = async () => {
    try {
      await navigator.clipboard.writeText(pre.textContent);
      button.textContent = '✓';
    } catch {
      const selection = window.getSelection();
      selection.selectAllChildren(pre);
      button.textContent = local('Ctrl/Cmd+C', '手动复制');
    }
    setTimeout(() => { button.innerHTML = icon; }, 2100);
  };
  pre.before(wrap);
  wrap.append(pre, button);
}
for (const b of all('[data-sample]')) b.onclick = () => sample(b.dataset.sample === 'mutant');
if (one('.lab')) one('.lab').addEventListener('input', evaluateBranch);
let initial = 'en';
try { initial = localStorage.getItem('lean-gmir-lang'); } catch {}
setLanguage(initial);
one('#language').hidden = false;
one('#language').onclick = () => {
  const anchor = all('article section').filter(s => s.getBoundingClientRect().top < 100).pop();
  setLanguage(local('zh', 'en'));
  try { localStorage.setItem('lean-gmir-lang', root.lang); } catch {}
  if (anchor) anchor.scrollIntoView();
};
window.addEventListener('hashchange', showTab);
window.addEventListener('pageshow', () => {
  try { setLanguage(localStorage.getItem('lean-gmir-lang') || root.lang); } catch {}
});
showTab();

if (one('aside')) {
  function markSection() {
    const current = all('article section').filter(s => s.getBoundingClientRect().top <= 110).pop() || one('article section');
    for (const a of all('aside a')) {
      if (a.hash === '#' + current.id) a.setAttribute('aria-current', 'location');
      else a.removeAttribute('aria-current');
    }
  }
  window.addEventListener('scroll', markSection, { passive: true });
  markSection();
}
