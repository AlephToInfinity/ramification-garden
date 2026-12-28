// Grow a tree: a tree is the set of circles that have been opened. Every opened circle has three doors.
// The code walks the tree from home and writes 1 for opened, 0 for a bud, so one code always means one tree.
const DEPTH = 6, LET = 'אבגד', B64 = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
const doors = w => [...LET].filter(c => c !== (w.at(-1) || 'ד')).map(c => w + c);
function encodeTree(open) {
  let bits = '';
  (function go(w) { if (w.length >= DEPTH) return; const o = open.has(w); bits += o ? 1 : 0; if (o) doors(w).forEach(go); })('');
  bits = bits.replace(/0+$/, ''); let s = '';
  for (let i = 0; i < bits.length; i += 6) s += B64[parseInt(bits.slice(i, i + 6).padEnd(6, '0'), 2)];
  return s;
}
function decodeTree(code) {
  let bits = ''; for (const c of code) { const n = B64.indexOf(c); if (n < 0) return null; bits += n.toString(2).padStart(6, '0'); }
  const open = new Set(); let i = 0;
  (function go(w) { if (w.length >= DEPTH) return; if (bits[i++] === '1') { open.add(w); doors(w).forEach(go); } })('');
  return bits.slice(i).includes('1') ? null : open;
}
if (typeof module !== 'undefined') module.exports = { DEPTH, doors, encodeTree, decodeTree };
