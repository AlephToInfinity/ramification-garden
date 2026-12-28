// Letters as transformations: the one tested copy of the arithmetic, used by every page.
// Whole numbers only (BigInt), so nothing is rounded. Test it with: node tests/test.js
const D = { 'א': [0n, 1n], 'ב': [-1n, 0n], 'ג': [0n, -1n], 'ד': [1n, 0n] };
const CLOSED_AT_HOME = 'ד';
const key = (u, v) => Object.keys(D).find(k => D[k][0] === u && D[k][1] === v);
const turn = (mode, u, s) => mode === 'open' ? [-s[0], -s[1]] : u !== 0n ? [s[0], -s[1]] : [-s[0], s[1]];
const kappa = mode => mode === 'open' ? 3n : 1n;

// Forward: word -> exact point { x, y, den }, meaning (x/den, y/den)
function place(word, mode = 'fold') {
  let X = 0n, Y = 0n, s = [1n, 1n], d = 0n;
  for (const c of word) {
    const [u, v] = D[c];
    X = 2n * X + s[0] * u; Y = 2n * Y + s[1] * v; s = turn(mode, u, s); d++;
  }
  return { x: kappa(mode) * X, y: kappa(mode) * Y, den: 2n ** d };
}
const allowed = word => { let last = CLOSED_AT_HOME; for (const c of word) { if (c === last) return false; last = c; } return true; };

// Back: exact point -> word. It is given ONLY the point and the mode. It never sees the journey.
function wayBack(p, mode = 'fold') {
  let { x, y, den } = p; const no = why => ({ kind: 'not an address', why });
  if (den <= 0n) return no('bad fraction');
  const k = kappa(mode);
  if (x % k !== 0n || y % k !== 0n) return no('not on the grid');
  x /= k; y /= k;
  while (den % 2n === 0n && x % 2n === 0n && y % 2n === 0n) { x /= 2n; y /= 2n; den /= 2n; }
  if (x === 0n && y === 0n) return { kind: 'home', word: '' };
  let d = 0; for (let q = den; q > 1n; q /= 2n) { if (q % 2n) return no('not on the grid'); d++; }
  const abs = a => a < 0n ? -a : a;
  if ((abs(x) + abs(y)) % 2n !== 1n || abs(x) + abs(y) >= den) return no('no word lands here');
  // 1. peel off the moves, last one first
  const moves = [];
  for (let n = d; n > 0; n--) {
    const side = x % 2n !== 0n, Z = side ? x : y, O = side ? y : x; let s;
    if (n === 1) s = Z; else { const m = (((O / 2n) % 2n !== 0n ? Z : Z - 2n) % 4n + 4n) % 4n; s = m === 1n ? 1n : -1n; }
    moves.unshift(side ? [s, 0n] : [0n, s]);
    if (side) { x = (x - s) / 2n; y /= 2n; } else { y = (y - s) / 2n; x /= 2n; }
  }
  // 2. turn the moves back into letters
  let s = [1n, 1n], word = '';
  for (const [a, b] of moves) { const u = s[0] * a, v = s[1] * b; word += key(u, v); s = turn(mode, u, s); }
  return { kind: allowed(word) ? 'word' : 'behind a closed door', word };
}
if (typeof module !== "undefined") module.exports = { D, CLOSED_AT_HOME, key, turn, kappa, place, wayBack, allowed };
