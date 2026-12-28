"""Compare Lean's centre, legality and decoder with the Python reference. Usage: compare_lean.py TABLE"""
import sys
from fractions import Fraction as F
from reference import run, legal, words
seen, bad = set(), 0
for line in open(sys.argv[1]):
    mode, w, a, c, e, g, lg, dc = line.split(); w = w[1:]
    X, Y, _, _ = run(w, mode); k = 3 if mode == "open" else 1; d = len(w)
    seen.add((mode, w))
    bad += (F(int(a), int(c)), F(int(e), int(g)), lg == "true", dc == "true") != (F(k*X, 2**d), F(k*Y, 2**d), legal(w), legal(w))
want = {(m, w) for m in ("fold", "open") for d in range(7) for w in words(d)}
print(f"cases compared: {len(seen)}; expected set complete: {seen == want}; mismatches: {bad}")
sys.exit(bool(bad) or seen != want)
