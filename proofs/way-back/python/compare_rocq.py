"""Compare Rocq's coordinates, legality and decoder with the Python reference. Usage: compare_rocq.py TABLE"""
import re, sys
from reference import run, legal, words
t = open(sys.argv[1]).read()
t = re.sub(r"\((-\d+)\)", r"\1", re.sub(r"%(Z|nat)", "", t)).split("     : ")
n = bad = 0
for mode, block in (("fold", t[0]), ("open", t[1])):
    rows = re.findall(r"\((\d+), (-?\d+), (-?\d+), (true|false), (\d)\)", block)
    ref = [w for d in range(6) for w in words(d)]
    assert len(rows) == len(ref), (len(rows), len(ref))
    for r, w in zip(rows, ref):
        X, Y, _, _ = run(w, mode); n += 1
        bad += (int(r[0]), int(r[1]), int(r[2]), r[3] == "true", int(r[4])) != (len(w), X, Y, legal(w), int(legal(w)))
print(f"cases compared: {n}; mismatches: {bad}")
sys.exit(bool(bad))
