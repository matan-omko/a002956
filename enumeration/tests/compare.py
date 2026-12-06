#!/usr/bin/env python3
"""Compare program output against values.csv.

Reads lines of the form "m=M F=VALUE ..." from stdin (or the files given) and checks each F against the F column of
values.csv for that m (F(n) = A002956(n+1) - 1, n = m - 1). Prints one summary line
    compare: ok=K bad=B missing_ref=X  [label]
and exits 1 if any value differs or if no value was read. m without a reference value are listed, not failed.
Usage: prog ... | tests/compare.py [--label NAME] [--values values.csv] [FILE...]
"""
import csv, os, re, sys

def main():
    args = sys.argv[1:]
    label, values = "", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "values.csv")
    while args and args[0].startswith("--"):
        k = args.pop(0)
        if k == "--label": label = args.pop(0)
        elif k == "--values": values = args.pop(0)
        else: sys.exit(f"unknown option {k}")
    ref = {}
    with open(values) as f:
        for row in csv.DictReader(f):
            ref[int(row["m"])] = int(row["F"])
    pat = re.compile(r"^\s*m=(\d+)\s+F=(\d+)\b")
    ok, bad, noref = 0, [], []
    streams = [open(p) for p in args] if args else [sys.stdin]
    for st in streams:
        for line in st:
            mt = pat.match(line)
            if not mt: continue
            m, F = int(mt.group(1)), int(mt.group(2))
            if m not in ref: noref.append(m)
            elif ref[m] == F: ok += 1
            else: bad.append((m, F, ref[m]))
    for m, F, r in bad: print(f"  MISMATCH m={m} F={F} values.csv={r}")
    print(f"compare: ok={ok} bad={len(bad)} missing_ref={len(noref)}{' ' + str(noref) if noref else ''}  [{label}]")
    sys.exit(1 if bad or ok == 0 else 0)

if __name__ == "__main__":
    main()
