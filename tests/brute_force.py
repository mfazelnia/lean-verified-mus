"""Compare `marco` with an independent brute-force enumeration on random small CNFs.

Run from the project root after `lake build marco`:
    python3 tests/brute_force.py [count] [--z3]
"""
import itertools
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

EXE = Path(".lake/build/bin/marco").resolve()
Z3 = ["--z3"] if "--z3" in sys.argv else []


def brute(v, clauses):
    n = len(clauses)
    # maximal sets of clauses satisfied together, over all assignments
    models = set()
    for a in itertools.product([False, True], repeat=v):
        models.add(frozenset(i + 1 for i, c in enumerate(clauses)
                             if any(a[abs(l) - 1] == (l > 0) for l in c)))
    subsets = [frozenset(c) for k in range(n + 1)
               for c in itertools.combinations(range(1, n + 1), k)]
    sat = {s: any(s <= m for m in models) for s in subsets}
    everything = frozenset(range(1, n + 1))
    mus = {s for s in subsets if not sat[s] and all(sat[s - {i}] for i in s)}
    mss = {s for s in subsets if sat[s] and all(not sat[s | {i}] for i in everything - s)}
    return mus, mss


def check(seed):
    rng = random.Random(seed)
    v, n = rng.randint(1, 4), rng.randint(0, 9)
    # length 0 gives the empty clause; repeated and tautological literals are allowed
    clauses = [[rng.choice([-1, 1]) * rng.randint(1, v)
                for _ in range(rng.choice([0, 1, 1, 1, 2, 2, 2, 3, 3]))] for _ in range(n)]
    text = f"p cnf {v} {n}\n" + "".join(" ".join(map(str, c + [0])) + "\n" for c in clauses)
    want = brute(v, clauses)
    with tempfile.NamedTemporaryFile("w", suffix=".cnf") as f:
        f.write(text)
        f.flush()
        for flags in ([], ["--low"]):
            out = subprocess.run([EXE, *Z3, *flags, f.name], capture_output=True, text=True,
                                 check=True, timeout=30).stdout.splitlines()
            got = {k: [frozenset(map(int, l.split()[1:])) for l in out if l.startswith(k)]
                   for k in ("MUS", "MSS")}
            for k, w in zip(("MUS", "MSS"), want):
                if len(got[k]) != len(set(got[k])) or set(got[k]) != w:
                    return f"seed {seed} {flags}: {k} got {got[k]}, want {w}\n{text}"
    return len(want[0])


count = next((int(a) for a in sys.argv[1:] if a.isdigit()), 400)
with ThreadPoolExecutor(4) as pool:
    results = list(pool.map(check, range(count)))
bad = [r for r in results if isinstance(r, str)]
if bad:
    sys.exit("\n".join(bad[:3]) + f"\n{len(bad)} failures")
print(f"ok: {count} formulas in both modes, {sum(results)} MUSes in total, "
      f"at most {max(results)} per formula")
