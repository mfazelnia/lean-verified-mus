"""Tests for `marco --z3` on SMT-LIB input. Needs `z3` on the PATH.

Run from the project root after `lake build marco`:  python3 tests/z3.py
"""
import itertools
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

EXE = Path(".lake/build/bin/marco").resolve()


def marco(text, *flags, suffix=".smt2", env=None):
    with tempfile.NamedTemporaryFile("w", suffix=suffix) as f:
        f.write(text)
        f.flush()
        r = subprocess.run([EXE, *flags, f.name], capture_output=True, text=True, timeout=30,
                           env=env)
    sets = {k: [frozenset(l.split()[1:]) for l in r.stdout.splitlines() if l.startswith(k)]
            for k in ("MUS", "MSS")}
    return r.returncode, sets, r.stderr


def random_arithmetic(seed):
    """Small integer constraints, checked by trying every x, y in a range that is wide enough."""
    rng = random.Random(seed)
    cons = []
    for _ in range(rng.randint(1, 8)):
        k = rng.randint(-2, 2)
        cons.append(rng.choice([
            (f"(<= x {k})", lambda x, y, k=k: x <= k),
            (f"(>= x {k})", lambda x, y, k=k: x >= k),
            (f"(> y {k})", lambda x, y, k=k: y > k),
            (f"(< (+ x y) {k})", lambda x, y, k=k: x + y < k),
            (f"(= (- x y) {k})", lambda x, y, k=k: x - y == k),
            ("(= (mod x 2) 1)", lambda x, y: x % 2 == 1),
        ]))
    text = "(declare-const x Int)(declare-const y Int)\n" + "".join(
        f"(assert {c.replace('-1', '(- 1)').replace('-2', '(- 2)')})\n" for c, _ in cons)
    n = len(cons)
    models = {frozenset(str(i + 1) for i in range(n) if cons[i][1](x, y))
              for x in range(-15, 16) for y in range(-15, 16)}
    names = [str(i + 1) for i in range(n)]
    subsets = [frozenset(c) for k in range(n + 1) for c in itertools.combinations(names, k)]
    sat = {s: any(s <= m for m in models) for s in subsets}
    want = {"MUS": {s for s in subsets if not sat[s] and all(sat[s - {i}] for i in s)},
            "MSS": {s for s in subsets if sat[s] and all(not sat[s | {i}] for i in set(names) - s)}}
    for flags in (["--z3"], ["--z3", "--low"]):
        code, got, err = marco(text, *flags)
        if code or any(len(got[k]) != len(want[k]) or set(got[k]) != want[k] for k in want):
            return f"seed {seed} {flags}: got {got} {err}, want {want}\n{text}"
    return None


failures = []


def expect(name, ok, detail=""):
    if not ok:
        failures.append(f"{name}: {detail}")


# named constraints, comments, strings and |quoted symbols|
r = marco(Path("examples/arith.smt2").read_text(), "--z3")
expect("example", r[0] == 0 and set(r[1]["MUS"]) == {
    frozenset({"low", "high"}), frozenset({"high", "sum", "small"})}, r)
r = marco('(declare-const |a ; b| String) ; note )\n(assert (= |a ; b| "x"" ;)"))\n'
          '(assert (= (str.len |a ; b|) 9))\n(check-sat)\n', "--z3")
expect("quoting", r[0] == 0 and r[1]["MUS"] == [frozenset({"1", "2"})], r)

# first-order logic
r = marco("""(declare-sort P 0)(declare-fun Student (P) Bool)(declare-fun Smart (P) Bool)
(declare-const bob P)
(assert (forall ((x P)) (=> (Student x) (Smart x))))
(assert (Student bob))
(assert (not (Smart bob)))
(assert (exists ((x P)) (Smart x)))""", "--z3")
expect("first-order", r[0] == 0 and r[1]["MUS"] == [frozenset({"1", "2", "3"})], r)

# no constraints, and a constraint that is false by itself
expect("empty", marco("", "--z3")[1] == {"MUS": [], "MSS": [frozenset()]})
expect("false", marco("(assert false)", "--z3")[1] == {"MUS": [frozenset({"1"})],
                                                       "MSS": [frozenset()]})

# errors: exit code 1, a message, and no results
for name, text, flags, message, suffix in [
    ("unknown", "(set-option :rlimit 1)(declare-const x Int)(declare-const y Int)\n"
     "(assert (= (* x x x) (+ (* y y y) 7)))(assert (> (* x y) 100))", ["--z3"],
     "unknown", ".smt2"),
    ("undeclared name", "(assert (> x 1))", ["--z3"], "Z3 reported", ".smt2"),
    ("unbalanced", "(assert (> 1 2)", ["--z3"], "missing ')'", ".smt2"),
    ("unsupported", "(push 1)(assert true)", ["--z3"], "unsupported command", ".smt2"),
    ("smt2 without --z3", "(assert true)", [], "need --z3", ".smt2"),
    ("cnf header", "p dnf 1 1\n1 0\n", [], "expected a 'p cnf", ".cnf"),
    ("cnf range", "p cnf 1 1\n2 0\n", [], "out of range", ".cnf"),
    ("cnf count", "p cnf 1 2\n1 0\n", [], "declares 2 clauses", ".cnf"),
    ("cnf unterminated", "p cnf 1 1\n1\n", [], "not terminated", ".cnf"),
]:
    r = marco(text, *flags, suffix=suffix)
    expect(name, r[0] == 1 and message in r[2] and r[1] == {"MUS": [], "MSS": []}, r)
r = marco("(assert true)", "--z3", env={"PATH": "/nonexistent"})
expect("z3 missing", r[0] == 1 and "is it installed" in r[2], r)

with ThreadPoolExecutor(4) as pool:
    failures += [r for r in pool.map(random_arithmetic, range(100)) if r]
if failures:
    sys.exit("\n".join(failures[:4]) + f"\n{len(failures)} failures")
print("ok: fixed cases, error cases, and 100 random arithmetic problems in both modes")
