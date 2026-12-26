# Lean Verified MUS

**Find every minimal unsatisfiable subset, with a Lean 4 proof that none are missed.**

Enumerates all minimal unsatisfiable subsets (MUSes) and maximal satisfiable subsets (MSSes) of a
set of constraints, using the MARCO algorithm of Liffiton et al. The code that runs is the code
that is proved correct.

    lake exe cache get                          # prebuilt Mathlib, first time only
    lake build marco
    .lake/build/bin/marco examples/small.cnf    # add --low to find MSSes early instead of MUSes

Output uses 1-based clause numbers.

## Update: Z3 support

Constraints can now go beyond CNF, for example arithmetic. With `z3` installed:

    .lake/build/bin/marco --z3 examples/arith.smt2

Each `(assert ...)` is one constraint. The enumeration is the same proved code, but Z3's answers and
the connection to it are trusted, not proved. If Z3 answers "unknown", the run stops with an error.

## What is proved (`MUSes/Marco.lean`)

- `mem_marco_mus`: a set is listed as an MUS if and only if it is one.
- `mem_marco_mss`: the same for MSSes.
- `marco_nodup`: nothing is listed twice.
- Termination, since Lean accepts `loop` as a total function.

These hold for any `Solver` (`MUSes/Basic.lean`), whose fields state that its answers are correct.
For CNF, `cnfSolver` proves those fields, so nothing is assumed. DIMACS parsing and printing in
`Main.lean` are not verified.

## Files

- `Basic.lean`: solver interface, definitions of MUS and MSS
- `Dpll.lean`: SAT solver returning models and unsatisfiable cores
- `Cnf.lean`: that solver as a `Solver`
- `Map.lean`: explored subsets and seed selection
- `Prog.lean`: lets the same proved code use a Lean solver or an external one
- `Z3.lean`: the connection to Z3 (not verified)
- `Marco.lean`: `shrink`, `grow`, the main loop, the theorems

## Optimizations

Taken from the authors' implementation, https://github.com/liffiton/marco:

- maximal (or `--low`: minimal) seeds, so a satisfiable (or `--low`: unsatisfiable) seed needs no grow (shrink)
- unsatisfiable cores and satisfied sets from the solver are used to skip ahead
- `shrink` skips constraints that a known MSS shows are needed
- `grow` skips constraints that a known MUS shows cannot be added

Not included: the parallel version (MARCOs), the external MUSer2 extractor, maximum-cardinality
seeds, and grouped (GCNF) input.

## Checks

    lake env lean tests/Axioms.lean     # no sorryAx
    python3 tests/brute_force.py        # compare with brute force on random formulas
    python3 tests/z3.py                 # the same for Z3, plus error cases
