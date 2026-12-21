"""Independent check with a SAT solver (pip install python-sat). No Lean involved.

usage: python check_sat.py M N [single]
M candidates, electorates of up to N voters. SAT means a rule exists.
Expected: 3 7 SAT, 3 8 UNSAT (Brandt, Dong and Peters), 4 4 SAT, 4 5 UNSAT.
"""
import sys
from itertools import permutations, combinations_with_replacement as cwr
from pysat.solvers import Cadical153

m, n = int(sys.argv[1]), int(sys.argv[2])
single = "single" in sys.argv
C = range(m)
R = list(permutations(C))
pos = [{c: i for i, c in enumerate(r)} for r in R]


def condorcet_winner(p):
    for a in C:
        if all(2 * sum(pos[r][a] < pos[r][b] for r in p) > len(p) for b in C if b != a):
            return a


by = {k: list(cwr(range(len(R)), k)) for k in range(1, n + 1)}
idx = {p: i for i, p in enumerate(p for k in by for p in by[k])}
cw = {p: condorcet_winner(p) for p in idx}
v = lambda p, x: idx[p] * m + x + 1  # "x wins election p"

s = Cadical153()
for p, c in cw.items():
    if c is not None:
        for x in C:
            s.add_clause([v(p, x) if x == c else -v(p, x)])
    else:
        s.add_clause([v(p, x) for x in C])
        if single:
            for x in C:
                for y in range(x):
                    s.add_clause([-v(p, x), -v(p, y)])
for a in by:
    for b in range(a, n - a + 1):
        for p in by[a]:
            for q in by[b]:
                if cw[p] is not None and cw[q] is not None and cw[p] != cw[q]:
                    continue
                r = tuple(sorted(p + q))
                for x in C:
                    s.add_clause([-v(p, x), -v(q, x), v(r, x)])
                    for z in C:
                        if z != x:
                            s.add_clause([-v(p, x), -v(q, x), -v(r, z), v(p, z)])
                            s.add_clause([-v(p, x), -v(q, x), -v(r, z), v(q, z)])
print(m, "candidates, up to", n, "voters:", "SAT" if s.solve() else "UNSAT")
