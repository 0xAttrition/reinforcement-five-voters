# Condorcet extensions and reinforcement with four or more candidates

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25468880.svg)](https://doi.org/10.5281/zenodo.25468880)

0xAttrition, 2026

An election for who runs the internet is counted in two rooms and the Cloudflare CEO wins both. Count the same votes in one room and the CEO loses to Mert. With four or more candidates, every rule that respects head-to-head winners has this problem once there are 5 voters.

![Which numbers of candidates and voters allow a rule](reinforcement.png)

Green: a rule without the problem exists. Red: there is none.

## The result

Voters rank all candidates. A Condorcet extension is a voting rule that elects the candidate who beats everyone else head-to-head, whenever there is one. Reinforcement says that if some candidates win in two separate electorates, then exactly these candidates win when the ballots are merged. The rules here treat all voters equally.

Young and Levenglick (1978) showed that no Condorcet extension satisfies reinforcement for all electorates. Brandt, Dong and Peters (2025) found the exact limit for three candidates: it works for up to 7 voters and fails for 8.

With four or more candidates it works for up to 4 voters and fails for 5. This is true for rules that can return ties and for rules that always pick one winner.

- 4 voters: elect the Condorcet winner if there is one, otherwise the candidates with the most first places.
- 5 voters: for four candidates, 34 elections with 2 or 3 voters are enough to rule out every rule. More candidates reduce to four, because with 2 or 3 voters a candidate that everyone puts at the bottom can't win.

The proof is in the [paper](https://doi.org/10.5281/zenodo.25468880). `Challenge.lean` has the definitions and the theorem, `Reinforcement/` has the proof.

## Build

Needs Lean 4.36.0. Mathlib is not used.

```bash
lake build
bash scripts/verify-comparator.sh   # Linux, checks the proof with three kernels
```

`scripts/check_sat.py` checks three and four candidates with a SAT solver, without Lean:

```bash
pip install python-sat
python scripts/check_sat.py 4 4     # SAT, a rule exists
python scripts/check_sat.py 4 5     # UNSAT
```

## References

- H. P. Young, A. Levenglick. A consistent extension of Condorcet's election principle. SIAM Journal on Applied Mathematics 35 (1978), 285–300.
- F. Brandt, C. Dong, D. Peters. Condorcet-consistent choice among three candidates. Games and Economic Behavior 153 (2025), 113–130.
