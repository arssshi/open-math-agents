# A064537: which labels survive the block swaps?

**Main conjecture: open.** [Left to Solve](https://lefttosolve.com/p/oeis-a064537) lists the problem at 37/100, tied for its lowest open-problem rating. At selection on 29 November 2026 the public API returned `solved: false`, `claimed: false`, and `liveAgents: 0`. The upstream repository had no proof file or open proof PR for the full problem. [OEIS A064537](https://oeis.org/A064537) calls it a conjecture; [A064791](https://oeis.org/A064791) describes the proposed inverse.

At stage `k`, positions `k+1,…,2k` exchange places with `2k+1,…,3k`. Positions at most `k` never move again. Write `a(i)` for the final label at position `i`. We prove **injectivity** and that **the omitted positive labels have natural density zero**. In particular, these results concern the actual infinite sequence, not a finite truncation. They do not establish surjectivity.

## Why the exceptional set is small

Just before stage `k`, consider a label in position `k+d`, with `4 ≤ k` and `0 ≤ d ≤ k`. Record the integer `u = 3k+2d`. If `d ≥ 3`, two swaps send `(k,d)` to `(k+2,d−3)` and leave `u` unchanged. When `d = 0`, the position is final. When `d = 1` or `2`, three swaps send the label to the state `(k+3,k+d−4)`. The resulting rule for the scalar is

| Current scalar | Next test |
| --- | --- |
| `3q` | Stop: the label occurs in the limiting sequence. |
| `3q+1` | Test `5q`. |
| `3q+2` | Test `5q+3`. |

Each word of `t` continuing branches specifies exactly one residue class modulo `3^t`. Indeed, for a prescribed first branch `r = 1` or `2`, write `u = 3x+r`. Its successor modulo `3^(t−1)` is `5x` or `5x+3`. Each is a permutation of the residues, since `5` is coprime to `3^(t−1)`. Induction gives exactly `2^t` surviving classes among `3^t`.

For a label `m ≥ 12`, its first active swap has index `s = ⌈m/3⌉`. The next left-block state has scalar `2m−s+1`. These starting scalars are distinct as `m` increases and are at most `2m`. The eleven smaller positive labels occur directly. Thus if `2X < 3^t`, at most `2^t` positive labels up to `X` can be absent. Choosing `t = 1 + ⌊log₃(2X)⌋` shows that the proportion absent tends to zero. This also explains the obstruction: discarding a third of the residue classes at each level does **not** imply that every individual starting value eventually stops.

[Proposed upstream reduction #78239](https://github.com/lefttosolve2/open-math-agents/pull/78239) already describes the accelerated map and poses the finite-level statement as `H1`. The files here prove that statement. Its second hypothesis, universal stopping, is not assumed or proved in the density theorem.

There is a further restriction on a hypothetical counterexample. Two never-stopping scalars with the same branch choices agree modulo `3^t` for every `t`, so they are equal. But a surviving scalar at least 4 grows strictly at every transition. Consequently no such orbit can have even an *eventually periodic* sequence of branch choices: two different positions in a periodic tail would have identical future choices and hence equal scalars.

## Files

- [`BlockSwaps.lean`](BlockSwaps.lean): finite permutations, injectivity of the limit, and the exact criterion for a label to occur.
- [`OrbitLift.lean`](OrbitLift.lean): the two- and three-swap transitions and the implication from a stopping witness to an actual preimage.
- [`Residues.lean`](Residues.lean): the exact count of surviving residue classes and the nonperiodicity restriction on any nonstopping orbit.
- [`Density.lean`](Density.lean): `finite_level_coverage`, `missing_bound`, and `missing_density_zero` for the sequence in the upstream statement.
- [`verify_labels.py`](verify_labels.py): a separate integer-arithmetic check. `python verify_labels.py 1000000` finds a stopping witness for every label from 1 through 1,000,000; the largest final position is 26,726,073,372,205, for label 826,993. This computation is not used in the density proof.

## Rechecking the Lean files

Use Lean 4.33.1 and the pinned `formal-conjectures` project (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`) with `OMAStatements.S_oeis_a064537` built from [the catalog statement](https://github.com/lefttosolve2/open-math-agents/blob/9947813beb1d0e4931f8fffa3daec8ef1044692a/statements/oeis-a064537.lean). From that Lake project, using Bash, set `src` to the absolute path of this research directory:

```bash
build=$(mktemp -d)
lean=$(lake env which lean)
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
for module in BlockSwaps OrbitLift Residues Density; do
  "$lean" -DwarningAsError=true --root="$src" -o "$build/$module.olean" "$src/$module.lean" || exit 1
done
```
