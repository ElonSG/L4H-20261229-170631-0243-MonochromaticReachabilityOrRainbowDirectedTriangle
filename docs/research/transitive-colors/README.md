# Three-color tournaments with a transitive color-preserving action

Suppose automorphisms preserving all arc colors act transitively on the vertices of a finite nonempty tournament. Then one color has a directed path between every ordered pair of distinct vertices. `TransitiveTournament.one_color_connects` proves the stronger fixed-color assertion. `TransitiveTournament.frozen_disjunction_of_colorTransitive` derives the disjunction in Lean4Human 0243 under this symmetry assumption. The general question remains open in this contribution. [Frozen target](https://github.com/lean4human/L4H-20261229-170631-0243-MonochromaticReachabilityOrRainbowDirectedTriangle/blob/7f5768313a0d8a009b00a2366af326ea7224cf5c/lean/targets/proposition/Target.lean)

AlecKriebel published a written proof of this special case on 12 October 2026, with a stronger least-prime-divisor bound on the number of colors. This is an independent Lean formalization of the three-color consequence with the topic's admitted definitions. [Prior written proof, Theorem 1](https://github.com/AlecKriebel/Math/blob/6990f00a0dc3990b049bb9829c50f7f2a4cab0c3/unsolved_math_prioritization/attempts/3276_symmetry_incidence_20261012/STRUCTURAL_PROOFS.md#L36-L62)

A color-preserving permutation taking $x$ to $y$ transports an $x$-to-$y$ path around its finite orbit. Concatenating the transported paths gives a return path in the same color. For each color the resulting equivalence classes have equal size by vertex transitivity. The tournament has odd order because all vertices have the same outdegree, which equals the common indegree by double counting edges. Each proper color class therefore has size at most one third of the order. The three classes at any fixed vertex cover the whole tournament. All three contain the fixed vertex, so they cannot all be proper.

## Replay

The check used Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, the versions pinned by `lean/environment`. From the repository root, with the pinned dependencies already available, run:

```sh
tournament_check=$(mktemp -d)
cp lean/targets/proposition/Target.lean "$tournament_check/TournamentTarget.lean"
cp docs/research/transitive-colors/TransitiveTournament.lean "$tournament_check/"
cd lean/environment
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in TournamentTarget TransitiveTournament; do
    lean --trust=0 -j1 -DwarningAsError=true --root="$1" \
      -o "$1/$module.olean" "$1/$module.lean"
  done
  leanchecker -v TransitiveTournament
' sh "$tournament_check"
```

Both main declarations use only `propext`, `Classical.choice` and `Quot.sound`. Codex GPT-6 ran the formalization and independently checked the attribution. The new Lean source and this explanation are made available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The imported admitted target retains its original terms.
