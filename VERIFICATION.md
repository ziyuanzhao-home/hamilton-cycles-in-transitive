# Verifying the results

The manuscript and Lean project state results about finite, simple, undirected graphs. All three theorem statements place the degree threshold before the choice of graph.

## Reproduce the checks

Use Git and [Elan](https://github.com/leanprover/elan) on a machine with sufficient space for Mathlib. Run the following from the project root. The initial build downloads the toolchain and external dependencies. Keep the committed Lake manifest in place.

```sh
lake build +VTHam:olean
lake env lean Audit.lean
lake env lean FiniteGraphs.lean
lake env lean --run DependencyAudit.lean --replay
```

The first command builds the root and all its imports. The two source checks should exit successfully. The final command should report no missing declarations and print one `Checked` line per public result.

## What to inspect

| Question | Check |
| --- | --- |
| Is the degree threshold uniform in the order of the graph? | The quantifiers of [Theorem 1.1](VTHam.lean#L68) and the expanded statement in [Audit.lean](Audit.lean) |
| Are both directions of the endpoint criterion proved? | The equivalence in `VTHam.hamilton_cycles_and_paths` |
| May a single cycle include some matching edges and exclude the others? | In [Theorem 1.2](VTHam.lean#L82), `M'` is an arbitrary subset of the edges of `M`, and the final condition is equality of finite sets |
| Can deleted vertices and prescribed edges be handled together? | [Theorem 2.1](VTHam.lean#L29) and the expanded induced-subgraph and balance conditions in [Audit.lean](Audit.lean) |
| Does the result extend to arbitrary finite vertex universes? | [FiniteGraphs.lean](FiniteGraphs.lean) |
| Which axioms are used? | The guarded axiom checks in [Audit.lean](Audit.lean) and the independent traversal in [DependencyAudit.lean](DependencyAudit.lean) |

## Scope

The dependency check follows the types and proof terms of the seven public declarations. It checks that the only axioms are `propext`, `Classical.choice` and `Quot.sound`. With `--replay`, it replays their dependencies in an initially empty environment using Lean's kernel and checks that the types are preserved.

This checks the formal statements. Comparing the statements to the intended graph theory and reviewing the exposition are separate tasks. The replay uses Lean's own kernel. No third-party verification or complete human review is claimed.

## Reproducibility

The [toolchain](lean-toolchain) fixes Lean 4.34.1. The [manifest](lake-manifest.json) fixes Mathlib and the Chen–Folz–Shan library. [SHA256SUMS](SHA256SUMS) covers the Lean sources, toolchain file, Lake configuration and manifest. On a system with GNU coreutils the files can be checked with `sha256sum -c SHA256SUMS`.

See [THIRD_PARTY.md](THIRD_PARTY.md) for source credits.
