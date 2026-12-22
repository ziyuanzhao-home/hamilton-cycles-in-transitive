# Sources and credits

## Lean and Mathlib

The project uses [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The full dependency graph is recorded in [lake-manifest.json](lake-manifest.json).

## Guantao Chen, Frederic Folz and Songling Shan

[A Proof of Chvátal's Toughness Conjecture](https://arxiv.org/abs/2612.22466v1) and the accompanying [Lean formalization](https://github.com/Altifina-Dev/chvatal-toughness/tree/96acf5a0bc71a7bea26e848274916afdeab85a70/lean), revision `96acf5a0bc71a7bea26e848274916afdeab85a70`.

The Lean library is a direct dependency. We use its local lemma, sampling, conflict, access, exit and switch results. The switch-change and maximal-reachability arguments are adapted in [Flip.lean](VTHam/Join/Flip.lean). Related uses include the [exterior degree count](VTHam/Exits/Blue.lean), [access to switches](VTHam/Exits/Packets.lean) and [opening a cycle through a prescribed edge](VTHam/Target/Corollaries.lean). The upstream project is fetched by Lake.

## Matija Bucić

[Hamilton cycles in vertex-transitive graphs of large degree](https://laxarchive.org/lax-983985/index.html), Lax Lean Archive 983985, [source revision](https://github.com/mbucic4/hamilton-cycles-lax/tree/4bf40357f5bed782fe7aba216fce86cff2e90601/proofs/Lax983985Proofs) `4bf40357f5bed782fe7aba216fce86cff2e90601`.

Our arguments for short returns, cut estimates, sampling and three-step averaging draw on this work. Definitions, notation, lemma statements and parts of the proofs in [VTCommon](VTCommon) and [VTHam/Development](VTHam/Development) adapt material from the following files.

| Upstream file | Related parts of this project |
| --- | --- |
| [Estimates.lean](https://github.com/mbucic4/hamilton-cycles-lax/blob/4bf40357f5bed782fe7aba216fce86cff2e90601/proofs/Lax983985Proofs/Estimates.lean) | Quadratic forms, counting, sampling and selection in `Patterns`, `Probability`, `Kernel` and `FiniteTools` |
| [Switches.lean](https://github.com/mbucic4/hamilton-cycles-lax/blob/4bf40357f5bed782fe7aba216fce86cff2e90601/proofs/Lax983985Proofs/Switches.lean) | Sampling, walk costs, edges and small-set estimates |
| [Layers.lean](https://github.com/mbucic4/hamilton-cycles-lax/blob/4bf40357f5bed782fe7aba216fce86cff2e90601/proofs/Lax983985Proofs/Layers.lean) | Layer estimates, choices and partitions |

The source has been reorganized into local modules. Namespaces and interfaces have changed, and many of the proofs have been rewritten. The adapted material is distributed under the [Apache License, Version 2.0](LICENSE-Apache-2.0.txt).

The license above concerns the indicated material. External dependencies retain their respective terms.
