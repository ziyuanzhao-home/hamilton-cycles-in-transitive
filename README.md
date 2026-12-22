# Hamilton cycles in vertex-transitive graphs

**Jie Ma and Ziyuan Zhao** · Lean 4.34.1

[Theorem statements](VTHam.lean) · [Statement and axiom checks](Audit.lean) · [Verification](VERIFICATION.md) · [Sources and credits](THIRD_PARTY.md)

We prove that in every finite connected vertex-transitive graph of sufficiently large degree, any two distinct vertices are joined by a Hamilton path unless they lie in the same part of a bipartition. We also prescribe exactly which edges of a small matching a Hamilton cycle uses.

## Main results

All thresholds below are absolute. Let $G$ be a finite connected vertex-transitive graph of degree $d$ above the threshold.

| Paper | Lean declaration | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | [`VTHam.hamilton_cycles_and_paths`](VTHam.lean#L68) | A Hamilton cycle exists. The possible endpoints of Hamilton paths are exactly the pairs described above. |
| Theorem 1.2 | [`VTHam.prescribed_matching`](VTHam.lean#L82) | For every matching $M$ of at most $cd$ edges and every subset $M'$ of $M$, some Hamilton cycle meets $M$ in exactly $M'$. |
| Theorem 2.1 | [`VTHam.prescribed_cycles`](VTHam.lean#L29) | After deleting $X$, one can prescribe the subgraph induced on a disjoint set $S$ by the cycle, subject to the balance condition below. |

In Theorem 2.1, the prescribed graph $P$ is a linear forest on $S$, possibly with isolated vertices. The cycle lies in $(G-X)+P$, so the edges of $P$ may be added. The total size of $X$ and $S$ is at most a sufficiently small constant times $d$. In a bipartite graph, the sum of $2-\deg_P(v)$ over the remaining vertices must be the same on the two sides, with $\deg_P(v)=0$ off $S$. In a nonbipartite graph there is no balance restriction.

For Theorem 1.2 take $S$ to be **all** ends of $M$ and prescribe the edges of $M'$ on $S$. This forces the cycle to avoid every edge of $M$ outside $M'$.

## Check the proofs

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root, run

```sh
lake build +VTHam:olean
lake env lean Audit.lean
lake env lean FiniteGraphs.lean
lake env lean --run DependencyAudit.lean --replay
```

The initial build needs network access. The [toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json) are fixed. The last command replays the dependencies of seven public results in a fresh Lean kernel environment. See [the verification notes](VERIFICATION.md) for the scope of each check.

## Reading the formalization

- [Audit.lean](Audit.lean) restates the main results using Mathlib notions, including the bipartition condition and the exact matching intersection.
- [VTHam.lean](VTHam.lean) gives the public results and the reduction from the extension theorem to the matching theorem.
- [FiniteGraphs.lean](FiniteGraphs.lean) transfers the results to arbitrary universes of finite vertex types.
- [VTCommon](VTCommon) contains general estimates. [VTHam](VTHam) contains the graph constructions and their assembly.

## Provenance and citation

ChatGPT developed the argument and formalized the results under the authors' direction. The development uses Mathlib and the formalization by Chen, Folz and Shan. Parts of the argument and source are adapted from Matija Bucić's work. See [sources and credits](THIRD_PARTY.md) for details.

Please cite the paper for the mathematical results. For the formalization, include the version or full Git commit in your citation. Citation metadata is provided in [CITATION.cff](CITATION.cff).
