# Pseudo-coherence under extension and restriction of scalars

Module `StacksFrontier.Homology.PseudoCoherent.ChangeOfRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat map `f : A →+* B` of commutative rings (rings and module carrier in independent universes), `extensionScalars_preserves_pseudoCoherent` sends an `m`-pseudo-coherent `A`-module, placed in degree zero, to an `m`-pseudo-coherent `B`-module, and preserves full pseudo-coherence. Exact scalar extension preserves the cohomology comparisons of finite free approximations and carries finite free modules to finite free modules.

For a map `f : A →+* B` of rings, not necessarily commutative, if `B` as an `A`-module is pseudo-coherent, `pseudoCoherentFrom_and_pseudoCoherent_iff_restrictScalars` gives preservation and reflection of `m`- and full pseudo-coherence for complexes of `B`-modules in the universe `max u v w`, which contains both rings. Restriction is exact without flatness or commutativity (`restrictScalars_preservesFiniteLimits`, `restrictScalars_preservesFiniteColimits`). In the forward direction the finite free `B`-approximations become pseudo-coherent over `A`; in the reverse direction, use the same bounded cohomology after restriction, finite free `B`-covers of the highest cohomology, and induction by taking cones. Full pseudo-coherence follows from the all-degree criterion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [066C](https://stacks.math.columbia.edu/tag/066C) | `extensionScalars_preserves_pseudoCoherent` |  |
| [064Z](https://stacks.math.columbia.edu/tag/064Z) | `pseudoCoherentFrom_and_pseudoCoherent_iff_restrictScalars` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.13 | `mapDerivedCategory_isLE` | Clause, special case |
| SGA | 6 III 1.12 | `pseudoCoherentFrom_and_pseudoCoherent_iff_restrictScalars` | affine case, X = Y |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/ChangeOfRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
