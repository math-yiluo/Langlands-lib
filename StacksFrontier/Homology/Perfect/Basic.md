# Perfect objects via pseudo-coherence and a bounded flat model

Module `StacksFrontier.Homology.Perfect.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Perfectness is in the sense of `IsPerfect` (a bounded complex of finite projective modules represents the object).

- `isPerfect_of_distinguished` (Stacks 066R): for a ring `R` and a distinguished triangle in `D(R)`, if two of its three objects are perfect, so is the third (stated as three implications). The third object is identified with the mapping cone of a chain map between bounded finite projective representatives, which exists since such a complex is K-projective; the other two cases follow by rotating the triangle and shifting.
- `HasFlatRepresentative K a b`: for `R` commutative and `K` in `D(R)` (modules in universe `max u v`), `K` is represented by a complex of flat modules strictly concentrated in `[a, b]`.
- `isPerfect_iff_pseudoCoherent_and_finiteTorDimension` (Stacks 0658): `K` is perfect if and only if it is pseudo-coherent and `HasFlatRepresentative K a b` holds for some `a`, `b`; moreover, if `K` is pseudo-coherent and `HasFlatRepresentative K a b`, then `K` is represented by a complex of finite projective modules strictly concentrated in `[a, b]`.

For the last statement, the flat representative makes the cohomology vanish outside `[a, b]`, so pseudo-coherence gives a representative `F` of finite free modules vanishing above `b`. By `cokernel_flat_of_hasFlatRepresentative` (a bounded above complex of flats with a flat representative in `[a, b]` has flat cokernel of `P^{a-1} → P^a`) that cokernel is flat; it is finitely presented, hence finite projective, and the canonical truncation `F≥a` is the required complex.

The module docstring also announces that bounded complexes of perfect modules, bounded objects with perfect cohomology and summands of a perfect biproduct are perfect; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [066R](https://stacks.math.columbia.edu/tag/066R) | `isPerfect_of_distinguished` |  |
| [0658](https://stacks.math.columbia.edu/tag/0658) | `isPerfect_iff_pseudoCoherent_and_finiteTorDimension` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 VIII 8.1 | `isPerfect_iff_pseudoCoherent_and_finiteTorDimension` | commutative rings only |
| SGA | 6 I 5.8.1 | `isPerfect_iff_pseudoCoherent_and_finiteTorDimension` | module over a ring |
| SGA | 6 I 5.8 | `isPerfect_iff_pseudoCoherent_and_finiteTorDimension` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 46 declarations of the source file 15 are kept. The 31 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
