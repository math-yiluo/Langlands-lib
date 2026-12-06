# Zero-dimensional closed support on a scheme of dimension at most one

Module `StacksFrontier.AlgebraicGeometry.CurveDegreeInvariance.Morphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a scheme with `dim X ≤ 1`. `topologicalKrullDim_le_zero_of_isClosed_of_forall_notMem_genericPointsOne` shows that a closed subset `Z ⊆ X` containing no generic point of a one-dimensional irreducible component has `dim Z ≤ 0`. Points outside that set of generic points are closed, hence `Z` is `T₁`; the closed subspace is quasi-sober, so its irreducible closed subsets are singletons.

`topologicalKrullDim_supp_le_zero_of_forall_notMem_genericPointsOne` applies this to the support of a coherent module `F`, using finite type to show the support is closed. The hypothesis concerns the one-dimensional generic points, not the generic points of zero-dimensional components. The comparison of degrees under a morphism that the module docstring announces is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.2.4 | `topologicalKrullDim_le_zero_of_isClosed_of_forall_notMem_genericPointsOne` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveDegreeInvariance/Morphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 2 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
