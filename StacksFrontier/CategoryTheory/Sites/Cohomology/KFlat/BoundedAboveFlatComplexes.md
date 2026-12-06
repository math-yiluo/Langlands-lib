# Bounded-above complexes of flat sheaves are K-flat

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.BoundedAboveFlatComplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site with weak sheafification of abelian sheaves and locally bijective weak equivalences, the sheaf tensor product being additive in each variable and the tensor-product total complexes existing. `Stacks.SheafOfModules.kFlat_of_boundedAbove_of_flat`: a bounded-above complex of flat module sheaves (`∃ n, K.IsStrictlyLE n`, every term flat) is K-flat (Tag 06YQ). To check this against a bounded-above acyclic complex, form the tensor bicomplex. Flatness makes its columns acyclic and the bounds give finite support on each total-degree diagonal, so its total complex is acyclic.

An arbitrary acyclic complex is the sequential colimit of its upper truncations (`truncLESequence`), each acyclic and bounded above. The truncation cocone is a colimit (`truncLECocone_isColimit`) because the components in each degree eventually stabilize (`isColimit_of_eventually_iso_components`). The tensor and totalization comparisons commute with the relevant colimits, and exactness of the sequential colimit transports acyclicity from the bounded cases. Thus no boundedness assumption is needed on the acyclic test complex in the final result.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YQ](https://stacks.math.columbia.edu/tag/06YQ) | `kFlat_of_boundedAbove_of_flat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/BoundedAboveFlatComplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
