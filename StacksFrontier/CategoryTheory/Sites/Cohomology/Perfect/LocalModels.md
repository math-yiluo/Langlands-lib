# Perfectness from local strictly perfect derived models

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.LocalModels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism \(QP\simeq QF\) in the derived category over a slice, with \(P\) strictly perfect, `exists_coveringSieve_quasiIso_of_derivedIso` produces a covering sieve on whose members there are actual quasi-isomorphisms from the restricted \(P\) to the restricted \(F\). Local representability by chain maps gives the maps; their localized classes are invertible, so the maps are quasi-isomorphisms.

`isPerfect_of_forall_coveringFamily_strictlyPerfect` applies this to an arbitrary derived object when each site object has a covering family on which the restrictions have strictly perfect derived models. Choose a complex representative of the derived object, refine the covers to get quasi-isomorphisms to its restrictions, and retain strict perfection under further restriction. `isPerfect_of_coveringFamily_strictlyPerfect` only requires such a cover of a supplied terminal object, since its covering sieve pulls back to every object.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08G6](https://stacks.math.columbia.edu/tag/08G6) | `isPerfect_of_coveringFamily_strictlyPerfect` | local_strictly_perfect_implies_perfect |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/LocalModels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.localModelsHasDerivedOver`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
