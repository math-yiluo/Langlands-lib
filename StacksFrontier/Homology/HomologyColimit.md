# Homology commutes with exact colimits

Module `StacksFrontier.Homology.HomologyColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a category and `J` a shape such that `A` has colimits of shape `J`.

- `preservesColimitsOfShape_shortComplexFunctor`: if `A` has zero morphisms, then for any complex shape `c` and index `i`, the functor taking a homological complex to its short complex at `i` preserves colimits of shape `J`, because the three evaluations do.
- `preservesColimitsOfShape_shortComplex_homologyFunctor`: if `A` is abelian and colimits of shape `J` are exact (`HasExactColimitsOfShape J A`), the homology functor on short complexes preserves colimits of shape `J`. A diagram `E` of short complexes is viewed as a short complex of diagrams; `compHomologyFunctorIso E` identifies `E ⋙ homologyFunctor` with its homology, and the exact functor `colim` commutes with homology (`mapHomologyIso`).
- `preservesColimitsOfShape_homologyFunctor`: under the same hypotheses, degree-`i` homology of complexes of any shape `c` preserves colimits of shape `J`, by combining the two results.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomologyColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
