# Restriction of internal-Hom composition to a slice

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CompositionRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object `U` of a ringed site, `tensorTotalOverIso_naturality` makes the comparison between a restricted total tensor and the total tensor of the restrictions natural in the complexes. It checks the map on homogeneous tensors, where restriction and the degreewise maps commute.

`compositionMap_restrict_square` compares the restriction of the composition chain map with composition of the restricted complexes over `U`, using that tensor comparison and the comparisons `(derivedHomRestriction X U).complexMap` for both internal Hom factors and the target. Evaluating on local pure tensors and then a further local section of the source complex computes both paths by the same sequential evaluation. `compositionMap_restrict_square_hom` rewrites the square with the inverse tensor comparison moved to the other side. These are chain-level comparisons.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
