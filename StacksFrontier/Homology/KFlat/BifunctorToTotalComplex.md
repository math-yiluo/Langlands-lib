# From the derived bifunctor to the ordinary total

Module `StacksFrontier.Homology.KFlat.BifunctorToTotalComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume that `derivedBifunctor` exists (the two K-flat localization instances) and that every complex of `B` has a K-flat resolution (the hypothesis `hres`). The natural map `toTensor` compares the image of a pair of cochain complexes under the derived bifunctor to their ordinary total complex in the derived category. A K-flat resolution N→L of the right argument gives the map by inverting the augmentation on the derived side, using the one-sided K-flat comparison at N, and applying ordinary totalization to the augmentation (`toTensorOfRes`); `toTensor` uses a chosen resolution.

The theorem `toTensor_spec` characterizes the result by any morphism s : N → L from a K-flat N: the derived image of s followed by `toTensor` is the comparison at N followed by totalization of s. Common K-flat refinements (`exists_kFlat_refinement`, from the right calculus of fractions of quasi-isomorphisms in `K(B)`) and homotopy compatibility remove dependence on the choice. The map is natural in both complexes (`toTensor_naturality`). It is invertible if the left argument is left K-flat (`isIso_toTensor_of_kFlatLeft`), and it is the forward one-sided comparison if the right argument is K-flat (`toTensor_eq_comparisonRight`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorToTotalComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
