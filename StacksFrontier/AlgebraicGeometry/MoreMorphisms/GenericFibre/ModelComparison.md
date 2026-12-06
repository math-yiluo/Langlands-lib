# Comparing an integral scheme with a function-field model

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ModelComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R → S be an injective map of domains and let X be integral over Spec R with its generic point over that of Spec R. Assume both X → Spec R and Spec S → Spec R are locally of finite type. If the residue field of the generic point of X is a fraction field of S and the two maps from R into that field agree, `AlgebraicGeometry.exists_nonempty_open_iso_spec_of_isFractionRing` gives isomorphic nonempty opens of X and Spec S over Spec R. The fraction-field hypothesis gives the compatible isomorphism of generic residue fields. Injectivity sends the generic point of Spec S to the generic point of Spec R, so the common-open comparison applies.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ModelComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
