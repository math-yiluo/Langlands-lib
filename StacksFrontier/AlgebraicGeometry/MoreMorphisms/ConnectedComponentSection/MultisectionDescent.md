# Invariance of a sectioned fibre-component locus

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.MultisectionDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → Y, g : Z → Y and σ : Z → X lifting g, consider the union of the fibrewise connected components of X ×_Y Z → Z meeting the tautological section. `AlgebraicGeometry.ConnectedComponentSection.locus_compat_of_cross_agree` proves that membership is invariant under the two projections of (X ×_Y Z) ×_X (X ×_Y Z) over a set V ⊂ Y, provided that the component loci selected by the two induced sections over Z ×_Y Z agree above V. The maps from that doubled base change pull the two membership tests back to the assumed equality, and the comparison with the relation identifies their values on its two projections. The agreement of the two sectioned loci is a hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/MultisectionDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
