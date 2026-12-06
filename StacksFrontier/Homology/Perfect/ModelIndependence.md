# Perfectness does not depend on the derived category model

Module `StacksFrontier.Homology.Perfect.ModelIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If Q₁, Q₂ are two chosen derived-category localizations of complexes in an abelian category, `qObjIsoOfModel` transports `Q₁(E) ≅ Q₁(F)` to `Q₂(E) ≅ Q₂(F)`. Apply the equivalence of localizations and conjugate by its natural comparisons with Q₁, Q₂.

The two `isPerfect_iff_of_model` theorems apply this to modules over a ring and to modules on a ringed space, respectively. Given `K ≅ Q₁(E)` and `L ≅ Q₂(E)`, K is perfect if and only if L is: the same perfectness witnesses work in either model after transporting their representative isomorphisms. The comparison assumes a common representing complex `E`, not an unqualified identification of the object types of the two derived categories.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/ModelIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
