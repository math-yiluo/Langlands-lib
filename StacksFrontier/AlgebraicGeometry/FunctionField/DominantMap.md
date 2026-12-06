# Function-field maps of dominant morphisms

Module `StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dominant morphism f : X → Y of integral schemes, `AlgebraicGeometry.functionFieldMap` is the field homomorphism K(Y) → K(X) induced on stalks at the generic points, using that f sends the generic point of X to that of Y. `stalkResidueEquiv` identifies a field-valued stalk with its residue field by the residue map (`stalkResidueEquiv_toRingHom`), giving `genericResidueEquiv` at the generic point of X and `genericResidueEquivOfDominant` at the image of that point in Y, whose stalk is a field by `isField_stalk_map_genericPoint`. `residueFieldMap_comp_genericResidueEquivOfDominant` then identifies the field map with the residue-field map there by naturality of the residue quotient. `functionFieldMap_fromSpecStalk` gives compatibility of the field map with the canonical scheme maps from the generic stalk spectra. `isDominant_fromSpecStalk_genericPoint` proves dominance of Spec K(X) → X because its image contains the dense generic point. The multiplicativity of residue degrees and the bijectivity of the field map when the residue degree at the generic point is one, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FunctionField/DominantMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 10 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.functionFieldMap_bijective_of_residueDegree_eq_one`, `AlgebraicGeometry.residueDegree_comp`, `AlgebraicGeometry.surjective_specMap_of_field`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
