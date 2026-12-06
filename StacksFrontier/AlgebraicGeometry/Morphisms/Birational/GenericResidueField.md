# Converting compatible generic residue-field isomorphisms to stalk isomorphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral scheme Z, `genericStalkResidueFieldIso` identifies the stalk at the generic point with the residue field there by the residue map, since that stalk is a field.

`exists_genericStalkIso_of_residueFieldIso`: let X and Y be integral schemes over S whose generic points have the same image (`h`), and let e be an isomorphism of their generic residue fields compatible with the maps from the residue field of S (`he`). Then there is an isomorphism of the generic stalks compatible with the stalk maps from S. The statement does not say that it induces e; the proof takes e composed with `genericStalkResidueFieldIso` of X and the inverse of that of Y, and `genericStalkMap_commutes_of_residueFieldIso` checks the compatibility by naturality of residue maps, transporting along `h`.

The module docstring also announces that birational schemes over S have isomorphic generic residue fields (Tag 0552); the file does not hold that result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.genericPointLocalMapOfResidueFieldIso`, `AlgebraicGeometry.genericPoint_mem_dense_open`, `AlgebraicGeometry.residueFieldIso_of_birationalOver`, `AlgebraicGeometry.residueFieldIso_of_genericStalkMap`, `AlgebraicGeometry.stalkMap_eq_of_heq`, `AlgebraicGeometry.stalkSpecializes_of_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
