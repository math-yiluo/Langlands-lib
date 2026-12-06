# The residue field at the generic point of an affine scheme

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an integral scheme Z, the generic stalk is a field, so its residue map is an isomorphism (`isIso_residue_genericPoint`). For any point x of Spec R, `specResidueFieldAlgebra` gives the R-algebra structure on κ(x) by evaluation of global sections. For a domain R and the generic point η, `specResidueFieldAlgebra_eq` identifies this map with the map into the function field followed by the residue map. Transporting the fraction-field property across that isomorphism proves `isFractionRing_specResidueField_genericPoint`; `isFractionRing_specResidueField` takes a point supplied with an equality to η.

An injective map R → S of domains sends the generic point of Spec S to that of Spec R (`map_genericPoint_Spec_map`), because the zero prime contracts to zero.

References: [Stacks Project, Tag 0559](https://stacks.math.columbia.edu/tag/0559), Step D, and [Tag 0552](https://stacks.math.columbia.edu/tag/0552).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GenericResidueFieldOfSpec.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
