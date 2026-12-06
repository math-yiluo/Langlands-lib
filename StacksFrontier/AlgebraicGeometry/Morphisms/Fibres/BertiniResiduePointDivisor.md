# The divisor over a residue point of the Bertini parameter space

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniResiduePointDivisor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Scheme.appTop_fromSpecResidueField` identifies pullback of global functions along a residue-point map with evaluation. `fromSpecResidueField_comp_eq_Spec_map_algebraMap` uses this formula and affine extensionality to identify its composite into an affine scheme with the spectrum of the induced algebra map.

For a Bertini family and a parameter point s, `residueCoord` records the values of the coordinate functions in `κ(s)`. `parameterPoint_residueCoord` shows that these coordinates recover the canonical map `Spec κ(s)` into parameter space, by agreement over the base field and on all coordinates. `residueCoordDivisor` is the resulting fibre divisor over `κ(s)`, locally of finite presentation when the ambient scheme is smooth over the base field.

For X smooth over the base field and a parameter open where the universal family is flat, `mem_smoothLocus_of_mem_smoothLocus_residueCoordDivisor` deduces smoothness of the restricted family at w if the residue-coordinate divisor over `q(w)` is smooth at the points above w. Such a point is supplied by the cartesian fibre square, and the flat fibrewise criterion applies. Smoothness of the divisor at those points is an input.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniResiduePointDivisor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
