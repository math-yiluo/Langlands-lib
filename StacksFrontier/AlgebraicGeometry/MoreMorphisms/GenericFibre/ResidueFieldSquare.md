# Checking a generic residue field square on global sections

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ResidueFieldSquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a domain R and morphisms sX : X ⟶ Spec R and sY : Y ⟶ Spec R, `residueFieldMap_comp_eq_of_appTop` takes points x and y with the same image, that image being the generic point of Spec R, and a map g from κ(x) to κ(y). If g is compatible with the two evaluations of global sections of Spec R, then g commutes with the residue field maps of sX and sY, after transport along the equality of image points. Naturality of evaluation gives the agreement on R; the generic residue field of Spec R is a fraction field of R, which extends it.

If X and Y are integral, both source maps are locally of finite type and take generic point to generic point, `exists_nonempty_open_iso_of_residueFieldIso_of_appTop` uses a generic residue-field isomorphism satisfying that global-section compatibility to give isomorphic nonempty source opens over Spec R. The comparison of evaluations is a hypothesis, so an abstract isomorphism of the two fields alone is not enough. This is the domain-base form of Tag 0552 used in Step D of Tag 0559.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ResidueFieldSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
