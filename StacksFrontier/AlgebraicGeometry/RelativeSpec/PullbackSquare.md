# Pullback squares of spectra over affine opens

Module `StacksFrontier.AlgebraicGeometry.RelativeSpec.PullbackSquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two nested affine opens of a scheme, `specMap_restrict_isoSpec_inv` shows that the spectrum of the restriction map of functions agrees with the open inclusion, under their identifications with their affine spectra. The theorem `isPullback_specMap_of_isPushout` uses this to turn a pushout of algebras over the two rings of sections into a cartesian square of schemes over those opens. The proof applies the contravariant equivalence of affine schemes and rings and transports the base spectra back to the original opens.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpec/PullbackSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
