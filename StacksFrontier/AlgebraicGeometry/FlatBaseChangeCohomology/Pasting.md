# Pasting base-change maps along the base

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Pasting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.AlgebraicGeometry.FlatBaseChangeCohomology`, `baseChangeSquare` records the canonical map g* f_* → f′_* (g′)* for a commutative square of schemes with vertical maps f and f′. `mateEquiv_baseChangeSquare` identifies its adjunction mate with `pushforwardSquare`, the comparison between the two composite direct images. For another commutative square over h : S″ → S′, `baseChangeSquare_pasteBase` identifies the map for the outside rectangle with the composite of the individual base-change maps, using the canonical identifications of pullback along a composite. The direct-image pasting identity is checked on sections and transferred through the mate equivalence. This is a law for the underived transformations, not an assertion of their invertibility.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Pasting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
