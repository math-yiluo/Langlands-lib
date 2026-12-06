# Pasting base-change maps along direct images

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.VerticalPasting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.AlgebraicGeometry.FlatBaseChangeCohomology`, consider commutative squares with vertical maps U′ → X′ → S′ and U → X → S, and horizontal maps h, g′, g. `baseChangeNatTrans_vertical_app` identifies the underived base-change map for the outer rectangle on M ∈ Mod(𝒪_U) with the lower-square map on j_*M followed by f′_* of the upper-square map on M, where j : U → X and f′ : X′ → S′. `pushforwardSquare_vComp` checks the composite direct-image identification on sections; taking mates gives `baseChangeSquare_vertical`, and evaluating gives the displayed factorization. The squares need only commute, not be cartesian.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/VerticalPasting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
