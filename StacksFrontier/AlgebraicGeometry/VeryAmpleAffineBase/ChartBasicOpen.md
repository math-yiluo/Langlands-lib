# Basic opens of fractions on Proj

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.ChartBasicOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The standard affine chart embedding from the spectrum of the degree-zero localization agrees, after the ring-to-sections comparison, with the embedding from the spectrum of sections of the standard open (`SpecMap_awayToSection_awayι`, with the resulting formula for inverse images `fromSpec_preimage`); here f has positive degree. The inverse image of D₊(af) along that embedding is the basic open of the fraction a/fⁿ, for a of degree n·deg f (`fromSpec_preimage_basicOpen_mul`). Hence the basic open in Proj cut out by the section over D₊(f) attached to a/fⁿ is D₊(f) ∩ D₊(a) (`basicOpen_awayToSection_mk`). For `α : X ⟶ Proj` and an open U inside α⁻¹(D₊(f)), `basicOpen_appLE_awayToSection_mk` gives U ∩ α⁻¹(D₊(a)) for the pulled-back fraction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/ChartBasicOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
