# Nonvanishing opens and ratios after pullback

Module `StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `g : X → Y`, an invertible module M on Y, and a global section s, the nonvanishing open of `g^*s` is the preimage of the nonvanishing open of s (`Stacks.RatioPullback.nvOpen_pullbackGlobalSections`).

If t is nonvanishing on `V ⊆ Y`, and `W ⊆ g⁻¹V` lies in the nonvanishing open of `g^*t`, then `(g^*a)/(g^*t)` on W is the image of `a/t` under the map on functions from V to W (`div_pullbackGlobalSections`). `resO_ratio_pullbackGlobalSections` specializes this to the ratio of two members of a family on a denominator chart. The proof pulls back and restricts the defining equation `(a/t)t = a` using semilinearity and then uses uniqueness of division.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VanishingSystemImmersion/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
