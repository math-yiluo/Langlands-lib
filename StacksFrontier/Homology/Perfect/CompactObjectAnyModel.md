# Perfection and compactness in an arbitrary derived model

Module `StacksFrontier.Homology.Perfect.CompactObjectAnyModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `isPerfect_iff_isPerfect_modelEquiv`: for a ring `R` and two chosen derived categories `h₁`, `h₂` of `R`-modules, an object `K` of the first is perfect if and only if its image under the comparison equivalence `modelEquiv h₁ h₂` is perfect. A bounded finite projective representative is carried both ways, since the comparison identifies the two localization functors (`modelCompQIso`) and is fully faithful.
- `isPerfect_iff_isCompactObject_max` (Stacks 07LT): for a commutative ring `R : Type u` and any chosen derived category of modules in `Type (max u v)`, `K` is perfect if and only if it is compact for coproducts indexed in `Type (max u v)`. The proof transports both sides to the standard model, compactness along the additive comparison equivalence at a fixed level, and applies the result of the same name in `StacksDraft.Perfect` there.

The module docstring also announces the existence of a locally small model of the derived category; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/CompactObjectAnyModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.Perfect.AnyModel.nonempty_locallySmallDerivedCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
