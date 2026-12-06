# Compactness of the resolving bimodule over the base

Module `StacksFrontier.RingTheory.Dualizing.DifferentialGradedResolutionCompact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S : Dualizing.DGAResolution R A` be a differential graded resolution `E → A` of a commutative `R`-algebra `A` (Situation 0BZB).

- `DGAResolution.isCompactBimodule_resolvingBimodule`: if `A` is a perfect `R`-module (`StacksDraft.Perfect.IsPerfectModule`), then `IsCompactBimodule (resolvingBimodule S.E)`, that is, the complex `E^•` of `R`-modules underlying `E` is compact in the derived category of `R` placed in degree zero. This is hypothesis (1) of Tag 0BZD.

The proof transports compactness along `degreeZeroDerivedEquivalence` to the derived category of `R`-modules, where `DGAResolution.resolvingSingleIso` identifies the class of `E^•` with `A` in degree zero; there a perfect object is compact.

The intermediate isomorphisms are `DGAResolution.regularRestrictIso` (in `D(E, d)` the regular `E`-module is `A` restricted along `E → A`, since extension of scalars along the quasi-isomorphism is an equivalence), `DifferentialGradedModule.derivedForgetCompIso` (the forgetful functor on derived categories read through the localization), `DifferentialGradedModule.degreeZeroRegularSingleIso` (the complex underlying `A` in degree zero is the single complex `A`, built termwise by `degreeZeroGradingSingleIso`), and `DifferentialGradedModule.degreeZeroComponentForgetIso` with `degreeZeroComponentForgetLinearEquiv` (over `R` in degree zero, the complex of homogeneous components is the underlying complex, the two `R`-actions agreeing).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DifferentialGradedResolutionCompact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
