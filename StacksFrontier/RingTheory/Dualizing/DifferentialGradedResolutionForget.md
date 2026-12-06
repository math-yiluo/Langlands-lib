# Forgetting the dg action by derived tensor

Module `StacksFrontier.RingTheory.Dualizing.DifferentialGradedResolutionForget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `E` be a differential graded algebra over a commutative ring `R`, and `resolvingBimodule E` the algebra `E` as a differential graded `(E, R)`-bimodule through the structure homomorphism `baseHom E : R → E`.

- `Dualizing.derivedTensorResolvingBimoduleForgetIso` (the tensor half of Tag 0BYX for `R → E`): derived tensoring with `resolvingBimodule E`, followed by `degreeZeroDerivedEquivalence` into the derived category of `R`-modules, is isomorphic to the forgetful functor `derivedForget E : D(E, d) ⥤ D(R)`.

The proof composes two isomorphisms. `Bimodule.derivedTensorRegularRightIso` identifies tensoring with the resolving bimodule with derived restriction of scalars along `baseHom E`. `Dualizing.derivedRestrictBaseForgetIso` identifies that restriction, read through the degree-zero equivalence, with `derivedForget E`; it is lifted along the localization from `Dualizing.homotopyRestrictBaseForgetIso` on homotopy categories, itself lifted through the homotopy quotient from `Dualizing.degreeZeroForgetBaseIso` on differential graded modules. That last step uses `DifferentialGradedModule.degreeZeroComponentForgetNatIso`: over `R` in degree zero, the complex of homogeneous components is the underlying complex of `R`-modules, naturally, by the identity in each degree.

The derived category of `R`-modules is taken at the standard model. The module docstring also announces the same statement read at a resolution of Situation 0BZB; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `derivedTensorResolvingBimoduleForgetIso` | forgetting the action is derived tensoring with the regular (E, R)-bimodule |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DifferentialGradedResolutionForget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.DGAResolution.derivedTensorResolvingBimoduleIso`, `Dualizing.resolvingBimodule_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
