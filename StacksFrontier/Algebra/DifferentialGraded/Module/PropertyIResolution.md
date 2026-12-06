# Product totalization and augmentation of a DG resolution tower

Module `StacksFrontier.Algebra.DifferentialGraded.Module.PropertyIResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG A-modules Jᵢ with transition maps gᵢ : Jᵢ ⟶ Jᵢ₊₁ whose successive composites are zero, `DifferentialGradedModule.towerTotal` with offset o has degree-n piece ∏ᵢ Jᵢⁿ⁻ᵒ⁻ⁱ. Its component-i differential is (−1)ᵒ⁺ⁱdᵢxᵢ plus gᵢ₋₁(xᵢ₋₁) when i>0. The transition term is not multiplied by the shift sign.

## Main constructions

- `twist` adds a right A-linear degree-one square-zero operator anticommuting with the original differential. The tower starts from the product `towerProduct` of shifted factors, and `towerTwist` provides the unsigned transition operator. It squares to zero by the tower condition, and the neighbouring signs give anticommutation.
- The grading of the totalization is checked componentwise and every tuple of compatible degrees is realized. The projections are linear maps, not generally DG maps. `towerTotal.lift` assembles component maps respecting the action, shifted grading and two component differential equations into a DG map.
- `DualResolutionStep` records an injection into a DG module that also detects boundaries, with an admissible short exact sequence describing that module in terms of products of shifts of the regular dual. `nonempty_dualResolutionStep` constructs the data from the dual injection lemma (Tag 09KT). Iterating with the cokernel of each chosen injection gives the tower `resolutionI` and `resolutionMap`; successive maps compose to zero. From `DualResolutionStep` on, the algebra and the modules lie in the universe of the base ring, as `productDualShifts` requires.
- `resolutionTotal`, the module I of the proof of Tag 09KU, takes offset zero. The augmentation `resolutionAug` has the initial injection in component zero and zero in every higher component. It is a DG map because the first transition kills the initial injection.

The file proves injectivity of the zeroth component (`resolutionφ₀_injective`). The module docstring also lists injectivity of the augmentation as a result; it is not in this file. The file constructs no property-(I) filtration of the totalization and does not prove that the augmentation is a quasi-isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/PropertyIResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 72 declarations of the source file 68 are kept. The 4 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.resolutionAug_injective`, `DifferentialGradedModule.towerTotal.gradedπ`, `DifferentialGradedModule.towerTotal.gradedπ_apply`, `DifferentialGradedModule.twist_d_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
