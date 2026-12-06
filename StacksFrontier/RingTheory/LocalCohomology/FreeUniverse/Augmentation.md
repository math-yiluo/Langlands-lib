# The small Čech augmentation and its torsion universal property

Module `StacksFrontier.RingTheory.LocalCohomology.FreeUniverse.Augmentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Fin r → R` be elements of a commutative ring `R` and `M` an `R`-module. `cechTermZeroEquivFree` identifies the degree-zero Čech term with `M`, since the sole summand is the localization at the empty product `1`. `cechTermShrinkZeroEquiv` carries this to the small model in the module universe. Both identifications are natural in `M`, with the two module universes independent.

`extendedCechAugmentationShrink` is the projection from the extended small Čech complex to `M[0]` through the bottom term; it is invertible in degree zero and natural in `M`, giving `cechAugmentationShrink` and, in the derived category, `extendedCechAugmentationHomShrink` and the natural transformation `cechAugmentationHomShrink`. The complex has no terms outside degrees `0, …, r`.

If `I` is finitely generated and `Ideal.span (Set.range f) = I`, `derivedPowerTorsionProperty_extendedCechObjectShrink` proves that the derived object `extendedCechObjectShrink f M` has `I`-power-torsion cohomology, by vanishing after localization at every generator. `bijective_comp_extendedCechAugmentationHomShrink` gives a bijection on Hom from any object `W` with `I`-power-torsion cohomology, by the stupid-filtration argument, since the terms away from degree zero are orthogonal to such objects. `bijective_comp_localCohomologyCounitShrink` gives the same universal property for the counit of the local cohomology adjunction, by the adjunction and full faithfulness. The module universe is independent of that of `R`. See [Stacks 0A6R](https://stacks.math.columbia.edu/tag/0A6R) and [0G6K](https://stacks.math.columbia.edu/tag/0G6K).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/FreeUniverse/Augmentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 26 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.nonempty_localCohomology_iso_extendedCechObjectShrink`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
