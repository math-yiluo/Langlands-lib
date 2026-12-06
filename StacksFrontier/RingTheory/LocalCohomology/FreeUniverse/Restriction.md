# Constant fractions from the Čech cone restriction map

Module `StacksFrontier.RingTheory.LocalCohomology.FreeUniverse.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the small Čech complement functor of a finite family `f` in a commutative ring `R`, `cechComplementHomologyZeroEquivKerFree_restriction` computes the image of `m ∈ M` under the second arrow of the localization triangle, after identifying `H⁰` of the complement cone with degree-one Čech cocycles. The component indexed by `i` is `m/1` in `M_{fᵢ}`.

In the small model `cechComplementHomologyZeroEquivKerShrink_restriction` identifies the underlying cochain as the image of `m` under the degree-zero differential of the small Čech complex. This follows by expressing the restriction arrow via the inclusion into the cone and using the explicit inverse to the augmentation's degree-zero isomorphism in the cone-to-cycles map. `cechTermShrinkEquiv_cechDShrink_zero` transports that differential to the ordinary model. `cechTermOneEquiv_cechD_zero_free` then computes its components as the canonical localization maps from the sole degree-zero summand. No choice of an isomorphism between the module and ring universes enters the computation. See [Stacks 0A6Q](https://stacks.math.columbia.edu/tag/0A6Q) and [0DWR](https://stacks.math.columbia.edu/tag/0DWR).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/FreeUniverse/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
