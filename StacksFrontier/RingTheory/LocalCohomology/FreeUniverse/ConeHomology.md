# Degree-zero cohomology of the Čech complement cone

Module `StacksFrontier.RingTheory.LocalCohomology.FreeUniverse.ConeHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module `M` over a commutative ring and a finite family `f`, the Čech complement object `cechComplementFunctorShrink f` at `M` is the cone of the augmentation of the extended small Čech complex onto `M[0]`. `cechComplementHomologyZeroIsoCyclesShrink` identifies its `H⁰` with degree-one cycles of the extended small Čech complex: in cone degrees surrounding zero, the terms contributed by `M[0]` in positive degrees vanish, and its degree-zero component cancels the incoming contribution through the augmentation isomorphism there.

`extendedCechCyclesOneIsoShrink` reads these cycles in the natural-number-indexed small model, and `cechCyclesOneIsoKerShrink` expresses them as the kernel of `d¹ : C¹ → C²` (together `cechComplementHomologyZeroIsoKerShrink` and `cechComplementHomologyZeroEquivKerShrink`). `kerCechDShrinkOneEquivKer` restricts the termwise comparison with the ordinary Čech complex to that kernel because it commutes with the differential. The composite `cechComplementHomologyZeroEquivKerFree` therefore identifies the cone's degree-zero cohomology with the ordinary degree-one cocycles, not their quotient by boundaries, even when the module and ring universes differ. See [Stacks 0A6Q](https://stacks.math.columbia.edu/tag/0A6Q) and [0DWR](https://stacks.math.columbia.edu/tag/0DWR).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/FreeUniverse/ConeHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
