# Naturality of Čech cone cohomology as cocycles

Module `StacksFrontier.RingTheory.LocalCohomology.FreeUniverse.ConeNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and a fixed finite family `f`, `kerCechDShrinkOneMap` restricts the map of degree-one small Čech terms induced by a module map `g : M ⟶ N` to the kernels of `d¹`, using that the induced map commutes with the differential. `kerCechDShrinkOneEquivKer_naturality` compares it with the corresponding map `kerCechDOneMap` of ordinary Čech cocycles.

`cechComplementHomologyZeroEquivKerShrink_naturality` proves naturality of the identification of degree-zero cohomology of the complement cone with degree-one cocycles in the small Čech model. Its constituent squares come from naturality of the mapping-cone cycle identification, the passage from an integer-indexed complex to its nonnegative model, and the identification of cycles with a kernel. `cechComplementHomologyZeroEquivKerFree_naturality` composes with the kernel comparison to give the ordinary Čech formulation, without a constraint relating the module and ring universes. See [Stacks 0A6Q](https://stacks.math.columbia.edu/tag/0A6Q) and [0DWR](https://stacks.math.columbia.edu/tag/0DWR).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/FreeUniverse/ConeNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
