# Pullback of a nonvanishing locus

Module `StacksFrontier.AlgebraicGeometry.NonvanishingPullback.Nonvanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme morphism `i : X′ ⟶ X` and any `𝒪_X`-module `M`, the nonvanishing locus of a pulled-back global section is the inverse image of its original nonvanishing locus.

In `Stacks.NonvanishingPullback`, `pullbackGlobalSection` applies the unit of the module pullback adjunction on the whole space. The theorem `mem_nonvanishingLocus_pullback_iff` gives the pointwise equivalence, and `preimage_nonvanishingLocus` gives the equality of sets.

The pullback stalk is a tensor product, and the pulled-back germ corresponds to `1 ⊗ germ s`. Base change along the local stalk map detects membership in the maximal ideal times the module.

The statement is for schemes in a common universe and works for arbitrary sheaves of modules. The proof names the stalk algebra and module instances used by the tensor-product comparison.

See Tag 0H78, Tag 0098 and Tag 01CY.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingPullback/Nonvanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
