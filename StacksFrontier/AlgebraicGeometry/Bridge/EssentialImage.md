# The essential image of pushforward along a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Bridge.EssentialImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `i : Z → X` be a morphism of ringed spaces whose underlying map is a closed embedding and whose structure-sheaf comorphism `𝒪_X → i_*𝒪_Z` is locally surjective. By `modulePushforward_essImage_iff_kernelIdeal_annihilates`, an `𝒪_X`-module belongs to the essential image of `i_*` exactly when every section of the kernel of the comorphism (`kernelIdeal`) acts by zero on module sections over the same open (`IsAnnihilatedByKernelIdeal`).

For a pushforward the condition follows from restriction of scalars. Conversely the condition passes to germs: a ring section whose germ maps to zero can be restricted until its image vanishes. At a point `i(z)`, the unit of `i^* ⊣ i_*` then has the form `m ↦ 1 ⊗ m` for extension of scalars along a surjection whose kernel kills the module. This map is bijective because extension along the quotient does not change the module. Off the closed image, the kernel contains the unit locally, so the relevant module stalks vanish. Hence the unit is an isomorphism, giving the essential-image assertion by full faithfulness.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08KS](https://stacks.math.columbia.edu/tag/08KS) | `modulePushforward_essImage_iff_kernelIdeal_annihilates` | essential_image |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Bridge/EssentialImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
