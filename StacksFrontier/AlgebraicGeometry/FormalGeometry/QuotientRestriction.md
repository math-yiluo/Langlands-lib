# Ideal-power multiples away from their support

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.QuotientRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf I, a module F, and `n ∈ ℕ`, `Stacks.Algebraization.idealPowerMultiple_obj_eq_top_of_le_compl_support` says that the ideal-power multiple has all sections of F on an affine open disjoint from the support of I. On that open the ideal is the unit ideal, since its basic opens cover, and its n-th power acts as the whole ring.

For `f : X → Spec A` and an ideal `I ⊆ A`, `Stacks.Algebraization.support_baseIdealSheaf_le` places the support of the extended ideal sheaf `I𝒪_X` (`baseIdealSheaf A I f`) over `V(I)`: every point x of the support satisfies I ⊆ f(x). If some a ∈ I did not lie in the prime f(x), then x would lie in the preimage of the basic open D(a), which is the basic open of the image of a, so x could not be in the zero locus of `I𝒪_X`. The extension by zero across a two-open cover, the restriction isomorphism for the quotients `F/IⁿF` and the comparison map of Tag 0EG2, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/QuotientRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 3 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
