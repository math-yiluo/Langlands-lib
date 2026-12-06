# Vanishing for a globally generated twist of the dualizing sheaf

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingTwistCanonical`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the Cohen–Macaulay curve, a globally generated nontrivial invertible sheaf `L` has no nonzero global section of its inverse. Indeed a nonzero inverse section has nonzero product with some generating section, which would trivialize `L`. This is `subsingleton_globalSections_inverse_of_generatingSections`.

For the canonical dualizing sheaf, `dualityVanishing_dualizingSheafOverField` deduces `H¹(X, ω_X ⊗ L) = 0` whenever the inverse has no global sections: duality gives vanishing of the first extension group from `L⁻¹` to `ω_X`, and tensor equivalence converts it to the extension group from the structure sheaf to the twist. Combining the two results, `isZero_firstCohomology_dualizingSheafOverField_tensor` gives `H¹(X, ω_X ⊗ L) = 0` for globally generated nontrivial `L`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B62](https://stacks.math.columbia.edu/tag/0B62) | `isZero_firstCohomology_dualizingSheafOverField_tensor` | at the dualizing sheaf H^{-1}(f^×(𝒪_{Spec k})) of Tag 0BS2, nothing carried |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingTwistCanonical.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
