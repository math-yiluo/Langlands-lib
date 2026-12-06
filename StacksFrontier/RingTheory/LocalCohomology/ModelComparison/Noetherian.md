# Noetherian comparison of the models of derived torsion

Module `StacksFrontier.RingTheory.LocalCohomology.ModelComparison.Noetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian ring, `I` an ideal and modules in `Type (max u v)`. `quasiIso_powerTorsionSubcomplexι_app_of_injective`: for a complex `J` of injective modules whose cohomology modules are `I`-power torsion, the inclusion of the termwise `I`-power-torsion subcomplex is a quasi-isomorphism. The proof is by induction on a finite set of generators: for a principal ideal `(f)` the torsion submodule of an injective is injective, multiplication by `f` is invertible on the quotient complex, and torsion cohomology on which `f` acts invertibly vanishes; the torsion subcomplex for `J ⊔ (f)` is obtained by iterating the construction. `isIPowerTorsion_of_le` passes power torsion to a smaller ideal.

For `I` finitely generated, `isIso_derivedPowerTorsionCounit_app` (part (1) of Stacks 0955) shows that the counit `RΓ_I(K) → K` is invertible at every `K` with `I`-power-torsion cohomology, by representing `K` by a K-injective complex with injective terms; `isIso_compareTorsionFunctors_app_obj` gives invertibility of the comparison `RΓ_I → RΓ_Z` there. `isIso_compareTorsionFunctors_app` (part (3)) shows that this comparison is invertible at every object of `D(A)`, by evaluating its naturality square at the local cohomology counit, using `isIso_rightAdjoint_map_of_bijective`. `Stacks.LocalCohomology.isIso_compareSectionsWithSupportLocalCohomology_app` gives the same for the map from derived sections with support in `V(I)`. Part (2), the equivalence of derived categories announced in the module docstring, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0955](https://stacks.math.columbia.edu/tag/0955) | `isIso_derivedPowerTorsionCounit_app` | part (1) |
| [0955](https://stacks.math.columbia.edu/tag/0955) | `isIso_compareTorsionFunctors_app` | part (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/ModelComparison/Noetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 34 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.TorsionCounit.isEquivalence_powerTorsionComparison`, `Stacks.LocalCohomology.isIso_compareSectionsWithSupportLocalCohomology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
