# Closed immersions into an affine scheme

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.IntoAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`existsUnique_ideal_iso_quotientSpec` (Tag 01IH): a closed immersion of locally ringed spaces `Z → Spec R` is isomorphic over `Spec R` to the morphism `Spec(R/I) → Spec R` for a unique ideal `I` of `R`. The source, which is not assumed to be a scheme, is therefore isomorphic to an affine scheme.

`isQuasicoherent_of_localGenerators`: on an affine scheme, a subsheaf of the structure sheaf (a monomorphism into it) with local generators is quasi-coherent, since the quotient is quasi-coherent and the short exact sequence criterion of Tag 01IE applies.
 The closed-immersion hypothesis includes local generation of the ideal sheaf, so `isQuasicoherent_idealSheaf_spec` makes the ideal sheaf of a closed immersion into `Spec R` quasi-coherent. By `exists_ideal_tilde_iso`, on `Spec R` any quasi-coherent ideal subsheaf is `I^~` for the ideal `I` given by the image of its global sections in `R`, compatibly with the inclusions. Applying this to the ideal sheaf gives `I`; the quotient-spectrum immersion has the same ideal sheaf by the affine calculation of Tag 01IN. The ideal-sheaf comparison then identifies the two immersions.

A map `Spec(R/I) → Spec(R/J)` over `Spec R` forces `J ⊆ I`, by full faithfulness of `Spec` and the compatible map of quotient rings. Two such presentations give both inclusions.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01IH](https://stacks.math.columbia.edu/tag/01IH) | `existsUnique_ideal_iso_quotientSpec` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/IntoAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
