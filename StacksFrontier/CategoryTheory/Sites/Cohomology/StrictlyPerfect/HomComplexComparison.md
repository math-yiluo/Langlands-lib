# Comparing the internal Hom complex with derived internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.HomComplexComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X` with a derived category of `O`-modules, the map `strictlyPerfectHomComparison X D E F` takes the class of the ordinary internal Hom complex `SheafHom(E, F)` into the derived internal Hom `RSheafHom(E, F)`, using a supplied datum `D : DerivedInternalHom X`. It is obtained by augmenting the target to its chosen K-injective resolution `F ⟶ I`, applying the comparison there, and transporting back. By `strictlyPerfectHomComparison_isIso_iff`, for arbitrary `E`, invertibility is equivalent to the map `SheafHom(E, F) ⟶ SheafHom(E, I)` induced by the augmentation being a quasi-isomorphism. It holds if `F` is K-injective (the instance `isIso_strictlyPerfectHomComparison_of_isKInjective`), or, by `strictlyPerfectHomComparison_isIso`, if `E` has finitely many nonzero terms and each satisfies `IsFiniteFreeSummand`. The latter follows because internal Hom from such a source preserves target quasi-isomorphisms (`homMap_quasiIso_of_isFiniteFreeSummand`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JH](https://stacks.math.columbia.edu/tag/08JH) | `strictlyPerfectHomComparison_isIso` | representation by the finite direct-sum Hom complex |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
