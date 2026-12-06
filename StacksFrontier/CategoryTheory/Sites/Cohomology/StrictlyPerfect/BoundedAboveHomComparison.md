# Derived internal Hom from a bounded-above complex of finite-free summands

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.BoundedAboveHomComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site, let `E` be a complex of `O`-modules that is bounded above with every term satisfying `IsFiniteFreeSummand` (a direct summand of a finite free module), and let `F`, `G` vanish in degrees below a common bound `a`. `homMap_quasiIso_of_boundedAbove_isFiniteFreeSummand` proves that a quasi-isomorphism `f : F ⟶ G` induces a quasi-isomorphism `homMap X (𝟙 E) f` of internal Hom complexes `SheafHom(E, −)`. In each cohomology degree `n` only the stupid truncation `σ^{≥k}E` (with `k = a − n − 1`) contributes to the necessary adjacent degrees, because of the target lower bound. The truncation is bounded, so the bounded finite-free-summand invariance (`homMap_quasiIso_of_bounded`) applies to it, and two out of three in degree `n` transfers it to `E`.

`strictlyPerfectHomComparison_isIso_of_boundedAbove` assumes in addition a derived category and a chosen derived internal Hom `D : DerivedInternalHom X`; under the same hypotheses on `E` and `F` it shows that the canonical comparison `strictlyPerfectHomComparison X D E F` between the class of `SheafHom(E, F)` and `RSheafHom(E, F)` is an isomorphism. A termwise injective resolution of `F` with the same lower bound is K-injective, so the invariance result applies to its augmentation. Naturality of the chosen K-injective resolutions and quasi-isomorphism invariance between K-injective targets then transfer the result to the canonical comparison. The source need not be bounded below; the target lower bound is essential to the stated argument.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08I5](https://stacks.math.columbia.edu/tag/08I5) | `homMap_quasiIso_of_boundedAbove_isFiniteFreeSummand` | invariance of the internal Hom complex under quasi-isomorphism |
| [08I5](https://stacks.math.columbia.edu/tag/08I5) | `strictlyPerfectHomComparison_isIso_of_boundedAbove` | representation of derived internal Hom by the ordinary Hom complex |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/BoundedAboveHomComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
