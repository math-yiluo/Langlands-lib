# The Leray comparison and its criterion on K-injective complexes

Module `StacksFrontier.AlgebraicGeometry.DerivedGlobalSectionsPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Spec A`, `pushforwardGlobalSectionsOverIso` identifies ordinary `A`-linear global sections with pushforward followed by global sections on the base. `baseLerayUnit` composes this identification with the units for derived global sections on the base and for derived pushforward. The universal property of derived global sections on `X` gives `baseLerayComparison`, the natural map from derived global sections on `X` to derived pushforward followed by derived global sections on the base. Its defining factorization through the unit is `baseLerayComparison_fac`.

`isIso_baseLerayComparison_iff` says this comparison is invertible precisely when the base derived-global-sections unit is invertible at the termwise pushforward of every K-injective complex on `X`. Indeed, both the derived-global-sections unit on `X` and the derived-pushforward unit are already invertible on K-injectives (`isIso_baseLerayUnit_app_iff` is the resulting pointwise statement), and K-injectives suffice to test a natural transformation on the derived category. This is a criterion for the Leray isomorphism, not a proof that the criterion always holds. The derived categories are the locally small models. The module docstring also announces invertibility for a morphism with exact pullback and the resulting natural isomorphism; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedGlobalSectionsPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.baseLerayComparison_ext`, `AlgebraicGeometry.derivedGlobalSectionsOverIsoDerivedPushforward`, `AlgebraicGeometry.isIso_baseLerayComparison_of_isKInjective_pushforward`, `AlgebraicGeometry.isIso_baseLerayComparison_of_preservesFiniteLimits_pullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
