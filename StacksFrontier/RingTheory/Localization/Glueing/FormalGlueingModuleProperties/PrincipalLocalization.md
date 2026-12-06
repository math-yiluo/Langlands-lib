# Formal glueing along a single principal localization

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingModuleProperties.PrincipalLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a map of commutative rings and `f ∈ R`. `FormalGlueing.principalLocalizationMap R S f` is the induced map `R[1/f] → S[1/f]`, and `FormalGlueing.PrincipalModuleGlueingData R S f` is the categorical pullback of extension of scalars along `S → S[1/f]` and along `R[1/f] → S[1/f]`: an `S`-module, an `R[1/f]`-module and an `S[1/f]`-linear isomorphism between their scalar extensions to `S[1/f]`.

`FormalGlueing.exists_canonicalModuleGlueingEquivalence` (Stacks 05ES): if `S` is flat over `R` and `R/(f) → S/fS` is bijective, there is a natural isomorphism between the two composites of extension of scalars from `R`-modules to `S[1/f]`-modules, sending `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`, such that the induced functor from `R`-modules to this categorical pullback is an equivalence.

The proof specializes the formal glueing theorem for a finite family, `FormalGlueing.canonicalFunctor_sections_areQuasiInverse`, to the one-element family `(f)`, and compares the pullback with the category of glueing data for that family by a fully faithful functor, so that the canonical functor to the pullback is an equivalence.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05ES](https://stacks.math.columbia.edu/tag/05ES) | `exists_canonicalModuleGlueingEquivalence` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingModuleProperties/PrincipalLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
