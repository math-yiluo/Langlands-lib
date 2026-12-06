# Multiplication by a section modulo the preceding ones

Module `StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularIdealSheaves`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space X, global sections f₀, …, fₙ₋₁ of its structure sheaf and i < n, `precedingIdeal` assigns to an open U the ideal of sections that near each point of U are a finite combination ∑ aⱼ fⱼ with j < i (the imported `IsLocallyInPrecedingIdeal`); `precedingIdeal_res` says that restriction preserves it. `quotientPresheaf` and `quotientPreMap` are the sectionwise quotient, which need not be a sheaf, and its projection; `additivePresheaf` is the underlying presheaf of abelian groups of a sheaf of commutative rings.

`RegularSequenceMultiplicationData` bundles these ideals, a sheaf of commutative rings `quotientSheaf` standing for 𝒪_X/(f₀, …, fᵢ₋₁), ring maps `quotientMap` from 𝒪_X(U) that commute with restriction, are locally surjective and have kernel exactly the preceding ideal, and an endomorphism `multiplication` of its additive presheaf sending the image of s to the image of fᵢ·s. `regularSequenceMultiplication` constructs it by lifting the sectionwise quotient to the universe max u v with `commRingULiftFunctor` and sheafifying. The sheafification unit gives local lifts, and its local injectivity identifies the kernel with the preceding ideal, because membership in that ideal is local. The quotient map commutes with restriction, which makes the multiplication natural.

`sheafifyLocallySurjectiveWide` and `sheafifyLocallyInjectiveWide` are public instances: the sheafification unit of a presheaf on a site, valued in a concrete category whose objects have underlying types in `Type (max u v w)`, is locally surjective and locally injective, under Mathlib's sheafification hypotheses on that category and its forgetful functor.

The construction takes arbitrary fⱼ, not a proof of regularity, and asserts neither injectivity of the multiplication nor properness of the generated ideal. Nothing shows that the fields determine the quotient sheaf up to isomorphism, and `multiplication` is a morphism of presheaves of abelian groups, not of modules.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0639](https://stacks.math.columbia.edu/tag/0639) | `regularSequenceMultiplication` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/RegularIdealSheaves.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
