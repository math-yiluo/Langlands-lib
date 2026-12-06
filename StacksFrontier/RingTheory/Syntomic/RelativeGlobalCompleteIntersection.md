# Syntomicity of a relative global complete intersection

Module `StacksFrontier.RingTheory.Syntomic.RelativeGlobalCompleteIntersection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative `R`-algebra `S`, `Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection` proves that `S` is syntomic over `R` when it is a relative global complete intersection (the class `Algebra.StacksIsRelativeGlobalCompleteIntersection`, a presentation `S = R[x₁, …, xₙ]∕(f₁, …, f_c)` with every nonempty fibre of dimension n − c). A finite presentation supplies finite presentation. `Algebra.Presentation.IsRelativeGlobalCompleteIntersection.isGlobalCompleteIntersection_fiber` shows that every fibre `κ(p) ⊗_R S` is a global complete intersection over `κ(p)`, presented by the base-changed presentation; a global complete intersection is a local complete intersection. The notion of global complete intersection also allows the zero ring.

For flatness, `Algebra.Generators.localizationAtPrimeAlgEquiv` expresses `S_𝔮`, for any presentation `S = R[xᵢ]∕I`, as `R[xᵢ]_𝔮'∕I·R[xᵢ]_𝔮'` with 𝔮' the prime corresponding to 𝔮 (built from the map `Algebra.Generators.toLocalizationQuotient`). `Algebra.Presentation.flat_localization_atPrime` applies the flatness of the successive quotients by the relations ([Stacks 00SV](https://stacks.math.columbia.edu/tag/00SV)) to the full list of relations in this model. Flatness of `S` is then tested at the maximal ideals. The definition is [Stacks 00SP](https://stacks.math.columbia.edu/tag/00SP).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00SW](https://stacks.math.columbia.edu/tag/00SW) | `Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection` | Stated for the class `Algebra.IsRelativeGlobalCompleteIntersection R S` and concluding `Algebra.Syntomic R S`: flatness, finite presentation and local complete intersection fibres, the three clauses of Definition 00SL. Flatness is the clause the source's proof singles out as needing an argument. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Syntomic/RelativeGlobalCompleteIntersection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
