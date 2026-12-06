# The telescope sequence of a property-(P) filtration

Module `StacksFrontier.Algebra.DifferentialGraded.Telescope`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P be a lawful right DG module over a DG algebra A over a commutative ring, with a `PropertyPFiltration` F₀P ⊆ F₁P ⊆ ⋯. Write S = ⨁_{i ≥ 0} FᵢP (`telescopeObj`), jᵢ : FᵢP → S for the summand inclusions and tᵢ : FᵢP → Fᵢ₊₁P for the stage inclusions. The linear maps `telescopeAlphaFun` and `telescopeBetaFun` are given by α(jᵢ x) = jᵢ x − jᵢ₊₁(tᵢ x) and β(jᵢ x) = x ∈ P. `Stacks.DifferentialGraded.DGModule.admissible_ses_of_propertyP` (Tag 09KL) proves that S is lawful (`telescopeObj_isLawful`) and that these maps underlie DG maps forming an admissible short exact sequence 0 → S → S → P → 0.

Injectivity of α (`telescopeAlphaFun_injective`) follows recursively from the coordinates starting at zero, and surjectivity of β (`telescopeBetaFun_surjective`) is exhaustiveness. Modulo the image of α, finite sums can be moved to any common larger stage; if the sum maps to zero in P, its representative in that stage vanishes by injectivity of the stage embedding. This gives `telescope_exact`. Graded retractions of the stage inclusions define a retraction of α recursively on summands (`telescopeRetrR`, used in `telescopeAlpha_admissibleMono`); exactness and this retraction then yield a graded section of β (`telescopeBeta_admissibleEpi`). The asserted splittings are graded, not necessarily DG.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KL](https://stacks.math.columbia.edu/tag/09KL) | `admissible_ses_of_propertyP` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Telescope.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
