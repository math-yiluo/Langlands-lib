# The algebra of an even divided power variable

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an R-algebra (A a ring, R commutative). `DividedPowers.TateResolution.EvenVariableAlgebra A` is the algebra of finite sums Σ aₙT⁽ⁿ⁾ with aₙ ∈ A, stored as a family `coeff : ℕ →₀ A`; names below are in its namespace. `monomial n a` is aT⁽ⁿ⁾, and `mul` is determined by `monomial_mul_monomial`: aT⁽ⁿ⁾ · bT⁽ᵐ⁾ = binom(n+m, n)(ab)T⁽ⁿ⁺ᵐ⁾. Associativity comes from the identity binom(n+m, n)·binom(n+m+k, n+m) = binom(m+k, m)·binom(n+m+k, n). The ring is an R-algebra through `coeffEmbedding`, a ↦ aT⁽⁰⁾ (`coeffAlgHom`).

For a grading 𝒜 of A and a degree d, `grade 𝒜 d m` consists of the x whose coefficient at n lies in 𝒜 (m − nd) when nd ≤ m and is zero otherwise (`mem_grade_iff`). These pieces form a graded monoid (`gradedMonoid`) and, when 𝒜 is a `GradedAlgebra`, an internal grading (`gradedAlgebra`). If 𝒜 is strictly graded commutative and d is even (`Fact (Even d)`), so is the new grading (`strictlyGradedComm`): the sign of a product of monomials is that of their coefficients, since nd is even, and an element of odd degree has coefficients of odd degree, which square to zero and anticommute, so its square vanishes. Divided powers on this algebra are not constructed in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `EvenVariableAlgebra` | even_variable_algebra |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `mul` | even_variable_algebra |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `grade` | even_variable_algebra |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `gradedAlgebra` | even_variable_algebra |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `strictlyGradedComm` | even_variable_algebra |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 61 declarations of the source file 59 are kept. The 2 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.EvenVariableAlgebra.coeffEmbedding_injective`, `DividedPowers.TateResolution.EvenVariableAlgebra.monomial_injective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
