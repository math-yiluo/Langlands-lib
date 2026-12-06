# The graded square-zero extension used for an odd variable

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.OddVariable.Extension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded `R`-algebra `A` and `d : ℕ`, the file builds the algebra `A⟨T⟩` of expressions `a + bT` with `T² = 0` and `T` of degree `d`.

- `signRingEquiv` is the involutive ring automorphism of `A` that multiplies the degree-`m` piece by `(-1) ^ (d * m)` and fixes the image of `R`. `TwistedModule` is `A` with left multiplication and with `a` acting on the right by multiplication by `signRingEquiv a`.
- `OddVariableExtension` is Mathlib's `TrivSqZeroExt A (TwistedModule Aᵢ d)`, an `R`-algebra, with `inclusion` (and `inclusionAlgHom`) the constant coefficients, `generator` the variable `T`, and `coefficients` the linear equivalence with `A × A`; `coefficients_mul` gives the product `(a, b)(a', b') = (aa', ab' + b·signRingEquiv a')`.
- `grade` puts `a + bT` in degree `m` when `a ∈ A_m` and `b ∈ A_{m-d}`, with `b = 0` for `m < d`. `gradeDecomposition` and `instGradedAlgebra` make this a graded algebra; the decomposition splits the two coefficients separately, shifting the second by `d`.
- `instIsStrictlyGradedComm`: if `A` is strictly graded-commutative, so is `A⟨T⟩`. The cross terms of a product are compared by the sign rule of `A` and the twist; for an odd homogeneous element they cancel in its square.

Everything holds for every `d : ℕ`; the divided powers on `A⟨T⟩`, which need `d` odd, are in other files. The module docstring lists `T² = 0` and the Koszul rule for the generator as main results; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PH](https://stacks.math.columbia.edu/tag/09PH) | `OddVariableExtension` | odd_variable_extension |
| [09PH](https://stacks.math.columbia.edu/tag/09PH) | `grade` | odd_variable_extension |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/OddVariable/Extension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 56 are kept. The 2 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.OddVariableExtension.generator_mul_inclusion`, `DividedPowers.TateResolution.OddVariableExtension.variable_sq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
