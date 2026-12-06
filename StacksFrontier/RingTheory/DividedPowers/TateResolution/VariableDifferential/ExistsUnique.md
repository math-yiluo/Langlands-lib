# Unique extensions of graded derivations through one variable

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.VariableDifferential.ExistsUnique`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a strictly graded-commutative ℕ-graded algebra over a commutative ring `R`, with divided powers `γ` on the positive-even part, and `dA` an `R`-linear graded derivation of degree −1 compatible with `γ`. For `d > 0` and `f ∈ A_{d−1}`, `existsUnique_gradedDerivation_oddVariableExtension` (odd `d`) and `existsUnique_gradedDerivation_evenVariableAlgebra` (even `d`) give a unique `R`-linear graded derivation `D` of the extension by one variable `T` of degree `d` that extends `dA`, has `D(T) = f`, and is compatible with the extension's divided powers.

The witnesses are `oddExtensionDifferential` and `evenPolynomialDifferential`. In the odd case Leibniz determines the value on `aT`; in the even case divided-power compatibility determines `D(T⁽ⁿ⁾)`, and Leibniz then treats coefficient multiples. For the even existence proof the divided-power identity on monomials extends to sums by the addition formula. Neither theorem assumes `dA² = 0` or that `f` is a cycle, and neither asserts `D² = 0`; the square-zero versions that the docstrings mention are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PM](https://stacks.math.columbia.edu/tag/09PM) | `existsUnique_gradedDerivation_oddVariableExtension` | odd variable, as a graded derivation |
| [09PM](https://stacks.math.columbia.edu/tag/09PM) | `existsUnique_gradedDerivation_evenVariableAlgebra` | even variable, as a graded derivation |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/VariableDifferential/ExistsUnique.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.existsUnique_differential_evenVariableAlgebra`, `DividedPowers.TateResolution.existsUnique_differential_oddVariableExtension`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
