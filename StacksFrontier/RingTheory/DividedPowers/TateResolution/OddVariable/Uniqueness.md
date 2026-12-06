# Determining divided powers on an odd-variable extension

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.OddVariable.Uniqueness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a strictly graded-commutative ℕ-graded `R`-algebra with divided powers `γ` on its positive even part, and `A⟨T⟩` its square-zero extension by a variable `T` of odd degree `d`.

- `oddPart` is the sum of the odd homogeneous pieces of `A`.
- `IsOddVariableDividedPowerExtension` says that a divided power structure `δ` on `A⟨T⟩` satisfies `δₙ(x) = γₙ(x)` on the image of the positive even part of `A`, for every `n`.

The rest of the file is private. An element of the positive even part of `A⟨T⟩` is `x + yT` with `x` positive even and `y ∈ oddPart`. For homogeneous odd `y`, `yT` is a product of two odd homogeneous elements, so the odd-product axiom gives `δₙ(yT) = 0` for `n > 1`; the addition formula and `(yT)² = 0` extend this to every `y ∈ oddPart`. Expanding `δₙ(x + yT)` by the addition formula then leaves two terms, so any compatible `δ` satisfies δₙ(x + yT) = γₙ(x) + γₙ₋₁(x)·y·T for `n ≠ 0` (`dpow_inclusion_add_oddFormula`), and two compatible structures are equal (`oddVariableDividedPowerStructure_unique`).

The file also defines the candidate operations `canonicalOddDpow`, given by this formula on the positive even part (with value 1 at `n = 0`) and by 0 off it, and proves the properties used to show in `OddVariable.Existence` that they form a divided power structure.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/OddVariable/Uniqueness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
