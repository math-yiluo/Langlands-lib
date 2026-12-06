# Divided powers in a strictly graded-commutative algebra

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an R-algebra (A a ring, R commutative) graded by submodules 𝒜 i, i ∈ ℕ. All names are in `DividedPowers.TateResolution`.

- `evenPart 𝒜` and `positiveEvenPart 𝒜` are the suprema of the 𝒜 (2d) and of the 𝒜 (2(d+1)). `evenPart_mul_positiveEvenPart`: the product of an even and a positive even element is positive even.
- `IsStrictlyGradedComm 𝒜` (class): x y = (−1)^(ij) y x for x ∈ 𝒜 i, y ∈ 𝒜 j, and x² = 0 for x of odd degree. Under it, `evenPart_mul_comm` says that even elements are central; the Koszul sign is 1 on homogeneous pieces and the rest follows by decomposition.
- `DividedPowerStructure 𝒜` is a family `dpow : ℕ → A → A`, zero outside the positive even part, with γ₀ = 1 and γ₁ = id there, γₙ positive even for n ≠ 0, γₙ(𝒜 (2d)) ⊆ 𝒜 (2nd), γₙ(x)γₘ(x) = binom(n+m, n) γₙ₊ₘ(x), γₙ(xy) = xⁿγₙ(y) for x even and n ≠ 0, γₙ(xy) = 0 for x, y odd homogeneous and n > 1, the convolution formula for γₙ(x + y), and γₙ(γₘ(x)) = (nm)!/(n!(m!)ⁿ) · γₙₘ(x) for m, n ≠ 0. `DividedPowerStructure.ext`: a structure is determined by `dpow`. `dpow_mem_evenPart`: every γₙ(x) of a positive even x is even.
- `IsCompatibleWithDifferential γ d` (class), for an R-linear map d : A → A: d(γₙ(x)) = d(x)γₙ₋₁(x) for x positive even and n ≠ 0. No other differential graded algebra axiom is part of it.

The module docstring also lists a restriction of the operations to the positive even part, its zero extension, an extensionality criterion on that part and a characterisation of compatibility with a differential; the file does not contain these.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PG](https://stacks.math.columbia.edu/tag/09PG) | `DividedPowerStructure` |  |
| [09PJ](https://stacks.math.columbia.edu/tag/09PJ) | `IsCompatibleWithDifferential` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VII 2.1 | `IsStrictlyGradedComm` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 29 are kept. The 8 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.DividedPowerStructure.coe_dpowOnPositive`, `DividedPowers.TateResolution.DividedPowerStructure.dpowOnPositive`, `DividedPowers.TateResolution.DividedPowerStructure.dpowZeroExtension`, `DividedPowers.TateResolution.DividedPowerStructure.dpowZeroExtension_of_mem`, `DividedPowers.TateResolution.DividedPowerStructure.dpowZeroExtension_of_not_mem`, `DividedPowers.TateResolution.DividedPowerStructure.dpow_eq_dpowZeroExtension`, `DividedPowers.TateResolution.DividedPowerStructure.ext_on_positive`, `DividedPowers.TateResolution.isCompatibleWithDifferential_iff`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
