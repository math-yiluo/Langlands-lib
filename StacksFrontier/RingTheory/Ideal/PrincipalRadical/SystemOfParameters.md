# Perturbing a parameter pair in dimension two

Module `StacksFrontier.RingTheory.Ideal.PrincipalRadical.SystemOfParameters`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_isSystemOfParameters_pair_add_of_avoids_minimalPrimes`: let R be a Noetherian local ring with `ringKrullDim R = 2`, and f an element of the maximal ideal 𝔪 lying in no minimal prime. There is `g ∈ 𝔪` such that `[f, g]` is a system of parameters, and an N such that for every `h ∈ 𝔪^N` the pair `[f + h, g]` is again a system of parameters and `R ⧸ (f + h, g)` has the same length as `R ⧸ (f, g)`.

The completion by g is the case of dimension two of the extension of f to a system of parameters. For the perturbation, N is chosen with `𝔪^(N-1) ⊆ (f, g)`, so that `h = a·f + b·g` with `a ∈ 𝔪`; since `1 + a` is a unit, `(f + h, g)` is the same ideal as `(f, g)`.

The module docstring also announces the extension and perturbation statements in arbitrary dimension; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BWV](https://stacks.math.columbia.edu/tag/0BWV) | `exists_isSystemOfParameters_pair_add_of_avoids_minimalPrimes` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.2.5 | `exists_isSystemOfParameters_of_ringKrullDim_eq` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/PrincipalRadical/SystemOfParameters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `exists_isSystemOfParameters_cons_of_avoids_minimalPrimes`, `exists_isSystemOfParameters_cons_stable_under_add_of_avoids_minimalPrimes`, `radical_ofList_map_pow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
