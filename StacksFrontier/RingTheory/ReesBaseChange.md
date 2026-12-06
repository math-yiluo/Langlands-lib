# Base change of Rees algebras

Module `StacksFrontier.RingTheory.ReesBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the namespace `Stacks.Blowup`, let `φ : A → B` be a homomorphism of commutative rings, `J` an ideal of `A` and `K` an ideal of `B` with `J.map φ = K`. Applying `φ` to coefficients sends the Rees algebra `A[Jt]` into `B[Kt]` (`polynomial_map_mem_reesAlgebra`); `reesRingMap` is this homomorphism and `reesGradedMap` the same map as a homomorphism of graded rings for `reesGrading`. `reesAlgMap` is the `A`-algebra version for an algebra `B`, and `reesBaseChange : B ⊗[A] A[Jt] → B[Kt]` the induced `B`-algebra map, sending `b ⊗ g` to `b` times the coefficientwise image of `g` (`coe_reesBaseChange_tmul`).

- `reesBaseChange_surjective`: the comparison is surjective, with no flatness: monomials with coefficient in `Kⁿ` are images of those with coefficient in `Jⁿ`, since extension commutes with ideal powers.
- `reesBaseChange_mem_reesGrading` and `exists_baseChange_eq_of_mem_reesGrading`: the degree-`n` piece of the base-changed grading maps onto the degree-`n` piece of `B[Kt]`; `reesBaseChangeGradedHom` is the graded comparison.
- `reesBaseChange_injective`: for `B` flat over `A` the comparison is injective, by embedding the source into `B[X]` through the base change of the inclusion `A[Jt] ⊆ A[X]`.
- For `B` flat: `reesBaseChangeEquiv` is the resulting ring isomorphism, `reesBaseChangeGradedHomSymm` its inverse as a graded map, and `reesBaseChangeGradedHomSymm_comp`, `reesBaseChangeGradedHom_comp` say the two graded maps are mutually inverse.
- `irrelevant_le_reesBaseChangeGradedHom` and `irrelevant_le_reesBaseChangeGradedHomSymm`: the irrelevant-ideal conditions for the comparison and its inverse.

The module docstring also announces functoriality of `reesGradedMap` in `φ`; this file does not contain those lemmas.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/ReesBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 28 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Blowup.reesGradedMap_comp`, `Stacks.Blowup.reesGradedMap_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
