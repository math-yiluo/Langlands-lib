# Graded Rees cohomology and relative spectrum

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.CohomologyGradedReesBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I ⊆ A` be an ideal, `X → Spec A` a scheme over `Spec A`, `ℐ = I·𝒪_X`, `B = ⨁_{n ≥ 0} Iⁿ`, and `M` a graded module over `𝓑 = ⨁_{n ≥ 0} ℐⁿ`. If the negative pieces of `M` are zero objects, `natIntSumEquiv` identifies the `ℕ`- and `ℤ`-indexed direct sums of the `Hᵖ(X, Mₙ)`. Restriction to nonnegative indices is inverse to inclusion, since cohomology sends zero objects to zero. `gradedCohomologySumModuleRees` transports the graded action to the `ℤ`-indexed sum.

`reesRelativeSpec` is the relative spectrum `X' = Spec_X(𝓑)` of the quasi-coherent algebra `𝓑`, affine over `X`; the identification `π_* 𝒪_{X'} ≅ 𝓑` announced in the module docstring is not in this file. When all pieces are quasi-coherent and the negative ones vanish, `reesBaseChangeModule` gives a quasi-coherent module `F'` on `X'`, and `reesBaseChangeModuleIso` identifies its direct image with the total module `⨁ₙ Mₙ`, by the relative affine equivalence. Graded finite type implies finite type of the total module; properness over Noetherian `A` gives local Noetherianness of `X` and of `X'`.

Under Noetherianity of `A`, properness of `X → Spec A`, and the piece and finite-type hypotheses above, `isCohomologyReesFiniteOfGradedModule_of_baseChange` proves finiteness of the nonnegative sum over `B`, given any scheme `Y` with a proper `f' : Y → Spec B`, a coherent `𝒪_Y`-module `G`, and a supplied `B`-linear equivalence of the `ℤ`-indexed sum with `Hᵖ(Y, G)`. Proper cohomology finiteness and transport through the sum equivalence prove the result. The variant `isCohomologyReesFiniteOfGradedModule_of_closedImmersion` obtains properness from a closed immersion into `Spec B ×_{Spec A} X`; it still requires the comparison.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 XII 4.2 | `reesRelativeSpec` | partial |
| EGA | III 4.3.4 | `isProper_comp_pullbackFst_of_isClosedImmersion` | more general |
| EGA | III 3.3.2 | `gradedCohomologySumModuleRees` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/CohomologyGradedReesBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 32 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.reesRelativeSpecIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
