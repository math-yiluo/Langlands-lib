# Embedding an affine blowup into projective space

Module `StacksFrontier.AlgebraicGeometry.Blowup.ProjectiveSpaceEmbedding`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be an ideal of a commutative ring `R` and `x : Fin m → R` a family of elements of `I`. The graded ring map `reesPresentation I x hx`, from `R[T₀, …, T_{m-1}]` graded by total degree to the Rees algebra `⨁ₙ Iⁿ`, sends `Tᵢ` to `xᵢ` in degree one; read in `R[X]`, it sends a homogeneous polynomial `p` of degree `n` to `Xⁿ · p(x)` (`coe_reesPresentation_apply`). If the `xᵢ` generate `I`, every element of `Iⁿ` is such a value, so the map is surjective in each degree (`surjective_gradedAddHom_reesPresentation`) and, by the homogeneous decomposition, surjective (`surjective_reesPresentation`).

For a generating family, `blowUpSpecToProjSpace` is the induced morphism from the blowup `blowUpSpec I` of `Spec R` to `Proj R[T₀, …, T_{m-1}]`, and the instance `isClosedImmersion_blowUpSpecToProjSpace` makes it a closed immersion, since the presentation is surjective. `blowUpSpecToProjSpace_comp_projSpaceToSpec` shows that it lies over `Spec R`, where `projSpaceToSpec` is the structure morphism of the projective space: the degree-zero part of the presentation is the identity of `R` under the two identifications (`gradedZeroRingHom_reesPresentation_comp_gradeZeroEquiv`). The grading of the polynomial ring by total degree is a local instance.

The module docstring also announces the case of a regular local ring of dimension two, whose blowup in the maximal ideal is a closed subscheme of the projective line; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VII 3.5 | `reesPresentation` | partial |
| SGA | 6 VII 3.5 | `surjective_gradedAddHom_reesPresentation` | Surjectivity of O_X[T_1 |
| EGA | IV 19.4.11 | `blowUpSpecToProjSpace` | (i), special case |
| EGA | IV 19.4.11 | `isClosedImmersion_blowUpSpecToProjSpace` | (i), special case |
| SGA | 6 VII 1.8 | `isClosedImmersion_blowUpSpecToProjSpace` | Affine, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ProjectiveSpaceEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 14 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Blowup.exists_isClosedImmersion_blowUpSpec_maximalIdeal`, `Stacks.Blowup.exists_range_eq_maximalIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
