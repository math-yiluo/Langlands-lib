# Exact sequences for symmetric powers of module sheaves

Module `StacksFrontier.AlgebraicGeometry.SymmetricSituation.PowerExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M₂ ⟶ M₁ ⟶ M ⟶ 0 be an exact presentation of module sheaves on a site with a commutative ring sheaf and abelian-group sheafification compatible with local bijectivity. For k ≥ 0 and n = k + 1, `exact_and_epi_symmetricPresentationShortComplex` gives exactness of M₂ ⊗ Symᵏ M₁ ⟶ Symⁿ M₁ ⟶ Symⁿ M ⟶ 0. The first arrow multiplies by the image in degree one; the second is induced by M₁ ⟶ M. Exactness at the middle term is `exact_symmetricPresentationShortComplex`; epimorphy of the second arrow is `epi_descComp_app_symmetric` of another file.

The proof uses the cokernel of the presheaf map rather than assuming the sheaf presentation is sectionwise exact. The lemma `exact_symmetricMulPresheaf_shortComplex` applies the algebraic symmetric-power sequence in each section, and `cokernelSheafifyIso` identifies the sheafified cokernel with M. Exact sheafification, `symmetricCokernelPieceIso` and the compatibility of multiplication with `symmetricTensorSheafifyHom` transfer exactness to the sequence of sheaf tensor products. The argument needs a comparison map on the first term, not an isomorphism there: enlarging its source cannot shrink its image. The theorem treats symmetric powers only.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CJ](https://stacks.math.columbia.edu/tag/01CJ) | `exact_and_epi_symmetricPresentationShortComplex` | symmetric powers |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 VII 3.6.1 | `exact_symmetricPresentationShortComplex` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricSituation/PowerExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
