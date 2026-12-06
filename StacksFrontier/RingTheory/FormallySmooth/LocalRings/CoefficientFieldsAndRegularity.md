# Coefficient fields, power series and formal smoothness

Module `StacksFrontier.RingTheory.FormallySmooth.LocalRings.CoefficientFieldsAndRegularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `k` be a field and `A` a local `k`-algebra with residue field `κ`. Separability of `κ` over `k` is this library's `Algebra.StacksIsSeparableExtension`.

- `exists_residueField_algHom_section` (Tag 0C34): if `A` is complete for its maximal ideal and `κ` is separable over `k`, the residue map has a section by a `k`-algebra map (a coefficient field). Separability makes `κ` formally smooth over `k`, and the section is lifted through the quotients `A ⧸ 𝔪ⁿ` by completeness.
- `exists_algEquiv_mvPowerSeries_residueField` (Tag 0C35): if moreover `A` is regular, `A` is isomorphic as a `k`-algebra to `MvPowerSeries (Fin d) κ` with `d` the dimension of the cotangent space; the coefficient field makes `A` a `κ`-algebra and the structure theorem for complete regular local rings applies.
- `FormallySmoothDiscreteMaximalIdeal f`: a map `f : k →+* A` is formally smooth (`IsFormallySmooth`) for the discrete topology on `k` and the `𝔪`-adic topology on `A`.
- `isRegularLocalRing_of_isFormallySmooth_maximalIdeal` (Tag 07EI): a Noetherian local `k`-algebra for which `algebraMap k A` has this property is regular.
- `isFormallySmooth_maximalIdeal_of_isRegularLocalRing` (Tag 07EJ): a regular local `k`-algebra with `κ` separable over `k` has this property. The proof passes to the completion, which is regular with the same residue field, identifies it with a power series ring by 0C35, proves that power series ring formally smooth as the completion of a polynomial ring, and transfers formal smoothness back along the completion.

The module docstring also announces a comparison of smoothness at a prime with adic formal smoothness of the induced map of local rings; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C34](https://stacks.math.columbia.edu/tag/0C34) | `exists_residueField_algHom_section` |  |
| [0C35](https://stacks.math.columbia.edu/tag/0C35) | `exists_algEquiv_mvPowerSeries_residueField` |  |
| [07EI](https://stacks.math.columbia.edu/tag/07EI) | `isRegularLocalRing_of_isFormallySmooth_maximalIdeal` |  |
| [07EJ](https://stacks.math.columbia.edu/tag/07EJ) | `isFormallySmooth_maximalIdeal_of_isRegularLocalRing` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 19.5.4.4 | `exists_residueField_algHom_section` | special case |
| EGA | 0 19.6.4 | `exists_algEquiv_mvPowerSeries_residueField` | special case |
| EGA | 0 19.8.8 | `exists_algEquiv_mvPowerSeries_residueField` | (i), special case |
| EGA | 0 21.9.2 | `exists_algEquiv_mvPowerSeries_residueField` | special case |
| SGA | 1 II 5.6 | `exists_algEquiv_mvPowerSeries_residueField` | (iii) |
| EGA | 0 19.6.5 | `isRegularLocalRing_of_isFormallySmooth_maximalIdeal` | A regular (k'=k) |
| EGA | 0 22.5.8 | `isRegularLocalRing_of_isFormallySmooth_maximalIdeal` | a) ⇒ A regular |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/LocalRings/CoefficientFieldsAndRegularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 24 are kept. The 1 left out are not needed by the results for which the extract is made: `smoothAt_iff_formallySmoothNAdic_localization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
