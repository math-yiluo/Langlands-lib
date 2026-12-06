# Finite standard open coverings of a prime spectrum

Module `StacksFrontier.AlgebraicGeometry.Scheme.Zariski.StandardOpenCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`PrimeSpectrum.IsStandardOpenCover f g` for g : Fin n → R, with R a commutative ring, means D(f) = ⋃ⱼ D(gⱼ). `IsStandardOpenCoverOfSpectrum` is the case f = 1.

For a commutative semiring R, `PrimeSpectrum.exists_finite_basicOpen_refinement` starts from a family Uᵢ of opens with D(f) ⊆ ⋃ᵢ Uᵢ and produces finitely many gⱼ whose D(gⱼ) have union D(f), each contained in a designated Uᵢ. The basis of standard opens supplies refinements inside D(f) ∩ Uᵢ, and quasi-compactness yields the finite subcover. The input opens need not themselves be standard.

The module docstring also announces a unit-ideal criterion for a standard open to be covered by standard opens and a divisibility criterion for containment of standard opens; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01HT](https://stacks.math.columbia.edu/tag/01HT) | `IsStandardOpenCover` | part (2) |
| [01HT](https://stacks.math.columbia.edu/tag/01HT) | `IsStandardOpenCoverOfSpectrum` | part (1) |
| [01HS](https://stacks.math.columbia.edu/tag/01HS) | `exists_finite_basicOpen_refinement` | finite_standard_refinement |
| [01HS](https://stacks.math.columbia.edu/tag/01HS) | `PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit` | invertible_on_smaller_open |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.3.2 | `PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit` | (a) ⇔ (f) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/Zariski/StandardOpenCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `PrimeSpectrum.basicOpen_le_iSup_iff_span_algebraMap_eq_top`, `PrimeSpectrum.exists_pow_eq_mul_of_basicOpen_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
