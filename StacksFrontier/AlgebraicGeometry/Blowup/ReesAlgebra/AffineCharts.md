# Affine charts of a blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.AffineCharts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be ideal sheaf data on a scheme `X`, `U` an affine open and `a ∈ I(U)`; write `R = Γ(X, U)`. `reesDegreeOne I U a` is `a` as a degree-one element of the graded ring of local sections of the Rees algebra over `U`, and `reesToBase` is the ring map from that graded ring to `R`, given in degree `n` by the identification of the degree-`n` piece with `I(U)ⁿ`. `affineBlowupStandardOpenIso` identifies `Spec R[I(U)/a]`, the spectrum of the affine blowup algebra, with the standard open `D₊` of `reesDegreeOne I U a` in the projective spectrum over `U`. By `affineBlowupStandardOpenIso_over` its structure morphism to `U` is `Spec` of `R → R[I(U)/a]` followed by the identification of `Spec R` with `U`, and by `affineBlowupStandardOpenIso_fraction` the quotient of the degree-one elements of `b` and `a` goes to the fraction `b / a`.

The ring isomorphism is `reesToAffineBlowupEquiv`. `reesToLocalization` sends a homogeneous fraction `x / fⁿ`, with `f` the degree-one element of `a`, to `reesToBase x / aⁿ` in `R[1/a]`. Its corestriction `reesToAffineBlowup` to the affine blowup algebra is surjective, since every element of `I(U)ⁿ` lifts to degree `n`, and injective: an equality in `R[1/a]` gives a homogeneous relation after multiplying by a power of `a`, and `reesToBase` is injective on each homogeneous piece (`reesToBase_injective_on_grade`).

By `blownUpAffine_chart_cover` these standard opens, mapped into the blowup by the chart over `U`, cover the preimage of `U` under the blowup morphism. A homogeneous prime containing all degree-one elements contains every element of positive degree (`rees_homogeneous_mem_ideal`), hence the irrelevant ideal, so it is not a point of `Proj`. The identification of that preimage with the local projective spectrum, `Stacks.RelativeProj.Situation.relativeProjChart_isPullback`, is taken from another file, although the module docstring lists it among the main results.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0804](https://stacks.math.columbia.edu/tag/0804) | `affineBlowupStandardOpenIso` | affine blowup algebra chart |
| [0804](https://stacks.math.columbia.edu/tag/0804) | `affineBlowupStandardOpenIso_over` | affine blowup chart over the base |
| [0804](https://stacks.math.columbia.edu/tag/0804) | `affineBlowupStandardOpenIso_fraction` | canonical affine blowup fractions |
| [0804](https://stacks.math.columbia.edu/tag/0804) | `blownUpAffine_chart_cover` | affine chart covering |
| [0804](https://stacks.math.columbia.edu/tag/0804) | `Stacks.RelativeProj.Situation.relativeProjChart_isPullback` | canonical local projective-spectrum identification |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebra/AffineCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
