# First-root and cotangent tests for geometric regularity

Module `StacksFrontier.RingTheory.GeometricallyRegular.PurelyInseparableCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `k` have prime characteristic `p` and `A` be a commutative Noetherian local `k`-algebra with residue field `κ`. `geometricallyRegular_tfae` (Stacks 07E5) equates geometric regularity of `A` over `k` with each of the following:

- regularity of `A ⊗[k] k'` for each finite intermediate field `k'` of the perfect closure of `k` with `k'ᵖ ⊆ k`;
- regularity of `A` and injectivity of `Algebra.H1Cotangent.map k A κ κ : H₁(L_{κ/k}) → H₁(L_{κ/A})`;
- regularity of `A` and injectivity of `Ω[k/𝔽_p] ⊗[k] κ → Ω[A/𝔽_p] ⊗[A] κ`.

`isLocalRing_of_isIntegral_of_injective_comap` shows that an integral extension of a local ring with injective map on spectra is local; `isLocalRing_tensorProduct_of_isPurelyInseparable` applies it to purely inseparable base change, using the homeomorphism on spectra for such extensions. The proof compares embedding dimensions using the first cotangent homology, whose residue-field term for `A` is finite by `finite_h1Cotangent_residueField`. Comparison of the cotangent exact sequences over the perfect prime field identifies the two injectivity tests. If all finite first-root tests hold, regularity forces the relevant cotangent connecting map to remain injective on every finite field of this type; every finite relation in the differential test is detected at one of those extensions.

The module docstring also announces a flatness result for lifts of a differential basis of the residue field; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07E5](https://stacks.math.columbia.edu/tag/07E5) | `geometricallyRegular_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 22.5.8 | `geometricallyRegular_tfae` | b) ⇔ b'), char p |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyRegular/PurelyInseparableCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 32 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
