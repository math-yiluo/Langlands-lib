# Integral closure in finite products and finite presentation under restriction

Module `StacksFrontier.RingTheory.IntegralClosure.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsIntegralClosure.pi_iff` takes a finite family of commutative ring maps Rᵢ → Sᵢ and candidate closure maps S′ᵢ → Sᵢ. The product of the S′ᵢ is an integral closure of the product of the Rᵢ in the product of the Sᵢ exactly when each S′ᵢ is the corresponding closure. `IsIntegralClosure` asserts injectivity and identifies the range of the closure map with the integral elements. The proof uses coordinatewise integrality and tests the implication back to a single factor on elements supported at one index.

For a finite, finitely presented commutative R-algebra S and an S-module M with compatible R-action, `Module.FinitePresentation.restrictScalars_iff` states that M is finitely presented over R if and only if it is finitely presented over S. The forward implication needs only finiteness of S over R: use the surjection `S ⊗[R] M → M` and finite generation of its kernel over R, hence over S. The reverse implication uses that a finite finitely presented algebra is finitely presented as a module and transitivity of module finite presentation.

Comments in the file name the Mathlib theorems that now carry Tags 00PQ, 02JJ, 02JK, 02JM and 00GN; the tables list them, with the references to EGA and SGA attached to them. The module docstrings of the file also describe the transitivity of integral closure and a scaling lemma for integrality (Tag 00PV); neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0564](https://stacks.math.columbia.edu/tag/0564) | `restrictScalars_iff` |  |
| [0CY9](https://stacks.math.columbia.edu/tag/0CY9) | `IsIntegralClosure.pi_iff` |  |
| [00PQ](https://stacks.math.columbia.edu/tag/00PQ) | `RingHom.isIntegralElem_leadingCoeff_mul` | scaling by the leading coefficient makes an element integral |
| [00PQ](https://stacks.math.columbia.edu/tag/00PQ) | `RingHom.isIntegralElem_zero` | the degenerate case, where the top coefficient vanishes |
| [02JJ](https://stacks.math.columbia.edu/tag/02JJ) | `Algebra.finite_iff_isIntegral_and_finiteType` | finite = integral + finite type |
| [02JK](https://stacks.math.columbia.edu/tag/02JK) | `Algebra.IsIntegral.tensorProduct` | (1) |
| [02JK](https://stacks.math.columbia.edu/tag/02JK) | `Module.Finite.base_change` | (2) |
| [02JM](https://stacks.math.columbia.edu/tag/02JM) | `RingHom.IsIntegral.tower_top` | (1) |
| [02JM](https://stacks.math.columbia.edu/tag/02JM) | `RingHom.Finite.of_comp_finite` | (2) |
| [00GN](https://stacks.math.columbia.edu/tag/00GN) | `RingHom.IsIntegral.trans` | integrality is stable under composition |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.0.5 | `Algebra.finite_iff_isIntegral_and_finiteType` |  |
| EGA | II 6.1.2 | `Algebra.finite_iff_isIntegral_and_finiteType` | more general |
| EGA | II 6.1.5 | `Algebra.IsIntegral.tensorProduct` | (iii), integral, affine |
| SGA | 1 III 1.4 | `Module.Finite.base_change` | partial |
| EGA | III 2.6.2.1 | `Module.Finite.base_change` | special case |
| EGA | II 6.1.5 | `Module.Finite.base_change` | (iii), finite, affine |
| EGA | II 6.1.5 | `RingHom.IsIntegral.tower_top` | (v), special case |
| EGA | II 6.1.5 | `RingHom.IsIntegral.trans` | (ii), integral, affine |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/IntegralClosure/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 8 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
