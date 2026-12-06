# Recovering a quasi-coherent algebra from its relative spectrum

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecEssSurj.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent algebra sheaf A, `pushforwardAlgebraIso` identifies the direct image of the structure sheaf of its relative spectrum, as an algebra over the base, with A. Over each affine chart, the inverse image of the base open is the spectrum of the algebra of sections there, whose global functions recover that algebra (`sectionsIso`). These identifications commute with restrictions on the affine basis and therefore assemble to a sheaf isomorphism (`pushforwardSheafIso`). Compatibility with the structure map upgrades it to an isomorphism of algebra sheaves.

The module docstring also announces the essential surjectivity of the pushforward functor and the resulting anti-equivalence between schemes affine over the base and quasi-coherent algebras; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01LX](https://stacks.math.columbia.edu/tag/01LX) | `pushforwardAlgebraIso` | universal_map_iso |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 4.2 | `pushforwardAlgebraIso` | A ≅ π_*O_Spec(A) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecEssSurj/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 22 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.affineQuasicoherentEquivalence`, `Stacks.AffineAlgebraEquivalence.essSurj_affineQuasicoherentPushforwardFunctor`, `Stacks.AffineAlgebraEquivalence.pushforwardIsoOfEquivalence`, `Stacks.AffineAlgebraEquivalence.pushforwardIsoOfEquivalence_naturality`, `Stacks.AffineAlgebraEquivalence.sectionsIso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
