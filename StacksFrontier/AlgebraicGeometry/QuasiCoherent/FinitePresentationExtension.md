# Extending finitely presented modules with a map on an open subscheme

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.FinitePresentationExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated scheme X, a quasi-compact open U ⊆ X, a quasi-coherent module F on X, and a finitely presented G on U with φ : G ⟶ F|_U, `exists_finitePresentation_extension_of_hom` gives a finitely presented G' on X, a map φ' : G' ⟶ F, and an isomorphism G'|_U ≅ G identifying the restriction of φ' with φ.

The construction first extends the input map quasi-coherently, then replaces its domain by a finitely presented model agreeing on U. On affine opens, finite generation permits finite relations to be lifted so as to recover the required restriction; induction over a finite affine cover extends the finite-presentation locus, and finite presentation of a quasi-coherent module is local on `X` (`isFinitePresentation_of_isOpenCover`, by fpqc descent). `exists_finitePresentation_epi_isIso_restrict_of_epi` is the additional epimorphism case: given an epimorphism from a finitely presented module onto F, and finite presentation of F|_U, there is a finitely presented epimorphic model restricting to an isomorphism on U. The general extension formula does not require φ to be injective or surjective and gives no such condition on φ'.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PI](https://stacks.math.columbia.edu/tag/01PI) | `exists_finitePresentation_extension_of_hom` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.4.8 | `exists_finitePresentation_extension_of_hom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/FinitePresentationExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
