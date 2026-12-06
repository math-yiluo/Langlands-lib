# The Rees algebra of a quasi-coherent ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebraSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal-sheaf data `I` on an arbitrary scheme `X`, `reesGradedAlgebra` constructs the graded Rees algebra sheaf ⨁ₙ Iⁿ (n ≥ 0) of [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG). For a nonnegative degree `n`, the homogeneous piece is the kernel of the map from the structure sheaf to the direct image of the structure sheaf of the closed subscheme cut out by Iⁿ. Negative pieces are zero (`reesPiece_negative_isZero`), and every homogeneous piece is quasi-coherent (`reesPiece_isQuasicoherent`; quasi-coherence of the kernel is Tag 01R8). On an affine open `U`, taking sections of the kernel identifies it with I(U)ⁿ.

To define multiplication on an arbitrary open, take the product in the ambient ring of functions. It lies in the desired kernel because it does so on the affine basis; the target sheaf detects the resulting zero section locally. The unit is obtained in the same way in degree zero, from the section `1`. The maps of nonnegative pieces into the ambient ring are injective on sections. Thus commutativity, associativity, the unit laws, and compatibility with restriction are checked in the ambient commutative rings; if a factor is of negative degree the product is zero. The identities `reesMultiplication_comm`, `reesMultiplication_assoc`, `reesMultiplication_one_left` and `reesMultiplication_one_right` are stated with `HEq`, since the two sides lie in pieces of propositionally equal degree.

`reesAlgebraData` packages the algebra with the affine identifications and their compatibility with scalars, multiplication, unit, and restriction, as required by the structure `ReesAlgebraData`; `exists_reesAlgebraData` records that such a datum exists. `reesSituation` turns it into the input for relative Proj. No affineness, quasi-compactness, or Noetherian hypothesis on `X` is required.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `exists_reesAlgebraData` | Rees algebra sheaf |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 78 declarations of the source file 77 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Blowup.reesPieceAmbient_cast`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
