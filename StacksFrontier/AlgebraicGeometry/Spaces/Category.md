# Fiber products of algebraic spaces

Module `StacksFrontier.AlgebraicGeometry.Spaces.Category`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Algebraic spaces over the fixed base and big fppf site form `AlgebraicGeometry.AlgebraicSpaces`, the full subcategory of the presheaf category cut out by `IsAlgebraicSpace`. By `isAlgebraicSpace_pullback`, the presheaf fiber product of two algebraic spaces over an algebraic space is again an algebraic space: sheaves are closed under limits, the diagonal is handled by `CategoryTheory.MorphismProperty.diag_pullback`, and a scheme atlas is obtained by taking the fiber product of the two chosen atlases over the common target. The target's representable diagonal ensures this atlas is representable; base change and composition give its surjective and étale properties.

`diag_pullback` says: in a category with a terminal object, binary products and pullbacks, if a property P is multiplicative and stable under base change and the absolute diagonals of X and Y lie in P, then so does the absolute diagonal of the fibre product of X and Y over Z, for every cospan X ⟶ Z ⟵ Y. It goes through `diag_iff_diagonal_terminal`, which compares the absolute diagonal with the relative diagonal over the terminal object.

`AlgebraicSpaces.fiberProduct` packages the fiber product as an algebraic space, and `AlgebraicSpaces.isPullback_fiberProduct` shows it has the fiber-product universal property in algebraic spaces, inherited from the presheaf pullback through the full subcategory inclusion; hence the instance `AlgebraicSpaces.hasPullback`.

The module docstring also announces results that are not in the file: that schemes are algebraic spaces, the category of spaces over a smaller base, helpers on initial objects, and an instance that the category has all fibre products (only the instance for each single cospan is here).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02X2](https://stacks.math.columbia.edu/tag/02X2) | `AlgebraicSpaces` | the category of algebraic spaces over the base |
| [02X2](https://stacks.math.columbia.edu/tag/02X2) | `isAlgebraicSpace_pullback` | algebraicity of the fibre product |
| [02X2](https://stacks.math.columbia.edu/tag/02X2) | `isPullback_fiberProduct` | universal property among algebraic spaces |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.2.7 | `surjectiveIsStableUnderComposition` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/Category.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 12 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
