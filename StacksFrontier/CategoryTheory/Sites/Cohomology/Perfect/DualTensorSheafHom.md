# Tensoring with the dual of a perfect object computes derived Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.DualTensorSheafHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a perfect object K of D(O) on a ringed site X (universes pinned to one u, the standard derived category, and the sheafification and tensor assumptions of the file), set K^∨ = `derivedDual X K` = RSheafHom(K, O). `derivedDualTensorSheafHomIso` gives

M ⊗^L_O K^∨ ≅ RSheafHom_O(K, M)

for any object M of D(O). It applies the invertible tensor–Hom diagonal `derivedTensorHomDiagonal` for perfect K (`isIso_derivedTensorHomDiagonal_of_isPerfect`) at target O, then the derived tensor right unit isomorphism inside the target Hom. `canonicalRingedSiteDerivedTensorProduct` supplies the tensor packaging used for that unit. This composite isomorphism does not assert invertibility of the separately defined canonical map of the same type. The module docstring also announces naturality in M and in K and the identification of H⁰ of the tensor product with Hom_{D(O)}(K, M), which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JJ](https://stacks.math.columbia.edu/tag/08JJ) | `derivedDualTensorSheafHomIso` | the isomorphism M ⊗^L_O K^∨ ≅ RSheafHom_O(K, M) for perfect K; not the invertibility of the canonical map of Stacks 08JD, which is a different morphism of the same type |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualTensorSheafHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.comp_square_row`, `AlgebraicGeometry.RingedSite.derivedDualTensorGlobalSectionsEquiv`, `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso_naturality`, `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso_naturality_dual`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
