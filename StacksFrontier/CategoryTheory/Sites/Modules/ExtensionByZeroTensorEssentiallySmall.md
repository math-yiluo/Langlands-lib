# Tensor and extension by zero on an essentially small site

Module `StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroTensorEssentiallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site with commutative structure sheaf `O`, objects in a universe `c` and morphisms, rings and modules in `u`, essentially `u`-small, with weak abelian sheafification whose inverted maps are the locally bijective ones on the site and on the slice over an object `U`. For a sheaf of `O`-modules `F`, `restrictionTensorIso` is a natural isomorphism in the sheaf of `O|_U`-modules `G` between `extendByZero X U G ⊗ F` and `extendByZero X U (G ⊗ F|_U)`, where `extendByZero` is Mathlib's sheaf-level pullback along `Over.forget U` (`sliceSheafTensorRight` is the tensor on the slice).

The proof works on presheaves. `presheafExtendByZeroIsoExtension` identifies the presheaf-level left adjoint of restriction, `presheafExtendByZero`, with the library's direct-sum model of extension, by uniqueness of left adjoints, and that model commutes with tensoring. `tensorSheafificationIso` (built from `tensorLeftIsoSheafTensorRight` and `sheafifyModules`) shows that tensoring on the right commutes with sheafification, and Mathlib's comparison of sheafification with pullback transfers the presheaf isomorphism to the sheaf functors.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0E8I](https://stacks.math.columbia.edu/tag/0E8I) | `restrictionTensorIso` | for a site essentially u-small, objects in Type c, morphisms and modules in u |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 5.1.1 | `extendByZero` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroTensorEssentiallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
