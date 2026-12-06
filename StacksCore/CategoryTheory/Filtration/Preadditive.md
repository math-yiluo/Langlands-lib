# Zero morphisms, preadditivity and binary biproducts of filtered objects

Module `StacksCore.CategoryTheory.Filtration.Preadditive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a category and `I` an arbitrary index category. Write `Fil(C)` for `FilteredObject C I`.

- `FilteredObject.hasZeroMorphisms` gives `Fil(C)` zero morphisms whenever `C` has them. The zero morphism is zero both on the underlying object and at each filtration step.
- `FilteredObject.preadditive` makes `Fil(C)` preadditive when `C` is preadditive. Addition, negation, subtraction and multiplication by natural numbers or integers are computed on the underlying morphisms and pointwise on the filtrations. The group and bilinearity identities follow by extensionality on the underlying morphisms.
- If `C` is preadditive with binary biproducts, `FilteredObject.biprodObj A B` has underlying object `A.X ⊞ B.X` and filtration `FⁱA ⊞ FⁱB` at step `i`. The inclusions and projections of `biprodBicone` are defined componentwise. In `biprodBiconeIsBilimit`, the biproduct identity on the underlying objects gives the bilimit by extensionality, yielding `FilteredObject.hasBinaryBiproducts`.

The module docstring also describes a zero object, finite biproducts, the comparison with Mathlib's chosen biproduct `A ⊞ B` and the additivity of evaluation and of the forgetful functor; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0122](https://stacks.math.columbia.edu/tag/0122) | `preadditive` | (1) `Fil(𝒜)` is preadditive, for any preadditive `𝒜` and any index category |
| [0122](https://stacks.math.columbia.edu/tag/0122) | `hasBinaryBiproducts` | (1) direct sums `A ⊕ B` with `F^i(A ⊕ B) = F^iA ⊕ F^iB`, for any index category |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Filtration/Preadditive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 71 declarations of the source file 29 are kept. The 42 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
