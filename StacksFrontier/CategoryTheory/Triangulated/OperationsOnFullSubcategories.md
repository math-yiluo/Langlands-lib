# Iterated extensions, retracts and bounds on support

Module `StacksFrontier.CategoryTheory.Triangulated.OperationsOnFullSubcategories`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

By `retractClosure_extensionProductIter_isClosedUnderBinaryProducts_and_add`, for an object property closed under binary products in a triangulated category, the retract closures of its iterated extension products are closed under isomorphisms, binary products and retracts, and the retract closure after extending between levels n and m is the level n+m+1, with n counting extension steps. By `DerivedCategory.prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X`, in the derived category of an abelian category and for a ≤ b, an object supported in degrees [a,b] belongs to the retract closure of the corresponding (b−a)-step tower of single-degree objects if each cohomology object there is a retract of an object in the binary-product closure of E. The same conclusion holds for a strictly supported complex under the analogous condition on its terms. Canonical and stupid truncations provide the respective towers.

A separate support result, `Functor.isZero_obj_shift_of_retractClosure_extensionProductIter`, starts with a homological functor vanishing on shifts of each E-object outside [a,b]. Allowing shifted generators indexed over [c,d], then binary products, extensions and retracts, gives vanishing outside [a+c,b+d] in the theorem’s shift convention. Exactness on shifted distinguished triangles prevents further growth of the interval. The file also defines the set-level finite-sum, summand and extension operations `add`, `smd` and `starOp`, and the predicate `ClosedUnderDirectSums`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FX4](https://stacks.math.columbia.edu/tag/0FX4) | `retractClosure_extensionProductIter_isClosedUnderBinaryProducts_and_add` |  |
| [0FX7](https://stacks.math.columbia.edu/tag/0FX7) | `prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X` |  |
| [0FX8](https://stacks.math.columbia.edu/tag/0FX8) | `isZero_obj_shift_of_retractClosure_extensionProductIter` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/OperationsOnFullSubcategories.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 40 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
