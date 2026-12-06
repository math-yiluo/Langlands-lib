# Rank-one dual bases, invertibility, and stalks

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOneLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a presheaf of commutative rings on a site `(C, J)` whose underlying ring presheaf is a sheaf, and L an `𝒪`-module sheaf, with rings and modules in the universe `max u v` for objects of `C` in `Type u` and morphisms in `Type v`. In `Stacks.SheafOfModules`, `DualBasisOne.ofTrivialization` turns an isomorphism `L|_U ≅ 𝒪|_U` on the slice site into a rank-one dual basis. Its generator is the image of 1 under the inverse isomorphism, and its dual coordinate is the forward isomorphism read as a section of the dual. On each slice object the inverse is linear and inverts the coordinate, so every section is its coordinate times the restricted generator and the coordinate of the generator is 1.

Under weak sheafification of abelian groups and the locally bijective characterization of the weak equivalences on each slice site, `exists_coversTop_dualBasisOne_of_isFiniteLocallyFreeOfRank_one` takes finite local freeness of rank one to the existence of a covering family carrying these bases. With the analogous sheafification assumptions on J itself, `Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one`, an instance, then proves invertibility using the dual evaluation criterion. This implication does not require local-ring stalks. The module docstring also announces a variant taking the rank hypothesis as an explicit argument and the identifications of the two restriction constructions; they are not in this file.

For an invertible module sheaf on a ringed space X, `module_invertible_grpStalk` says `L_x` is invertible over `𝒪_(X, x)`: a sheaf tensor inverse gives a tensor inverse on stalks by the stalk pairing. If every structure-sheaf stalk is local, `nonempty_grpStalk_linearEquiv` gives existence of `L_x ≃ 𝒪_(X, x)` as modules at each x, using triviality of invertible modules over local rings. The stalk assertion does not itself give trivializations on open neighborhoods.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8M](https://stacks.math.columbia.edu/tag/0B8M) | `isInvertible_of_isFiniteLocallyFreeOfRank_one` | locally free of rank one implies invertible |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOneLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 9 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one'`, `Stacks.SheafOfModules.over_obj_eq_ORestr`, `Stacks.SheafOfModules.over_val_eq_restrFun`, `Stacks.SheafOfModules.unit_over_val_eq_restrFun`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
