# Residue fields of cofiltered limits with affine transition maps

Module `StacksFrontier.AlgebraicGeometry.Limits.Descending.ResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be the limit of a cofiltered diagram of schemes Xᵢ with affine transition morphisms, indexed in the scheme universe, and write xᵢ for the image of a point x of X. `residueField_isColimit` states that κ(x) with the maps from the κ(xᵢ) is the filtered colimit in commutative rings. Its formulation takes a functor on the opposite index category equipped with isomorphisms to the stage residue fields and equalities identifying its arrows with the residue field maps. Every compatible family to a commutative ring then factors uniquely through κ(x).

To prove joint surjectivity, represent a residue class by a germ on the inverse image of an affine stage open and descend its section along the filtered colimit of the corresponding affine section rings. The maps from the stage residue fields into the limit residue field are injective, so the underlying filtered colimit criterion applies and reflects back to commutative rings.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CUG](https://stacks.math.columbia.edu/tag/0CUG) | `residueField_isColimit` | residue_fields |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/Descending/ResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
