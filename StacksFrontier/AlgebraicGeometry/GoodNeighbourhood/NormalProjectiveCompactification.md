# Normal projective compactification over a field

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.NormalProjectiveCompactification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine normal scheme `X` with `p : X ⟶ Spec k` locally of finite type over a field, `exists_isOpenImmersion_isProjectiveMorphism_isNormal` gives an open immersion `j : X ⟶ Xbar` into a normal scheme and an H-projective morphism `pbar : Xbar ⟶ Spec k` with `j ≫ pbar = p`. If `X` is integral, so is `Xbar`.

The proof first takes a quasi-compact immersion into projective space and normalizes that projective space in `X`. The resulting morphism to projective space is finite by the Nagata property. It is therefore projective, and projectivity of the composite upgrades to H-projectivity because the affine base has ample structure sheaf. Here H-projectivity means a factorization by a closed immersion into a projective space over the base.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 21.14.4 | `exists_isOpenImmersion_isProjectiveMorphism_isNormal` | Compactification step |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/NormalProjectiveCompactification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
