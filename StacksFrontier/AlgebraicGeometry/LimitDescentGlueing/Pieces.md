# Descending finitely many affine pieces to a common stage

Module `StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Pieces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`baseChangeTransition_fst_isPullback`: for T' ⟶ T over a scheme B and X over B, the comparison of the base changes T' ×_B X and T ×_B X is a cartesian square over T' ⟶ T.

In the rest, S is the vertex of a limit cone over a cofiltered diagram of schemes with affine transitions. `LimitDescent.exists_isOpen_model_of_initiallySmall` lets the index category lie in other universes, under `LocallySmall.{u}` and `InitiallySmall.{u}`. Given X ⟶ S exhibited as the base change of p : Y ⟶ Sᵢ, a quasi-compact open of X is the inverse image of a quasi-compact open of the base change of Y to some later stage, with a new cartesian square compatible with the old one.

The remaining results have the index category in the scheme universe. `exists_isPullback_of_isAffine_of_isAffineOpen` assumes quasi-separated stages and an affine X locally of finite presentation over S with image in an affine open V. It gives an affine open Vᵢ of a stage with inverse image V and an affine Xᵢ locally of finite presentation over Vᵢ whose base change is X. The proof descends V first and applies the affine case over affine stages to the diagram of the inverse images of Vᵢ in later stages.

`exists_finite_isAffineOpen_cover` gives, for a morphism with quasi-compact source, a finite affine open cover of the source whose members map into affine opens of the target. `exists_isPullback_baseChange_of_isAffineOpen` transports such an affine model over an affine open Vᵢ to the inverse image of Vᵢ at any later stage, by base change along the restricted transition map.

`LimitDescent.exists_stage_isAffineModels` assumes quasi-separated stages and X quasi-compact and locally of finite presentation over S. It gives one stage, a finite affine open cover of X, and for each member an affine model locally of finite presentation over an affine open of that stage. The members are descended separately and moved to a common stage by cofilteredness. The models are not glued here.

The descent of a quasi-compact open of a base change without a given model, announced in the module docstring, is not in this file. The file presents its results as the first half of the proof of Stacks Project Tag 01ZM part (1) and of the essential-surjectivity half of Tag 0EY1, and also cites Tags 01Z4 (for the descent of opens) and 01YZ.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.8.2 | `exists_isPullback_of_isAffine_of_isAffineOpen` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/Pieces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isPullback_of_isOpen_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
