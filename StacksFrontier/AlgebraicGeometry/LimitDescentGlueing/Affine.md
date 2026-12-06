# Descending an affine scheme of finite presentation to a stage

Module `StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be the limit of a cofiltered diagram of affine schemes Sᵢ with affine transition maps, indexed in the scheme universe. For X affine and f : X → S locally of finite presentation, `AlgebraicGeometry.exists_isPullback_of_isAffine_of_isLimit` gives an affine scheme Xᵢ locally of finite presentation over some Sᵢ and identifies X with its pullback to S by a cartesian square. A projection to a stage makes S affine. Global sections identify its coordinate ring with the filtered colimit of the stage rings. Finite presentation descends the corresponding algebra to a stage in a pushout of rings; applying Spec and transporting along the affine identifications gives the square. The versions with free index universes and over a directed preorder, announced in the module docstring, are not in this file.

The result is the affine case of Stacks Project Tag 01ZM part (1) and of the essential-surjectivity half of Tag 0EY1; the ring step is Tag 05N9 part (1).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LimitDescent.exists_model_of_locallyOfFinitePresentation_of_isAffine`, `AlgebraicGeometry.exists_isPullback_of_isAffine_of_isLimit_of_initiallySmall`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 6 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
