# Quasi-coherent cohomology above the fibre dimension

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageFibreDimension.GeneralDimensionQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AlgebraicGeometry.FibreDimension.isZero_rightDerivedPlus_moduleGlobalSections_of_affine_base_of_isQuasicoherent`: let `g : X₀ ⟶ Y₀` be a proper morphism in `Scheme.{u}` with `Y₀` affine and locally Noetherian, `X₀` quasi-compact and quasi-separated, and every fibre satisfying `topologicalKrullDim (g.fiber s) ≤ d` for some `d : ℕ`. For a quasi-coherent `F : X₀.Modules` and `p : ℕ` with `d < p`, the object `((moduleGlobalSections X₀).rightDerivedPlus p).obj F`, that is `Hᵖ(X₀, F)`, is zero.

A quasi-coherent module on `X₀` is a filtered colimit of modules of finite presentation, cohomology commutes with that colimit, and each such module is coherent because `X₀` is locally Noetherian, so the coherent case over an affine base applies.

The vanishing of the stalks `(Rᵖ f_* F)_y` for `p > d`, where `f` is proper onto a locally Noetherian base, `F` is quasi-coherent and the fibre over `y` has dimension at most `d` [Stacks, Tag 0E7D], is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageFibreDimension/GeneralDimensionQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FibreDimension.isZero_stalk_rightDerivedPlus_of_fiber_dimension_le_of_isQuasicoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
