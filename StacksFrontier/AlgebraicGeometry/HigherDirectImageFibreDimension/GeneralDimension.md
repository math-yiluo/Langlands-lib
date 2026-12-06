# Fibre-dimension vanishing over an affine scheme

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageFibreDimension.GeneralDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The declarations live in the namespace `Stacks.AlgebraicGeometry.FibreDimension`; schemes are in `Scheme.{u}` and `d : ℕ`.

`topologicalKrullDim_fiber_comp_iso_le`: if every fibre of `h : X₀ ⟶ Y₀` satisfies `topologicalKrullDim (h.fiber s) ≤ d` and `e : Y₀ ≅ Y₁`, then every fibre of `h ≫ e.hom` satisfies the same bound, the fibre over `s` being homeomorphic to the fibre of `h` over `e.inv s`.

`isZero_rightDerived_moduleGlobalSections_of_affine_base`: let `g : X₀ ⟶ Y₀` be proper with `Y₀` affine and locally Noetherian, and every fibre of dimension at most `d`. For a coherent `F : X₀.Modules` and `p : ℕ` with `d < p`, the `p`-th right derived functor of the global sections functor `moduleGlobalSections X₀` vanishes at `F`, that is `Hᵖ(X₀, F) = 0`. The proof composes `g` with `Y₀ ≅ Spec Γ(Y₀, ⊤)` and applies the corresponding statement over the spectrum of a Noetherian ring.

The vanishing of the stalks `(Rᵖ f_* F)_y` for `p > d` at a point `y` whose fibre has dimension at most `d` [Stacks, Tag 02V7] is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageFibreDimension/GeneralDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FibreDimension.isZero_stalk_rightDerivedPlus_of_fiber_dimension_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
