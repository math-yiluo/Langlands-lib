# Generic constancy of the geometric irreducible-component count

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricComponentCountConstant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume the two spreading inputs for a lower bound on numbers of irreducible components (`IrreducibleComponentsLowerBoundAfterShrinking`, the conclusion of Tag 0554) and for geometric irreducibility (`GeometricallyIrreducibleAfterShrinking`, the conclusion of Tag 0559). For a quasi-compact locally finite-type morphism and any base point, `AlgebraicGeometry.exists_open_geometricIrreducibleComponentCount_eq` gives a nonempty open of its closure on which the number of geometric irreducible components of the fibres (`geometricIrreducibleComponentCount`, valued in `ℕ∞`) is constant. This is Tag 055A granted those two inputs. The proof works on the reduced closure, passes to a finite étale cover of a nonempty open whose generic fibre has geometrically irreducible components, and spreads their closures to a cover of nearby fibres by geometrically irreducible subsets. The cover gives the upper bound, and the lower-bound input gives equality. The two spreading assertions are hypotheses.

The file also proves `AlgebraicGeometry.geometricallyIrreducible_fiber_comp_of_pullback`: `j ≫ f` has geometrically irreducible fibre over `η` when the base change of `j` to the fibre of `f` over `η` does.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricComponentCountConstant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
