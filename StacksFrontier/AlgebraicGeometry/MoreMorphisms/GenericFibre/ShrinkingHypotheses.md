# Shrinking statements for irreducible components

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingHypotheses`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IrreducibleComponentsLowerBoundAfterShrinking` is the proposition that for a finite-type scheme morphism with a generic point of the base, a generic fibre component count equal to n gives a nonempty base open on which the component count is at least n. The count in the proposition is `Set.ncard` of the irreducible components.

`GeometricallyIrreducibleAfterShrinking` is the proposition that for a finite-type morphism over an irreducible base, geometric irreducibility of the fibre over a generic point gives a nonempty open of the base on which the restricted morphism is geometrically irreducible. These are definitions of propositions, not proofs of them; they state the conclusions of Tag 0554 and Tag 0559 respectively, with finite type expressed by `LocallyOfFiniteType` and `QuasiCompact`. The module docstring calls both tags not yet available in the library; the theorems `irreducibleComponentsLowerBoundAfterShrinking` and `geometricallyIrreducibleAfterShrinking` of other files now prove the two propositions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ShrinkingHypotheses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
