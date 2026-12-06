# Finitely many components locally on a smooth source

Module `StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.IrreducibleComponents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.finite_irreducibleComponents_of_smooth` assumes that every quasi-compact open of Y has finitely many irreducible components. If `f : X ⟶ Y` is smooth, every quasi-compact open of X also has finitely many irreducible components.

The proof uses flatness and local finite type of a smooth morphism and applies `finite_irreducibleComponents_of_flat_locallyOfFiniteType` of `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero`; the module docstring lists that flat version among its main results, but it is not declared in this file. The finiteness condition concerns components of each quasi-compact open as a space in its own right, not global finiteness of the components of X.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/SingularLocus/IrreducibleComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
