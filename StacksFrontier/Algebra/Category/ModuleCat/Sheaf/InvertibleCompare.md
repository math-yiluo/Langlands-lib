# Two spellings of an invertible sheaf of modules agree

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a commutative ring presheaf whose underlying ring presheaf satisfies the sheaf condition, and `L` a sheaf of `O`-modules in the ring universe. For an endofunctor of these sheaves, `Stacks.SheafOfModules.tensorLeftUniversalEquiv` identifies the two versions of the universal property of left tensoring by `L`: it transports the natural maps from the presheaf tensor products and their bijectivity on morphisms into any sheaf.

`Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry` identifies the invertibility predicates `Stacks.SheafOfModules.IsInvertible` and `AlgebraicGeometry.SheafOfModules.IsInvertible` by keeping the same equivalence of module sheaves and transferring its universal property. The directions `Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry` and `Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry` are not typeclass instances. In the library `AlgebraicGeometry.SheafOfModules.IsInvertible` and `AlgebraicGeometry.SheafOfModules.TensorLeftUniversal` are abbreviations of the `Stacks` ones, so these comparisons hold by unfolding, although the module docstring speaks of two formalisations.

Stacks Project, Tag 01CS.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleCompare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
