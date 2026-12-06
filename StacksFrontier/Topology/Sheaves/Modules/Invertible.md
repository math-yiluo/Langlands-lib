# Invertible and trivial module sheaves

Module `StacksFrontier.Topology.Sheaves.Modules.Invertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of commutative rings on a site whose underlying presheaf of rings is a sheaf. In `AlgebraicGeometry.SheafOfModules`, `IsInvertible O hO L` says that L is invertible: some functor M ↦ L ⊗ M with the universal property `TensorLeftUniversal` (each value receives the sectionwise tensor presheaf universally among maps to sheaves) is an equivalence. Both names abbreviate the library's definitions in `Stacks.SheafOfModules`, and the predicate needs no sheafification on the site.

Under `HasWeakSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat`, `tensorLeftFunctorUniversal` gives the universal property for the library's sheafified tensor functor, `isInvertible_iff_tensorLeftFunctor_isEquivalence` shows that L is invertible exactly when that functor is an equivalence, and the instance `tensorLeftFunctor_isEquivalence` provides the equivalence for invertible L. All three restate results of the library under these names.

`IsTrivial` asks for an isomorphism L ≅ O with O as a module over itself (Tag 01CS). Ring and module sections share a universe, independent of the site's. The tensor bifunctor that the module docstring lists among its definitions is defined in an imported file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CS](https://stacks.math.columbia.edu/tag/01CS) | `IsTrivial` | trivial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
