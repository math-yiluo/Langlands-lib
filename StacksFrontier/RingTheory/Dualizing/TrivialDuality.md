# Derived coextension along a ring map

Module `StacksFrontier.RingTheory.Dualizing.TrivialDuality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map `f : A →+* B` (rings not necessarily commutative, in independent universes), coextension of scalars `Hom_A(B, −)` is right adjoint to restriction of scalars, which is exact. Modules are taken in `ModuleCat.{max v u u'}`.

## Main definitions and results

- `Dualizing.homotopyAdjunction`: an adjunction `F ⊣ G` of additive functors between abelian categories induces one between homotopy categories of complexes.
- `Dualizing.coextendScalars_hasPointwiseRightDerivedFunctor`: coextension along `f`, applied termwise on the homotopy category and followed by the localization, has a pointwise right derived functor with respect to quasi-isomorphisms, computed on K-injective resolutions.
- `Dualizing.derivedHom f : D(A) ⥤ D(B)`, the resulting total right derived functor `RHom_A(B, −)`.
- `Dualizing.restrictScalarsDerived_adj_derivedHom`: restriction of scalars induced on derived categories is left adjoint to `derivedHom f`.
- `Dualizing.derivedHomCommShift`: for commutative rings, the shift structure on `derivedHom f` obtained from that adjunction.
- `Dualizing.derivedHomCompIso` (Tag 0C0F): for commutative rings `A → B → C` in one universe, `derivedHom f ⋙ derivedHom g ≅ derivedHom (g.comp f)`, since both are right adjoint to the derived functor of restriction along the composite.
- `Dualizing.finite_of_restrictScalars_finite`: a `B`-module that is finite over `A` is finite over `B`.

For the adjunction, at each object a K-injective resolution is terminal among quasi-isomorphisms out of it, giving a cocone that computes the right derived value (`Dualizing.isTerminalUnderKInjective`, `Dualizing.coconeOfTerminalUnder_isRightDerivedValueAt`); restriction already inverts quasi-isomorphisms, giving a cone that computes its left derived value (`Dualizing.coneOfInvertedMorphisms`, `Dualizing.coneOfInvertedMorphisms_isLeftDerivedValueAt`). The general comparison of derived adjoints then applies.

The file also makes coextension additive and restriction exact as local instances.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C0F](https://stacks.math.columbia.edu/tag/0C0F) | `derivedHomCompIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TrivialDuality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
