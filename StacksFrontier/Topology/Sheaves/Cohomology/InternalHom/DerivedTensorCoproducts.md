# The derived tensor product commutes with direct sums

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedTensorCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that K ⊗^L − preserves coproducts, first in the derived category of a monoidal abelian category and then for modules on a ringed site.

## Main results

- `Localization.preservesColimitsOfShape_of_lifting`: if G : D ⥤ D lifts F ⋙ L along a localization functor L : C ⥤ D, C has J-indexed coproducts, and L and F preserve them, then G preserves them.
- In `CochainComplex.KFlatMonoidal`, A is an abelian monoidal category with the hypotheses on its tensor product and on graded objects that make complexes monoidal, and K-flatness is for `curriedTensor A`. `homotopyTensorLeftIso` is the isomorphism [P] ⊗ [L] ≅ [P ⊗ L] in K(A), natural in L. For a K-flat complex P (with a derived category and a braiding on complexes), `tensorLeft_comp_Q_inverts` shows that Q ∘ (P ⊗ −) inverts quasi-isomorphisms, `derivedTensorLeftLift` is the induced functor on D(A) (`liftingDerivedTensorLeftLift`, `derivedTensorLeftLiftHomotopyIso`), and `derivedTensorLeftLiftIso` identifies it with tensoring with the class of P in the localized structure `derivedLocalizedTensor`, assuming that `kFlatQ` is a localization; `derivedLocalizedTensorLiftingObj` and `derivedTensorLeftLiftKFlatLifting` are the lifting data used. `preservesColimitsOfShape_derivedLocalizedTensor_obj_Q` concludes that this tensoring preserves J-indexed coproducts when Comp(A) has them and Q and P ⊗ − preserve them.
- `preservesColimitsOfShape_tensorLeft`: if every complex receives a quasi-isomorphism from a K-flat complex (`hres`), Comp(A) has J-indexed coproducts, Q preserves them and every P ⊗ − on complexes preserves them, then for every K in D(A) with the monoidal structure `derivedMonoidal A hres`, K ⊗ − preserves J-indexed coproducts. K is replaced by a K-flat resolution.
- `Stacks.SheafOfModules.DerivedMonoidal.preservesColimitsOfShape_derivedTensorLeft`: for a sheaf of commutative rings R on a small site in universe u, with sheafification and `WEqualsLocallyBijective` for abelian sheaves, and for any derived category of R-modules, K ⊗^L − preserves coproducts indexed by a type in universe u. P ⊗ − preserves colimits as a left adjoint (to the internal Hom of complexes), and Q preserves coproducts by `Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts`.

## Watch for

Only the left variable K ⊗^L − is treated. The module docstring speaks of a ringed space, of both variables and of the coproduct cofan; the file holds no statement on a ringed space, and its final namespace `Stacks.Cohomology.MonoidalDerived` contains no declaration.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 12 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.MonoidalDerived.isColimit_tensorLeft_mapCocone`, `Stacks.Cohomology.MonoidalDerived.preservesCoproducts_derivedTensorLeft`, `Stacks.Cohomology.MonoidalDerived.preservesCoproducts_derivedTensorRight`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
