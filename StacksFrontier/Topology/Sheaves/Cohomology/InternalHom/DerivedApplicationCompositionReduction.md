# The application morphism against a whiskering

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedApplicationCompositionReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, with `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, the sheaf tensor product additive in each variable and the total tensor complexes existing (carried as instance arguments). Write Φ_{A,B,M} : (A ⟶ RSheafHom(B, M)) ≃ (A ⊗^L B ⟶ M) for the tensor-Hom bijection `derivedSheafHomTensorEquiv` on D(𝒪_X) (Tag 08DI) and ε_{B,M} for the application morphism `derivedSheafHomCounit` (Tag 08J8).

`derivedSheafHomTensorEquiv_dinaturality` is the dinaturality of Φ in the internal-Hom variable: for v : B' ⟶ B and y : A ⟶ RSheafHom(B, M),

  (1_A ⊗ v) ≫ Φ_{A,B,M}(y) = Φ_{A,B',M}(y ≫ RSheafHom(v, M)).

It is the ringed-site statement `RingedSite.derivedCurryHomEquiv_dinaturality` read along `ringedSite Rc`. `derivedSheafHomCounit_whiskerLeft_eq` is its case y = 1: (1 ⊗ v) ≫ ε_{B,M} = Φ_{RSheafHom(B,M),B',M}(RSheafHom(v, M)).

The module docstring describes a reduction of the compatibility (C) of the composition morphism (Tag 0A8V) with application to an equation (C′) without the application morphism, and lists further results; the file contains only the two statements above. Nothing in it carries a Stacks tag.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationCompositionReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedSheafHomComposition_structureSheafMiddle_whiskerRight_comp_counit_of_transpose`, `Stacks.SheafOfModules.derivedSheafHomComposition_whiskerRight_comp_derivedSheafHomCounit_of_transpose`, `Stacks.SheafOfModules.derivedSheafHomCounit_whiskerLeft_eq'`, `Stacks.SheafOfModules.derivedSheafHomCounit_whiskerRight_eq'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
