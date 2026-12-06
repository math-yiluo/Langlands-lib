# The long exact cohomology sequence over an open of a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.FilteredColimits.ModuleCohomologyDeltaFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : Type u` be a topological space, `R` a `RingCat.{u}`-valued sheaf on it, with sheafification and `WEqualsLocallyBijective` for abelian groups, and U an open of X. The file makes Hⁿ(U, −) = `Hfunctor R U n` on sheaves of 𝒪_X-modules into a cohomological δ-functor, so that these right derived functors get connecting maps and long exact sequences.

- `sectionsCorepresenting R U` is the 𝒪_X-module obtained by sheafifying the extension of scalars to 𝒪_X of the free abelian presheaf on `yoneda.obj U`.
- `sectionsCorepresentation R U` is a natural isomorphism F(U) ≅ Hom(`sectionsCorepresenting R U`, F) of functors to abelian groups, composed of the corepresentation of sections of abelian sheaves and the adjunction for sheafified extension of scalars.
- `cohomologyDeltaFunctor R U`, a `DeltaFunctor (SheafOfModules.{u} R) AddCommGrpCat.{u}`, transports the δ-functor structure of Ext(`sectionsCorepresenting R U`, −) along that isomorphism; its degree-n component is `Hfunctor R U n` by definition.

All universes are equal. The module docstring also announces that this δ-functor is universal (Tag 010S); the file does not prove it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/ModuleCohomologyDeltaFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.ModuleDelta.cohomologyDeltaFunctor_functor`, `Stacks.Cohomology.ModuleDelta.cohomologyDeltaFunctor_isUniversal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
