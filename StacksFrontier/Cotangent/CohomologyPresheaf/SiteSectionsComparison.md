# Cohomology over an object as derived sections

Module `StacksFrontier.Cotangent.CohomologyPresheaf.SiteSectionsComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `J` be a Grothendieck topology on a small category `C` such that `Sheaf J Ab.{u}` has sheafification, `Ext` groups in universe `u` and injective resolutions. Sections over `U` are corepresented by the free abelian sheaf on `yoneda.obj U` (`ModuleComparison.freeSectionsSheaf J U`), so the upstream comparison of `Ext` out of a corepresenting object with right derived functors gives `nonempty_extFunctorObj_iso_rightDerived_sheafSections`: for every `p : ℕ`, the functor `Ext^p` out of that sheaf is isomorphic to the `p`-th right derived functor of sections over `U`.

`cohomologyIsoRightDerivedSections F p U : Sheaf.H' F p U ≅ (((sheafSections J Ab).obj (op U)).rightDerived p).obj F` evaluates a chosen such isomorphism at an abelian sheaf `F`. Only existence is proved, so the isomorphism is a choice, with no compatibility in degree zero claimed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Cotangent/CohomologyPresheaf/SiteSectionsComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
