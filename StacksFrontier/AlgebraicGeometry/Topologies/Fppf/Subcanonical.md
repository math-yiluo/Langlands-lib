# Sheafhood of pullbacks formed in presheaves

Module `StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Subcanonical`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a Grothendieck site J with a coefficient category admitting pullbacks, `CategoryTheory.Presheaf.isSheaf_pullback` says that if X, Y, Z are sheaves then the presheaf pullback of X → Z ← Y is a sheaf. Form the pullback in sheaves and transport its sheaf condition through the comparison isomorphism from preservation of pullbacks by the inclusion. No subcanonicity hypothesis is used or concluded by this theorem: the module docstring announces that the big fppf site and its slices are subcanonical, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/Fppf/Subcanonical.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BigFppfOver.isSheaf_pullback_yoneda_obj`, `AlgebraicGeometry.BigFppfOver.isSheaf_yoneda_obj`, `AlgebraicGeometry.BigFppfOver.subcanonical_topology`, `AlgebraicGeometry.BigFppfSite.exists_mem_precoverage_factorsThruAlong`, `AlgebraicGeometry.BigFppfSite.isSheaf_yoneda_obj`, `AlgebraicGeometry.BigFppfSite.subcanonical_topology`, `CategoryTheory.Functor.yonedaMapIso`, `CategoryTheory.Functor.yonedaMapIso_hom`, `CategoryTheory.Precoverage.subcanonical_toGrothendieck_of_fullyFaithful`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
