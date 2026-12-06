# Nested restriction of modules on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.NestedRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space with all universes equal, U an open subset of X, V an open subset of X|_U, and W the image of V in X.

- `siteRestrictAdjunction X U`: restriction of modules to X|_U is left adjoint to the direct image along the inclusion X|_U → X.
- `range_ofRestrict_comp_ofRestrict`: the composite of the inclusions (X|_U)|_V → X|_U → X has image W.
- `nestedOpenIso X U V`: the isomorphism of ringed spaces (X|_U)|_V ≅ X|_W, obtained from two open immersions with the same image; `nestedOpenIso_hom_fac` shows that it is compatible with the inclusions into X.
- `nestedRestrictionModulesIso`: restricting modules to U, then to V, then transporting along `nestedOpenIso` by the equivalence `moduleEquivOfIso`, is isomorphic to restricting to W. `nestedRestrictionComplexIso` applies it termwise: for a complex K of 𝒪_X-modules, transporting `restrictComplex (restrictComplex K U) V` along the equivalence gives a complex isomorphic to `restrictComplex K W`.

Both sides of `nestedRestrictionModulesIso` are left adjoints, so it comes from an isomorphism of their right adjoints (`leftAdjointIsoOfRightIso`, for abstract categories). On the right, `nestedRestrictionRightIso` composes the three direct images into the direct image of a composite, which `nestedOpenIso_hom_fac` identifies with the inclusion of W. The file cites Tag 08CB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/NestedRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
