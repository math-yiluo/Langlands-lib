# Acyclicity of a complex of sheaves of modules on stalks over the stalk ring

Module `StacksFrontier.Topology.Sheaves.Modules.StalkAcyclic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a sheaf of rings on a topological space X. For a cochain complex K of sheaves of 𝒪-modules indexed by ℤ, write Kₓ for the complex of 𝒪ₓ-modules obtained by applying the stalk functor at x degreewise.

`stalkFunctor_additive` makes the stalk functor additive, which is needed to apply it to complexes; it follows from its preservation of colimits, since preserving binary coproducts gives preservation of binary biproducts. `exact_stalk_sc_iff_stalkShortComplex_exact` says that the degree i short complex of Kₓ is exact if and only if the stalk at x of the degree i short complex of K, taken in abelian groups, is: the second is the image of the first under the faithful exact forgetful functor. Combined with the stalk criterion for exactness in abelian groups (Tag 01AG), this gives `exactAt_iff_forall_stalk_exactAt` (K is exact in degree i if and only if every Kₓ is) and `acyclic_iff_forall_stalk_acyclic` (K is acyclic if and only if every Kₓ is).

The module docstring also lists a stalk criterion for isomorphisms and for quasi-isomorphisms (Tag 08TL), which this file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/StalkAcyclic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 4 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.isIso_homologyMap_iff_forall_stalk`, `AlgebraicGeometry.SheafOfModules.isIso_iff_forall_isIso_stalkFunctor_map`, `AlgebraicGeometry.SheafOfModules.quasiIsoAt_iff_forall_stalk_quasiIsoAt`, `AlgebraicGeometry.SheafOfModules.quasiIso_iff_forall_stalk_quasiIso`, `AlgebraicGeometry.SheafOfModules.quasiIso_of_forall_stalk_quasiIso`, `AlgebraicGeometry.SheafOfModules.stalkFunctor_comp_forget₂`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
