# Flasque sheaves of modules have no higher direct images

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.FlasquePushforwardVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces (`RingedSpace.{u, u}`) and F a sheaf of 𝒪_X-modules whose underlying sheaf of abelian groups is flasque, given as an instance `TopCat.Sheaf.IsFlasque`. `isZero_rightDerivedPlus_modulePushforward_of_isFlasque` proves that Rᵖf_*F is zero for every integer p > 0. Here Rᵖf_* is `Functor.rightDerivedPlus p` of the module pushforward `RingedSpaceModuleAdjunction.modulePushforward f`: the p-th cohomology of the right derived functor on D⁺ applied to F in degree 0, with `HasDerivedCategory.standard` as a local instance. Vanishing is stated with `IsZero`.

The proof reduces to sections. The p-th cohomology sheaf of Rf_*F is the sheafification of the presheaf V ↦ Hᵖ(f⁻¹V, F) (`derivedPushforwardPlus_homology_iso_sheafify_preimageHypercohomology`), so it suffices that Hᵖ(U, F) = 0 for every open U of X and p > 0. `rightAcyclic_evaluation_of_isFlasque` gives acyclicity of F for the sections functor with values in modules over 𝒪_X(U). To pass to sections with values in abelian groups, the private lemmas use that the forgetful functor from modules to abelian groups preserves homology, so that the unit of its right derived functor is an isomorphism, and compare the derived functor of the composite with the composite of the derived functors by `Functor.isIso_iff_rightAcyclic_obj_injective`.

The result is Tag 09T0, a special case of SGA 4 V 5.2.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09T0](https://stacks.math.columbia.edu/tag/09T0) | `isZero_rightDerivedPlus_modulePushforward_of_isFlasque` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 5.2 | `isZero_rightDerivedPlus_modulePushforward_of_isFlasque` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/FlasquePushforwardVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
