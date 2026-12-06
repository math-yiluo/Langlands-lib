# Forgetting commutativity in the ring-sheaf pullback comparison

Module `StacksFrontier.Deformation.ToposThickening.Trivialization.AdjunctionForget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)` preserve finite products, on sites where composition with the forgetful functors from rings to sets and from commutative rings to rings preserves sheaves. The isomorphism `forgetCommRingSheafCompPullbackIso J Φ` compares pulling back a sheaf of commutative rings along `Φ` and then forgetting commutativity with forgetting commutativity first and then pulling back as a sheaf of rings. The two `simp` lemmas `forgetCommRingSheafCompPullbackIso_hom_app` and `forgetCommRingSheafCompPullbackIso_inv_app` state that its components at every `A` are identities; both hold by `rfl`.

The module docstring also announces the unit and counit of the commutative-ring image adjunction on underlying sheaves of sets, the structure map of a morphism of ringed topoi, and an equivalence criterion for the direct image; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Deformation/ToposThickening/Trivialization/AdjunctionForget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget`, `AlgebraicGeometry.RingedToposHom.fSharpInverseImage_forget_homEquiv`, `Stacks.Sheaves.ToposPushforward.commRingImageAdjunction_counit_forget`, `Stacks.Sheaves.ToposPushforward.commRingImageAdjunction_counit_forgetCommRing`, `Stacks.Sheaves.ToposPushforward.commRingImageAdjunction_unit_forget`, `Stacks.Sheaves.ToposPushforward.commRingImageAdjunction_unit_forgetCommRing`, `Stacks.Sheaves.ToposPushforward.pushforwardCommRingFunctor_isEquivalence`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
