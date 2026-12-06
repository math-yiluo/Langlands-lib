# Acyclicity of sections for pushforwards of injectives

Module `StacksFrontier.AlgebraicGeometry.LeraySectionsCollapse.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : 𝒜 ⥤ ℬ and G : ℬ ⥤ 𝒟 be additive functors between abelian categories, with 𝒜 having enough injectives and G exact, and let H : 𝒜 ⥤ 𝒟 be additive and left exact with F ⋙ G ≅ H. `rightAcyclic_of_exact_comp` shows that an object right acyclic for F is right acyclic for H: by part (1) of Tag 015C its higher derived functors for F vanish, G carries them to those for H, and part (2), which needs the left exactness of H, gives back acyclicity.

On a topological space with a sheaf of rings R, module-valued sections over an open U form an additive functor (the local instance `evaluation_additive`), and followed by the exact forgetful functor to abelian groups they give `secF R U`. Hence `rightAcyclic_secF_of_rightAcyclic_evaluation`: a sheaf of modules right acyclic for module-valued sections over U is right acyclic for `secF R U`.

For a morphism of ringed spaces f : X ⟶ Y and an injective sheaf of modules I on X, `rightAcyclic_secF_modulePushforward_obj` shows that the pushforward of I is right acyclic for abelian-group-valued sections over every open V of Y; this is Tag 01EX (2) carried across the forgetful functor. `rightAcyclic_secF_schemePushforward_obj` is the same statement for a morphism of schemes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LeraySectionsCollapse/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
