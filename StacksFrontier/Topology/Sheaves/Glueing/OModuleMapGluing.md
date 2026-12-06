# Gluing morphisms of presheaves of modules

Module `StacksFrontier.Topology.Sheaves.Glueing.OModuleMapGluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a presheaf of rings on a topological space X, M a presheaf of 𝒪-modules and N a presheaf of 𝒪-modules whose underlying presheaf of abelian groups is a sheaf (hypothesis `hN`). Morphisms M → N given locally on an open cover glue, with scalars varying from open to open.

`PresheafOfModules.resLE` bundles restriction along W ⊆ V as a map M(V) → M(W) semilinear along 𝒪(V) → 𝒪(W); `resLE_resLE` and `app_resLE` give transitivity and naturality. A `TopCat.Sheaf.LocalModuleHom` over an open U consists of 𝒪(V)-linear maps M(V) → N(V) for every open V ⊆ U of X, commuting with these restrictions. The lemmas `existsUnique_gluing_of_isSheafPresheaf` and `eq_of_locally_eq_of_isSheafPresheaf` state gluing and separation for N with these restriction maps.

`TopCat.Sheaf.existsUnique_hom_of_localModuleHom`: for opens U i with ⨆ i, U i = ⊤ and local maps f i over U i, compatible in the sense (`hf`) that (f i).app V = (f j).app V for every open V contained in both U i and U j, there is a unique morphism ψ : M → N with ψ.app V = (f i).app V for every V ⊆ U i. `LocalModuleHom.gluedHom` constructs ψ, and `eq_hom_of_restrict` gives uniqueness, with no compatibility hypothesis: two morphisms agreeing with the same local family over every V ⊆ U i are equal.

The proof glues, for a section s over V, the images of the restrictions of s to the opens V ∩ U i, using the sheaf condition on the underlying presheaf of sets of N. Uniqueness of the glued section then gives additivity, 𝒪(V)-linearity and naturality.

No sheaf condition is put on M. The cover is indexed by `ι : Type u`, in the universe u of the space, of the rings and of the modules. The module docstring calls the main theorem the morphism half of the 𝒪-module case of Tag 00AN and the 𝒪-module analogue of Tag 04TN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Glueing/OModuleMapGluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
