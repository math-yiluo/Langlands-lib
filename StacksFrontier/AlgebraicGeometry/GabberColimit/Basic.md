# The affine saturation and sheaf construction in Gabber's argument

Module `StacksFrontier.AlgebraicGeometry.GabberColimit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme and F an 𝒪_X-module. The file carries out two steps of the construction behind Gabber's theorem (Tag 077N): closing a bounded family of sections, and turning a compatible family of submodules over the affine opens into a subsheaf. Neither assertion of Tag 077N is proved.

## The closure step

- `res_res` and `res_self`: restriction is transitive and trivial along the identity.
- `span_range_restrict_eq_top`: for F quasi-coherent and affine opens W ≤ U, Γ(W, F) is generated over Γ(W, 𝒪_X) by restrictions of sections over U, because it is the base change of Γ(U, F). `exists_finite_subset_span` gives, for each section over W, finitely many sections over U whose restrictions generate it.
- `restrictionPart`, `subsingleton_restrictionPart`, `saturationStep` and `saturation`: one closure step adds to a family of sets of sections over the affine opens all restrictions to smaller affine opens and, for each section over a smaller affine open, the chosen finite set of sections over the larger one. `saturation` is the union of the iterates, containing the original family (`subset_saturation`), stable under restriction (`map_mem_saturation`) and containing the chosen expressions (`choice_subset_saturation`).
- `mk_iUnion_le_of_forall_le`, `mk_saturationStep_le` and `mk_saturation_le`: for an infinite cardinal κ bounding the number of affine opens, a union of at most κ sets of size at most κ has size at most κ, so the closure of a family of sets of size at most κ has sets of size at most κ.
- `span_saturation_eq` and `exists_bounded_compatible_family`: for F quasi-coherent, every family of at most κ sections over each affine open lies in a family of the same bound whose spans over nested affine opens W ≤ U agree with the spans of the restrictions from U.

## The subsheaf of a compatible family

- `IsCompatible F N`: for affine W ≤ U, N(W) is the Γ(W, 𝒪_X)-span of the restrictions of N(U). `span_image_span` and `isCompatible_span` show that the spans of the closed family are compatible.
- `mem_of_cover`: for F quasi-coherent, a section over an affine open V that lies in N after restriction to the members of an affine cover of V lies in N(V). The cover is refined to basic opens D(a), a ∈ Γ(V, 𝒪_X), generating the unit ideal, where compatibility says that N localizes.
- `IsLocallyIn`, `localSections`, `preSubmodule` and `sheafSubmodule`: the sections over an open U whose restrictions to all affine opens inside U lie in N form a sub-presheaf of F, which is a subsheaf by `mem_of_cover` since the affine opens form a basis.
- `obj_sheafSubmodule`: the sections of `sheafSubmodule F N hN` over an affine open U are exactly N(U).

The quasi-coherence of the resulting subsheaf and the bound on its local generators are not proved.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GabberColimit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
