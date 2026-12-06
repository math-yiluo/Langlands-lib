# Gluing sheaves of 𝒪-modules

Module `StacksFrontier.Topology.Sheaves.Glueing.OModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, 𝒪 a presheaf of rings on X (not assumed commutative, nor a sheaf), and (U_i)_{i ∈ I} a family of opens. Sheaves of 𝒪-modules F_i on the U_i, glued along linear isomorphisms on the overlaps, give a presheaf of 𝒪-modules on X whose underlying presheaf of abelian groups is a sheaf (Tag 00AM, the case of 𝒪-modules). The construction adds module structures to the gluing of sheaves of abelian groups in `StacksFrontier.Topology.Sheaves.Glueing.AlgebraicStructure`.

## Definitions

`TopCat.Sheaf.OModuleLocalPresheaf 𝒪 U` is a presheaf of 𝒪-modules on an open U: an 𝒪(V)-module F(V) for each open V ⊆ U and restriction maps F(V) → F(W) that are semilinear along 𝒪(V) → 𝒪(W), with `map_id` and `map_map`. Its `toAddLocalPresheaf` is the underlying presheaf of abelian groups, and `OModuleLocalPresheaf.IsSheaf` is the sheaf condition for the underlying presheaf of sets.

`TopCat.Sheaf.OModuleGlueData 𝒪 U` consists of such an F_i on each U_i satisfying `IsSheaf`, and of 𝒪(V)-linear isomorphisms φ_ij : F_i(V) ≃ F_j(V) for every open V ⊆ U_i ∩ U_j, commuting with restriction (`trans_map`) and satisfying φ_jk ∘ φ_ij = φ_ik (`trans_trans`). `OModuleGlueData.toAddGlueData` forgets it to gluing data of sheaves of abelian groups. The instance `moduleSheafObj` and the lemmas `sheaf_map_smul`, `sheaf_map_add` and `trans_smul` recover the module structures and the semilinearity on that forgetful image.

## Main results

- `smul_mem_sectionsAddSubgroup` and the instance `gluedModule`: the glued sections over W form an 𝒪(W)-module, r acting on the i-th component through its restriction to W ∩ U_i.
- `gluedAddPresheaf_map_homOfLE_op_smul` and `gluedAddPresheaf_map_smul`: restriction of glued sections is semilinear, for an inclusion of opens and for an arbitrary morphism of opens.
- `gluedPresheafOfModules` is the resulting presheaf of 𝒪-modules, and `gluedPresheafOfModules_presheaf` says that its underlying presheaf of abelian groups is the glued one, by definition.
- `isSheaf_gluedPresheafOfModules`: that underlying presheaf is a sheaf, which is the abelian-group statement.
- `sectionsLinearEquiv`: for an open V ⊆ U_i, the glued sections over V are isomorphic to F_i(V) as 𝒪(V)-modules, the underlying bijection being the one from the gluing of sheaves of sets.

The lemmas `map_homOfLE_op_map_homOfLE_op_apply` and `map_homOfLE_op_refl_apply` say that restricting an element of 𝒪 twice along inclusions of opens is restricting once, and that restricting along V ⊆ V does nothing.

## Watch for

No hypothesis says that the U_i cover X. The result is a `PresheafOfModules` together with the sheaf property of its underlying presheaf, not an object of `SheafOfModules`, since 𝒪 is only a presheaf. The space, the index set, the rings and the modules live in one universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `gluedPresheafOfModules` | sheaves of O-modules |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `isSheaf_gluedPresheafOfModules` | sheaves of O-modules |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Glueing/OModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 32 are kept. The 1 left out are not needed by the results for which the extract is made: `TopCat.Sheaf.OModuleGlueData.gluedModule_smul_coe`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
