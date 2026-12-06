# Gluing sheaves of sets

Module `StacksFrontier.Topology.Sheaves.Glueing.Sheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A family of sheaves of sets on opens Uᵢ of a topological space X, with compatible bijections on overlaps, determines a sheaf on X whose restrictions recover the given sheaves.

`TopCat.Sheaf.LocalPresheaf X U` describes a presheaf of sets on an open U by section types and restriction maps for the opens of X contained in U. Its predicate `LocalPresheaf.IsSheaf` requires unique gluing over covers of those opens, and `IsSheaf.eq_of_locally_eq` is the separation consequence. `TopCat.Presheaf.isSheaf_toLocalPresheaf` shows that a sheaf on X, restricted by `TopCat.Presheaf.toLocalPresheaf`, satisfies this predicate.

`TopCat.Sheaf.GlueData` stores such sheaves on the Uᵢ and, for every open V ⊆ Uᵢ ∩ Uⱼ, a bijection φᵢⱼ between their sections over V that commutes with restriction (`trans_map`) and satisfies the cocycle law (`trans_trans`); `trans_self` deduces φᵢᵢ = id. `GlueData.Sections W` is the type of families of sections over W ∩ Uᵢ matching under the φᵢⱼ. Restriction acts componentwise (`sectionsMap`), giving `GlueData.gluedPresheaf`, and `gluedPresheaf_isSheaf` proves that it is a sheaf: the components glue inside each Uᵢ, and separation shows that the glued components still match on overlaps.

Over V ⊆ Uᵢ, the bijection `GlueData.sectionsEquiv` between the glued sections and the sections of the i-th sheaf takes the i-th component; its inverse restricts a local section and transports it by the φᵢⱼ. `sectionsEquiv_map` shows that it commutes with restriction, and `trans_sectionsEquiv` that φᵢⱼ composed with it over Uᵢ is the one over Uⱼ.

The opens Uᵢ need not cover X. The space, the section types and the index type lie in one universe. The module docstring lists a bundled glued sheaf, which the file does not define: the sheaf is `gluedPresheaf` with `gluedPresheaf_isSheaf`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00AL](https://stacks.math.columbia.edu/tag/00AL) | `sectionsEquiv` |  |
| [00AL](https://stacks.math.columbia.edu/tag/00AL) | `sectionsEquiv_map` |  |
| [00AL](https://stacks.math.columbia.edu/tag/00AL) | `trans_sectionsEquiv` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.1.5 | `_root_.TopCat.Presheaf.isSheaf_toLocalPresheaf` | set-valued sheaves |
| EGA | 0 4.1.7 | `gluedPresheaf_isSheaf` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Glueing/Sheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 32 are kept. The 10 left out are not needed by the results for which the extract is made: `TopCat.Sheaf.GlueData.glued`, `TopCat.Sheaf.LocalPresheaf.Hom`, `TopCat.Sheaf.LocalPresheaf.Hom.app`, `TopCat.Sheaf.LocalPresheaf.Hom.comp`, `TopCat.Sheaf.LocalPresheaf.Hom.comp_app`, `TopCat.Sheaf.LocalPresheaf.Hom.ctorIdx`, `TopCat.Sheaf.LocalPresheaf.Hom.ext`, `TopCat.Sheaf.LocalPresheaf.Hom.id`, `TopCat.Sheaf.LocalPresheaf.Hom.mk`, `TopCat.Sheaf.LocalPresheaf.Hom.naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
