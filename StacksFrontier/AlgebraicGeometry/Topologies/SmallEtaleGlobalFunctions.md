# Global functions as an fpqc sheaf of types

Module `StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleGlobalFunctions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`affineLineOverInt` is the affine line Spec ℤ[t] over Spec ℤ, built from the polynomial ring in one variable over `ULift ℤ` so that it lives in the scheme universe. `globalSectionsIsoYoneda` is a natural isomorphism between the presheaf of types T ↦ Γ(T, 𝒪_T) on all schemes and the presheaf represented by `affineLineOverInt`: a morphism T → Spec ℤ[t] corresponds to the image of t.

- `isSheaf_fpqcTopology_globalSections`: the presheaf of types T ↦ Γ(T, 𝒪_T) is a sheaf for the fpqc topology on the category of all schemes. The proof transports the sheaf condition along `globalSectionsIsoYoneda` and uses that the fpqc topology is subcanonical.
- `etaleTopology_le_fpqcTopology`: the étale topology is coarser than the fpqc topology, as the composite of étale ≤ pro-étale ≤ fpqc.

The module docstring also announces the sheaf condition for the presheaf of rings and two general tools for transporting the sheaf condition along a functor; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03O4](https://stacks.math.columbia.edu/tag/03O4) | `etaleTopology_le_fpqcTopology` | étale topology |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 3.3.15 | `affineLineOverInt` | partial |
| EGA | I 3.3.15 | `globalSectionsIsoYoneda` | partial |
| EGA | II 1.7.13 | `globalSectionsIsoYoneda` | special case |
| SGA | 3 I 4.3.1 | `globalSectionsIsoYoneda` | partial |
| SGA | 4 VII 4.2 | `etaleTopology_le_fpqcTopology` | étale ≤ fpqc |
| SGA | 3 IV 6.6 | `etaleTopology_le_fpqcTopology` | (6.6.1) ét ≤ fpqc |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleGlobalFunctions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 4 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Sites.compatiblePreserving_of_lift`, `Stacks.Sites.globalSectionsSheaf`, `Stacks.Sites.globalSectionsSheaf_obj`, `Stacks.Sites.isSheafFor_op_comp`, `Stacks.Sites.isSheaf_fpqcTopology_structurePresheaf`, `Stacks.Sites.isSheaf_ringCat_of_isSheaf_forget`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
