# The sheaf Hom out of a ring extension and restriction of scalars

Module `StacksFrontier.Topology.Sheaves.Functors.Module.HomSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (C, J) be a site with C : Type u and morphisms in u, and α : 𝒪₁ → 𝒪₂ a morphism of sheaves of rings on it. Although the namespace is `RingedSpaceModuleAdjunction`, nothing here is special to ringed spaces.

- `homSheafObj α F`, for a sheaf of 𝒪₁-modules F, is the internal Hom SheafHom_{𝒪₁}(𝒪₂, F): its sections over U are the morphisms 𝒪₂|_U → F|_U of 𝒪₁|_U-modules on the slice `Over U`, and right multiplication in 𝒪₂ makes it a sheaf of 𝒪₂-modules. The simp lemmas `homSheafObj_val` and `homSheafObj_obj` identify its underlying presheaf and its sections with the coextension of scalars of `Stacks.PresheafOfModules.CoextendScalars`.
- `homSheaf α` is the functor F ↦ SheafHom_{𝒪₁}(𝒪₂, F) from 𝒪₁-modules to 𝒪₂-modules (Tag 0A6F).
- `restrictScalarsHomAdjunction α`: restriction of scalars along α is left adjoint to `homSheaf α` (Tag 0A6F). The hom bijection is the one of presheaves of modules from `Stacks.PresheafOfModules.CoextendScalars.homEquiv`.

The sheaf condition of SheafHom_{𝒪₁}(𝒪₂, F) is proved by private lemmas: a module morphism on a slice is determined by its underlying morphism of presheaves of abelian groups, those form a sheaf by Mathlib's `Presheaf.IsSheaf.hom`, and glued underlying morphisms are again 𝒪₁-linear.

The module docstring also cites Tag 0932.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A6F](https://stacks.math.columbia.edu/tag/0A6F) | `homSheaf` | the internal Hom sheaf, as a functor to modules over the target ring |
| [0A6F](https://stacks.math.columbia.edu/tag/0A6F) | `restrictScalarsHomAdjunction` | the bifunctorial Hom identification |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 6.4 | `presheaf_map_smul` | more general |
| SGA | 4 IV 14.5 | `restrictScalarsHomAdjunction` | adjunction i_* ⊣ i^! |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/HomSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
