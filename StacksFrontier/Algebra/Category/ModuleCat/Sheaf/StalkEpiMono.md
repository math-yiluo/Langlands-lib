# Local section lifting and epimorphisms of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkEpiMono`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of rings `𝒪` and `f : M → N` a morphism of `𝒪`-module sheaves. `Stacks.SheafOfModules.StalkEpiMono.stalkMap` applies the abelian-group stalk functor to the underlying presheaf morphism. `stalk_surjective_of_epi` gives surjectivity of this map at every `x ∈ X` when f is an epimorphism, using the local-surjectivity criterion for epimorphisms and the stalk criterion for local surjectivity.

Conversely, `epi_of_exists_sections` shows that f is an epimorphism if for every open `U ⊆ X`, `t ∈ N(U)`, and `x ∈ U`, there are `x ∈ V ⊆ U` open and `s ∈ M(V)` with `f_V(s) = t|_V`. These lifts give local surjectivity; a lift over all of U is not required.

The module docstring also announces that surjectivity on all stalks implies an epimorphism, the converse of `epi_of_exists_sections` and versions with module stalks; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkEpiMono.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.StalkEpiMono.epi_iff_moduleStalk_surjective`, `Stacks.SheafOfModules.StalkEpiMono.epi_iff_stalk_surjective`, `Stacks.SheafOfModules.StalkEpiMono.epi_of_moduleStalk_surjective`, `Stacks.SheafOfModules.StalkEpiMono.epi_of_stalk_surjective`, `Stacks.SheafOfModules.StalkEpiMono.exists_sections_of_epi`, `Stacks.SheafOfModules.StalkEpiMono.moduleStalk_surjective_of_epi`, `Stacks.SheafOfModules.StalkEpiMono.stalkMap_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
