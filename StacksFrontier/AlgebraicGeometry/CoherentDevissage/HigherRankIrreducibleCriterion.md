# Support lemmas for coherent dévissage

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.HigherRankIrreducibleCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file holds auxiliary lemmas on supports and coherence, in the namespace `Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage`. The support of a module is the set of points with nonzero stalk.

Stalks and supports:

- `isLocallySurjective_toSheaf_of_epi`: an epimorphism of sheaves of modules on a site is locally surjective on underlying sheaves of abelian groups. Hence `epi_stalk_surjective`: on a scheme, an epimorphism is surjective on every stalk.
- `supp_of_epi`: the target of an epimorphism is supported inside the support of its source; `supp_of_mono` (private alias) is the analogue for monomorphisms.
- `mem_supp_of_stalk_surjective`: if a map is surjective on the stalk at x and the target is supported at x, so is the source.
- `supp_eq_empty_of_isZero`: a zero module has empty support. `unit_mem_supp`: on an integral scheme the structure sheaf is supported at every point.
- `stalk_isIso_of_restrict_isIso`: a map that becomes an isomorphism over an open U is an isomorphism on stalks at the points of U.
- For a closed immersion `i : Z ⟶ X`: `supp_pushforward_subset_range` says that `i_* F` is supported in the range of i; `mem_supp_pushforward_iff` that `i x` lies in the support of `i_* F` exactly when x lies in the support of F; and the private `stalk_pushforward_map_isIso` that `i_*` carries a stalk isomorphism at x to one at `i x`.

Coherence:

- The local instance `isWeakSerreClass_isCoherent`: coherent modules on a scheme form a weak Serre class. Hence `coherent_cokernel` (cokernels of maps between coherent modules are coherent) and `coherent_terminal` (the terminal module is coherent).
- Private: a quasi-coherent ideal of `𝒪_Z` is coherent when `Z ⟶ X` is locally of finite type and X is locally Noetherian; so for a closed immersion into a locally Noetherian scheme, `coherent_pushforward_ideal` says that `i_*` of a quasi-coherent ideal is coherent.

Private dévissage steps: `property_of_iso` transports an extension-stable property that holds for the zero module across isomorphisms of coherent modules. `property_of_support_subset`: on a Noetherian scheme, for any subset T, such a property holds for every coherent module supported in T as soon as it holds for every direct image of a quasi-coherent ideal on an integral closed subscheme with support in T. The proof applies the ideal-pushforward criterion to "P holds, or the support is not inside T".

The module docstring's main result, the higher-rank criterion of Tag 01YL over one irreducible closed subset, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/HigherRankIrreducibleCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 19 are kept. The 38 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
