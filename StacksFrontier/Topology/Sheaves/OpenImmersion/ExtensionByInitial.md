# Sheafification does not change stalks

Module `StacksFrontier.Topology.Sheaves.OpenImmersion.ExtensionByInitial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one definition. Let C be a category with colimits of size v and weak sheafification on the opens of a topological space X in `TopCat.{v}`, P a C-valued presheaf on X and x a point of X. `TopCat.Presheaf.ExtensionByInitial.stalkSheafifyIso P x` is the isomorphism P_x ≅ (P^#)_x between the stalk of P and the stalk of its sheafification, induced by the unit P ⟶ P^# of the sheafification adjunction; it is invertible on stalks by Mathlib's `stalkFunctor_map_unit_toSheafify_isIso`.

The definition also takes the hypotheses that C has an initial and a terminal object, from the variables of its section.

The module docstring describes extension by an initial object along an open immersion, for presheaves and sheaves, with its adjunctions, its stalks and, for sheaves of sets, its essential image; none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 62 declarations of the source file 1 are kept. The 61 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 8 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 10 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
