# Ideal-power quotients on a closed thickening

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsComplete`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let v : V ⟶ X be a closed immersion with kernel ideal sheaf Iⁿ. The lemma `idealPower_smul_pushforward_eq_bot_of_ker` says that Iⁿ annihilates the sections of a pushforward module over each affine open. Consequently `idealPowerMultiple_ι_comp_eq_zero_of_ker` makes any map F ⟶ v_*M kill IⁿF. Factoring the adjunction unit through the cokernel gives `idealQuotientPushforwardMap` from F/IⁿF to v_*v^*F.

The factorization through the unit gives `isIso_pullback_map_cokernel_π_of_ker`: v^* sends the quotient projection to an isomorphism. When F is quasi-coherent, so is the quotient, and its annihilation by Iⁿ makes the unit at the quotient invertible by the closed-immersion criterion. Combining these two isomorphisms gives `idealQuotientPushforwardIso` with the canonical factorization as its forward map. This comparison (Tag 0EL1) concerns a single thickening, not the inverse limit over n. The sections over the infinitesimal neighbourhoods and the implication of Tag 0EKP from full faithfulness of the completion, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFullyFaithful/SectionsComplete.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 9 are kept. The 39 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
