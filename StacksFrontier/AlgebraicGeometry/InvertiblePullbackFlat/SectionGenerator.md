# A section generates an invertible module where it does not vanish

Module `StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.SectionGenerator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space and ℒ a sheaf of 𝒪_X-modules. A section u of ℒ over an open V generates there when c ↦ c • u is a bijection 𝒪_X(V) → ℒ(V).

`restrictₛₗ_smul_presheafMap` says that the restriction of c • w is the restricted scalar times the restricted section. `injective_smul_of_forall_exists_injective_smul` and `bijective_smul_of_forall_exists_bijective_smul` show that generating is local on V: if every point of V has a neighbourhood W ⊆ V such that the restriction of u generates on every open K ≤ W (for injectivity, is injective on W), then u generates on V. Only the sheaf conditions are used: injectivity because a section of 𝒪_X is determined by its germs, surjectivity because the local coefficients agree on overlaps and glue.

Assume now that the stalks of 𝒪_X are local rings. Given ψ : ℒ ⊗ 𝒩 ≅ 𝒪_X and a section t of ℒ over U whose germ at x ∈ U does not lie in 𝔪_x ℒ_x, `exists_le_tensorPairing_eq_unitSection` finds an open W with x ∈ W ⊆ U and a section b of 𝒩 over W whose `tensorPairing` with t|_W is the unit section: the germ of t pairs to 1 with an element of the stalk of 𝒩, which is the germ of a local section, and two sections with equal germs agree near x. For ℒ invertible, `exists_bijective_smul_of_germ_notMem_maximalIdeal_smul_top` deduces that t|_V generates ℒ(V) for every open V ≤ W, a step of Stacks Tag 0BD7. With the locality above, `bijective_smul_of_forall_germ_notMem_maximalIdeal_smul_top` shows that t|_V generates on the whole of any open V ≤ U at each point y of which the germ of t lies outside 𝔪_y ℒ_y. `bijective_smul_of_subset_nonvanishingLocus` is the case of a global section s and an open V contained in `nonvanishingLocus L s`.

The version for a single point of the nonvanishing locus of a global section, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/SectionGenerator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exists_bijective_smul_of_mem_nonvanishingLocus`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
