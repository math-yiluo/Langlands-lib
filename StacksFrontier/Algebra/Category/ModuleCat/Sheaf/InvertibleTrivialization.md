# Stalkwise generation by a nonvanishing section

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleTrivialization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R`, let `Θ : M ⊗_R P ≃ R` be linear and let `s ∈ M` and `n ∈ P` satisfy `Θ(s ⊗ n) = 1`. Then `Stacks.SheafOfModules.bijective_toSpanSingleton` gives bijectivity of `r ↦ rs`. Pairing with `n` gives injectivity, and `pairingAut_apply_of_tmul_eq_one` identifies an automorphism of `M` with `m ↦ Θ(m ⊗ n)s`, giving surjectivity. Consequently `tmul_left_injective` makes `b ↦ s ⊗ b` injective for any `R`-module. No local-ring or finite-generation hypothesis is needed for these algebraic results.

On a ringed space with local stalk rings, take module sheaves `L,N`, a supplied isomorphism `ψ : L ⊗ N ≅ O_X`, and a global section `s` of `L`. At a point `x` with `s_x ∉ 𝔪_x L_x`, `bijective_stalkMapL_of_mem_nonvanishingLocus` shows that the stalk of the section map `O_X ⟶ L` is bijective. The map is multiplication by the germ `globalGerm L s x`, and the local pairing criterion gives a partner germ pairing to the unit, to which the algebraic result applies. On any open contained in the nonvanishing locus, `tensorPairing_left_injective` shows that pairing with the restriction of `s` is injective on sections of `N`: equality is checked at each stalk using the tensor injectivity and the stalk pairing isomorphism.

Everything is stated in one universe `u` (`RingedSpace.{u, u}`, and modules in the universe of the ring). The module docstring announces a sheaf-level trivialization and existence of a section pairing to the unit, but the file states only stalkwise bijectivity and injectivity of the pairing on sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleTrivialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 12 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exists_tensorPairing_eq_one`, `Stacks.SheafOfModules.isIso_over_of_le_nonvanishingLocus`, `Stacks.SheafOfModules.over_app_eq`, `Stacks.SheafOfModules.tensorPairing_res_eq_one`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
