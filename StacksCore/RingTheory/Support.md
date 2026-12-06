# Vanishing and spanning after localization at one element

Module `StacksCore.RingTheory.Support`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `M` an `R`-module and `S` a submonoid. The lemma `Submodule.subsingleton_iff_forall_exists_smul_mem` says that a localization of `M/N` at `S` is zero precisely when for each `m ∈ M` some `t ∈ S` satisfies `tm ∈ N`.

If `M` is finitely generated and `S⁻¹M = 0`, `LocalizedModule.exists_mem_subsingleton_away` gives an `f ∈ S` with `M_f = 0` by multiplying elements of `S` that kill the individual generators. For finitely generated `M` and a set `s ⊆ M`, if each `m ∈ M` is carried into the span of `s` by some element of `S`, `Submodule.exists_mem_and_span_image_eq_top` gives one `f ∈ S` for which the image of `s` spans any localization at the powers of `f`. Apply the vanishing statement to the quotient by the span of `s`.

This is the case `I = 0` of the footnote to Stacks Project Tag 0GLX. The module docstring also describes the general case of the tag and a version for surjective linear maps; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/RingTheory/Support.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Module.exists_localizedMap_away_surjective_of_localizedMap_surjective`, `Submodule.exists_mem_addIdeal_and_span_image_eq_top`, `Submodule.exists_mem_addIdeal_and_span_image_mkLinearMap_eq_top`, `Submodule.span_image_eq_top_of_span_image_toLocalizedQuotient'_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
