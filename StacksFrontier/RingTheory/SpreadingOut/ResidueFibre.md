# Injectivity of residue fibres in directed local systems

Module `StacksFrontier.RingTheory.SpreadingOut.ResidueFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a directed system of local homomorphisms of local rings `Aᵢ → Bᵢ` and `Bᵢ`-modules `Nᵢ`, with colimits `R → S` and `M` and local structure maps `Aᵢ → R`, `Bᵢ → S`. Assume each `B_j` is a localization at a prime of the pushout `Bᵢ ⊗_{Aᵢ} A_j` and each `N_j` is the base change of `Nᵢ`. Let `𝔪` be the maximal ideal of `R` and `𝔪ᵢ` its contraction to `Aᵢ`. `SpreadingOut.mem_smul_top_of_leg_mem_smul_top`: if `x ∈ Nᵢ` maps into `𝔪M`, then `x ∈ 𝔪ᵢNᵢ` (the ideals acting through `Bᵢ` and `S`); equivalently `Nᵢ/𝔪ᵢNᵢ → M/𝔪M` is injective.

`SpreadingOut.comap_maximalIdeal_of_isLocalHom` identifies `𝔪ᵢ` with the maximal ideal of `Aᵢ`. The transitions between the residue fields of the `Aᵢ` are flat, so by `SpreadingOut.flat_map_of_isLocalization_pushout` the transitions between the fibre rings `Bᵢ/𝔪ᵢBᵢ` are flat; being local, they are faithfully flat. `SpreadingOut.injective_of_isBaseChange_of_faithfullyFlat` then makes the transitions of the quotient modules injective. A class that dies in the colimit already dies at a later stage, and so is zero in `Nᵢ/𝔪ᵢNᵢ`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.0.7 | `comap_maximalIdeal_of_isLocalHom` | local implies φ⁻¹(n)=m |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/SpreadingOut/ResidueFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
