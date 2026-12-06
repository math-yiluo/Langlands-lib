# Simultaneous multiplication and its kernel

Module `StacksFrontier.RingTheory.Localization.Glueing.Functions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, an `R`-module `M` and a family `f : Fin n → R`, `bigPhi n f : M →ₗ[R] (Fin n → M)` is the map `m ↦ (f₁m, …, fₙm)`. `bigPhi_injective_iff_commonAnnihilator` states that this map is injective exactly when no nonzero element of `M` is killed by every `fᵢ`; the proof is a `simp` computation.

The module docstring also announces the exact sequence `0 → R → ∏ᵢ R_{fᵢ} → ∏_{(i,j)} R_{fᵢfⱼ}`, its two-element case and the map `Λ : M → ∏ᵢ M_{fᵢ}`; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/Functions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 2 are kept. The 33 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
