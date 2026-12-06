# First relation homology for a finite family

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingKoszulRelations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `f = (f₁, …, fₙ)` a finite family in `R` and `N` an `R`-module.

- `FormalGlueing.firstRelationCycles f N`: the submodule of `Fin n → N` of the tuples `(xᵢ)` with `fᵢxⱼ = fⱼxᵢ` for all `i`, `j`.
- `FormalGlueing.firstRelationBoundaries f N`: the linear map `N → firstRelationCycles f N`, `x ↦ (fᵢx)ᵢ`.
- `FormalGlueing.firstRelationHomology f N`: the quotient of the cycles by the range of the boundary map.
- `FormalGlueing.idealHomToFirstRelationCycles`: sends a linear map `g : (f) → N` on the ideal `(f) = Stacks.RelationsOfSequence.idealI f` to the cycle `(g(fᵢ))ᵢ`.
- `FormalGlueing.cycleToPresentedModuleHom`: sends a cycle `x` to the linear map `Stacks.RelationsOfSequence.relQuotient f → N` induced by `Fintype.linearCombination R x`, which vanishes on the first Koszul relations `fᵢeⱼ − fⱼeᵢ`.
- `FormalGlueing.idealI_le_annihilator_firstRelationHomology`: the ideal `(f)` is contained in the annihilator of `firstRelationHomology f N`. For a generator `fᵢ` and a cycle `x`, the cycle `fᵢx` is the boundary of `xᵢ`; the general element follows by induction on the span.

## Watch for

The module docstring also announces a map from the first relation homology to `Hom_R(K, N)`, a connecting map to `Ext¹_R(R/(f), N)` and an exact sequence relating them; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05EF](https://stacks.math.columbia.edu/tag/05EF) | `idealI_le_annihilator_firstRelationHomology` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingKoszulRelations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 6 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
