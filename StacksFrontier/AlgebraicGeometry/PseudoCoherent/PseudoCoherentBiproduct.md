# Finite direct sums preserve pseudo-coherence at a fixed cutoff

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentBiproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For derived objects on a ringed space, `isPseudoCoherentFrom_biprod` proves that `A ⊞ B` is `m`-pseudo-coherent if `A` and `B` are. It applies Stacks 08CD part (2) to the distinguished split triangle `A ⟶ A ⊞ B ⟶ B ⟶ A⟦1⟧`. `isPseudoCoherentFrom_biproduct` inducts over a family indexed by `Fin n`, using that the empty biproduct is zero (`isZero_biproduct_of_isEmpty`) and `stacksBiproductFinSuccIso`, `⨁ f ≅ f 0 ⊞ ⨁ (f ∘ Fin.succ)`, to split off the first term. `isPseudoCoherentFrom_biproduct_const` gives finite sums of copies. All summands have the same cutoff `m`; there is no arbitrary coproduct assertion.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.12 | `isPseudoCoherentFrom_biprod` | Sufficiency |
| SGA | 6 I 2.12 | `isPseudoCoherentFrom_biproduct` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentBiproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Limits.biproductFinSuccIso` is `CategoryTheory.Limits.stacksBiproductFinSuccIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
