# Separating two disjoint opens by an admissible blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleSeparation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact, quasi-separated scheme `X` and two disjoint quasi-compact opens `U` and `V`, `exists_admissibleBlowup_disjoint_open_cover` (Tag 080P) constructs a `U ∪ V`-admissible blowup `b : X' ⟶ X` and two disjoint opens `U₁`, `U₂` of `X'` with `U₁ ⊔ U₂ = ⊤`, `b⁻¹(U) ≤ U₁` and `b⁻¹(V) ≤ U₂`.

Choose ideal sheaves `I`, `J` of finite type whose supports are the complements of `U` and `V` (`exists_isFiniteType_support_eq_compl`, imported), and blow up `I ⊔ J`, whose support is the complement of `U ∪ V`. Over an affine open `W`, a section `c ∈ (I ⊔ J)(W)` gives the chart `D₊(c⁽¹⁾)` of the blowup (Tag 0804); `U₁` is the union of the charts with `c` in `I(W)`, and `U₂` of those with `c` in `J(W)`. They cover because every `c ∈ (I ⊔ J)(W)` is `a + b` with `a ∈ I(W)`, `b ∈ J(W)`, and `D₊((a + b)⁽¹⁾) ⊆ D₊(a⁽¹⁾) ∪ D₊(b⁽¹⁾)`. They are disjoint because `IJ` lies in the nilradical: two charts are compared over an affine open inside the intersection of their bases, through the transition morphism of the relative `Proj`, and there the product of the two coordinates is nilpotent, so it cuts out the empty basic open. On affine opens inside `U` the ideal `I` is the unit ideal, so the inverse image of `U` lies in `U₁`, and likewise for `V`. The module docstring also announces the splitting of the blowup in `I ⊔ J` for a given pair with nilpotent product and the version for finitely many pairwise disjoint opens; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080P](https://stacks.math.columbia.edu/tag/080P) | `exists_admissibleBlowup_disjoint_open_cover` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleSeparation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 21 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Blowup.chartOpen_eq_bot_of_eq_zero`, `Stacks.Blowup.chartOpen_le_iSup_chartsFromIdeal`, `Stacks.Blowup.chartsFromIdeal_iSup`, `Stacks.Blowup.exists_admissibleBlowup_pairwise_disjoint_open_cover`, `Stacks.Blowup.exists_disjoint_open_cover_blowUp_sup`, `Stacks.Blowup.exists_isFiniteType_forall_ideal_eq_top`, `Stacks.Blowup.ideal_iSup_apply`, `Stacks.Blowup.ideal_sup_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
