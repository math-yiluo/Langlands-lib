# Relative pseudo-coherence under principal localization of the base

Module `StacksFrontier.Homology.PseudoCoherent.Relative.BaseLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring \(R\) and \(R_s=R[s^{-1}]\), `isModuleRelativelyPseudoCoherent_localizationAway_base` makes the regular \(R_s\)-module relatively pseudo-coherent over \(R\). Present \(R_s\) by \(R[t]/(st-1)\), where \(st-1\) is regular, so the presentation gives a finite free resolution over \(R[t]\).

For a finite-type \(R_s\)-algebra \(B\) with a compatible scalar tower, `relativelyPseudoCoherent_iff_baseLocalizationAway` identifies relative \(m\)-pseudo-coherence and full relative pseudo-coherence over \(R_s\) with the corresponding properties over \(R\), by the composition theorem. `moduleRelativelyPseudoCoherent_iff_baseLocalizationAway` gives the degree-zero version for a \(B\)-module. `moduleRelativelyPseudoCoherentFrom_localizationAway` shows that if the regular module of a finite-type \(R_s\)-algebra \(A\) has relative cutoff \(m\) over \(R_s\), that of \(A[a^{-1}]\) has cutoff \(m\) over \(R\). The compatible algebra structures in this tower are part of the hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/BaseLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
