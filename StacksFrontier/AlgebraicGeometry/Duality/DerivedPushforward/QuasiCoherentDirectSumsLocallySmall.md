# Unbounded quasi-coherent direct sums under derived pushforward

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.QuasiCoherentDirectSumsLocallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All derived categories here are the locally small models. For a quasi-compact quasi-separated morphism f : X ⟶ S, `isIso_sigmaComparison_of_isQuasicoherent` proves that the comparison ⨁ₖ Rf_*(Eₖ) ⟶ Rf_*(⨁ₖ Eₖ) is an isomorphism for any family of objects of D(𝒪_X) with quasi-coherent cohomology, indexed by a type in the universe of the schemes, without a uniform bound. The proof checks the comparison after pullback to affine opens of the target. In a fixed degree q, the upper truncation reduces a uniformly bounded-below family to a uniformly bounded family. For an arbitrary family, a lower cut using the affine-local cohomological dimension bound permits application of that bounded-below comparison. Both cuts use long exact cohomology sequences and the relevant vanishing on the discarded terms.

The theorem `preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward` transfers the comparison to the full subcategory assuming preservation of quasi-coherent cohomology. The tagged `preservesColimitsOfShape_discrete_qcqsRestrictedDerivedPushforward` instance supplies this for the quasi-compact quasi-separated morphism with quasi-compact target in the locally small model.

Under the same morphism and target hypotheses, `isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_isCompactlyGenerated` gives a right adjoint to this restricted pushforward, by Brown representability. It assumes compact generation of the source quasi-coherent derived category; this is not an unconditional proof of Tag 0A9E. The module docstring also lists a triangulated form of this right adjoint, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DZ](https://stacks.math.columbia.edu/tag/08DZ) | `preservesColimitsOfShape_discrete_qcqsRestrictedDerivedPushforward` | at the locally small model, which is the one Brown representability runs at |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/QuasiCoherentDirectSumsLocallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.DerivedPushforward.exists_isTriangulated_rightAdjoint_qcqsRestrictedDerivedPushforward_of_isCompactlyGenerated`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
