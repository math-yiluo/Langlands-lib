# Affineness after base change

Module `StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism `f : X ⟶ S` and any `g : T ⟶ S`, `isAffineHom_pullback_hom` gives affineness of the structure map `X ×_S T ⟶ T` of the pullback object over `T`. The proof applies base-change stability of affine morphisms to the canonical pullback square. The statement concerns the morphism of schemes; the quasi-coherence results on pulled-back algebra sheaves announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_of_isIso`, `Stacks.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_of_isIso_baseChangeAlgebraHom`, `Stacks.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_of_underlyingModuleIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
