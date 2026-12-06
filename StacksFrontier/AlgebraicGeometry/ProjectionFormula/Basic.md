# The projection formula for closed immersions

Module `StacksFrontier.AlgebraicGeometry.ProjectionFormula.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces f, `projectionFormulaMap` defines the canonical map from the tensor product of f_*G with H to the pushforward of the tensor product of G with f^*H. It is formed by adjunction from the pullback tensor comparison and evaluation of the counit on G; `projectionFormulaMap_natural` gives its naturality in G and H.

For a closed quotient morphism (a homeomorphism onto a closed subset whose map of structure sheaves is surjective), pushforward is fully faithful, with essential image the modules annihilated by the kernel ideal. That ideal annihilates the tensor product of f_*G with H as it annihilates the first factor, a statement checked on stalks (`smul_tensorSheaf_eq_zero`). Hence the relevant unit, as well as the counit, is invertible, and `isIso_projectionFormulaMap` shows that the canonical map is an isomorphism (`projectionFormulaIso`). `closedImmersionProjectionFormulaIso` applies this to closed immersions of schemes and identifies the canonical map as an isomorphism for arbitrary sheaves of modules, without quasi-coherence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectionFormula/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
