# Quasi-coherence after restricting scalars from an algebra sheaf

Module `StacksFrontier.AlgebraicGeometry.QcohOverAlgebra.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map 𝒪_S → A to a quasi-coherent algebra sheaf and a quasi-coherent A-module, `isQuasicoherent_restrictScalars` shows that its underlying structure-sheaf module is quasi-coherent. Restriction of scalars preserves colimits, so a local presentation by coproducts of copies of A becomes a cokernel of quasi-coherent structure-sheaf modules. The file compares restrictions on slice sites and on open subschemes, then refines by affine opens to obtain the presentations used for gluing.

For affine f : X → S, `isQuasicoherent_restrictScalars_pushforwardModules` uses this with A=f_*𝒪_X. This is the preservation direction of Tag 0H88 and the corresponding implication in the setting of Tag 01SB; reflection is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohOverAlgebra/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QcohOverAlgebra.restrictScalars_comp_overFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
