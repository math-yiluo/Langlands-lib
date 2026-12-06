# Invertibility of the base-change morphism is local on the base

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative square of schemes with vertical arrows `f : X ⟶ S`, `f' : X' ⟶ S'` and horizontal arrows `g' : X' ⟶ X`, `g : S' ⟶ S`, let `F` be a module on `X`. Over an open `V ⊆ S'`, paste the square with the restriction square of `f'` over `V`. If the base-change map of this pasted square is invertible at `F`, `isIso_pullback_map_baseChangeNatTrans` shows that the pullback to `V` of the original base-change map at `F` is invertible.

In the pasting formula, the two comparisons of composite pullbacks and the base-change morphism of the restriction square are already invertible. Cancelling these factors isolates the pullback of the original map. The comparison of pullback with restriction over an open shows that `isIso_baseChangeNatTrans_of_cover` follows by testing isomorphisms on an open cover of `S'`. The result does not establish invertibility on the members of the cover; that is a hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
