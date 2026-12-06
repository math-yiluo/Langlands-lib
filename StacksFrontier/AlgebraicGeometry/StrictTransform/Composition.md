# Comparing an iterated module strict transform with a single one

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S`, let `b : S₁ ⟶ S` and `c : S₂ ⟶ S₁` be composable, and let `e` identify `c ≫ b` with `d : T ⟶ S` over `S`; take ideal sheaves `E`, `E'`, `E''` on `S₁`, `S₂`, `T` and any module `F` on `X` (no quasi-coherence is assumed). `Stacks.StrictTransform.exists_sheaf_iso_comp` says: if the inverse image of the exceptional preimage for `E''` is the union of the inverse image of the one for `E` and the one for `E'` (hypothesis `hZ`), and the iterated strict transform has no nonzero local sections supported in that union (hypothesis `hQJ`), then the pullback of the strict transform along `d` is isomorphic to the iterated strict transform, compatibly with the quotient maps from the pulled-back module. The proof shows that both quotient maps are epimorphisms that become isomorphisms off the union and that neither target has nonzero local sections supported in the union, so the two maps have the same kernel. `exists_baseChange_iso_sheaf_iso_comp` packages this with the identification of the two base changes and its two projection formulas.

For two successive blowups, in `I` on `S` and in `J` on the blowup, `preimage_exceptionalPreimage_union_blowUp` computes the union of exceptional preimages as the inverse image of `Supp J ∪ Supp (exceptionalIdeal I)` in the intermediate blowup. `exists_baseChange_iso_sheaf_iso_comp_blowUp` specializes the comparison to a third blowup in `K` with `Supp K = Supp I ∪ b(Supp J)` and an identification `e` of the composite with it; `hZ` is discharged, but the vanishing hypothesis `hQJ` is still assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
