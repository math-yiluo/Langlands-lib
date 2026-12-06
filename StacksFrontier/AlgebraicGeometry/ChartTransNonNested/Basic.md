# Gluing chart module transitions over a refinement

Module `StacksFrontier.AlgebraicGeometry.ChartTransNonNested.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `U i` be opens of a scheme `X` and `L : κ → X.Opens` a family of opens. `IsRefinedBy L T` says that `T` is covered by the `L m` with `L m ≤ T`; if `L` refines each meet `L k ⊓ L k'`, it refines `T ⊓ T'` whenever it refines `T` and `T'` (`IsRefinedBy.inf`). For `f : X ⟶ S`, the preimages of the affine opens of `S` refine every `f⁻¹(T)` and every meet of two of them (`isRefinedBy_preimage_affineOpens`, `isRefinedBy_inf_preimage_affineOpens`), although they need not form a basis of `X`.

`RefinementData X U` consists of charts `hom i : chart i ⟶ X` with modules `sheaf i`, a family `L` refining each `U i` and each meet of two of its members, and for each `L k ≤ U i ⊓ U j` an isomorphism `loc k i j` between the pushforwards (`pushforwardVal`) of the `i`-th and `j`-th modules over the opens below `L k`. These isomorphisms must compose over a single `L k` (`loc_comp`) and must not change when `L k` is shrunk (`loc_mono`).

The members `L m ≤ U i ⊓ U j` (`pairIndex`) cover `U i ⊓ U j` (`le_iSup_pairIndex`), and their comparisons (`pairLoc`) agree over any open below two of them (`pairLoc_app_eq`): cover the open by its meets with members below both, apply `loc_mono`, and use that the target is a sheaf (`isSheaf_pushforwardVal`). Gluing gives `transEquiv` on `U i ⊓ U j` and the comparison `trans i j` over every open `V` below `U i` and `U j`, equal to the comparison of `L k` whenever `V ≤ L k` (`trans_app_of_le`). It commutes with restriction by naturality of the glued isomorphism (`trans_map`), and satisfies the cocycle condition for any three charts (`trans_trans`), checked on the cover of `V` by the meets `V ⊓ L n` with `L n ≤ U i ⊓ U j ⊓ U l` through `trans_app_of_le` and `loc_comp`. `toChartGlueData` packages these as a `SchemeModuleGlue.ChartGlueData`, with `simp` lemmas for its fields. No affineness or separatedness of `U i ⊓ U j` is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartTransNonNested/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
