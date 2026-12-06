# Lower stupid truncations and successive triangles

Module `StacksFrontier.Algebra.Homology.StupidTruncationLE`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an embedding `e` of complex shapes with `e.IsTruncLE`, in a category with zero morphisms and a zero object, a map `f : K ⟶ L` to a complex strictly supported on the retained degrees induces `descStupidTrunc K e f : K.stupidTrunc e ⟶ L`. In retained degrees it is the identification of terms followed by `f` (`descStupidTrunc_f`); in discarded degrees the target is zero. The projection `K ⟶ σ^{≤p}K` is `HomologicalComplex.stacksπStupidTrunc`, from an imported file.

For cochain complexes indexed by ℤ, `stupidTruncLEMapLE` gives `σ^{≤b}K ⟶ σ^{≤a}K` for `a ≤ b`, invertible in degrees `n ≤ a` (`isIso_stupidTruncLEMapLE_f`). `stupidTruncLEι` includes the top term `(single p).obj (Kᵖ)` in `σ^{≤p}K`; it is an isomorphism when `K` is strictly concentrated in degrees `≥ p` (`isIso_stupidTruncLEι`), and the projection `K ⟶ σ^{≤p}K` is an isomorphism when `K` is strictly concentrated in degrees `≤ p` (`isIso_πStupidTruncLE`).

In an abelian category, for `p' + 1 = p`, `stupidTruncLEShortComplex_shortExact` proves that `0 ⟶ (single p).obj (Kᵖ) ⟶ σ^{≤p}K ⟶ σ^{≤p'}K ⟶ 0` is short exact. The proof checks the sequence degreewise, splitting it by the inclusion of the top term in degree `p` and by the comparison isomorphisms below it. With a derived category, rotating the triangle of this sequence gives `exists_distTriang_stupidTruncLE`: a distinguished triangle `σ^{≤p}K ⟶ σ^{≤p'}K ⟶ (Kᵖ)⟦1 - p⟧ ⟶ (σ^{≤p}K)⟦1⟧` whose first map is `stupidTruncLEMapLE`, with `Kᵖ` placed in degree 0; `singleShiftOneIso` identifies the third object with the shift by 1 of `Kᵖ` placed in degree `p`. The ℕ-indexed stages `stupidFiltration` give these triangles for `p > 0` (`exists_distTriang_stupidFiltration`).

The module docstring also announces the tower of quotient truncations as a functor `ℤ ⥤ CochainComplex C ℤ`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/StupidTruncationLE.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 23 are kept. The 3 left out are not needed by the results for which the extract is made: `StacksDraft.StupidTruncation.epi_πStupidTrunc`, `StacksDraft.StupidTruncation.stupidTruncLETower`, `StacksDraft.StupidTruncation.π_stupidTruncLEMapLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
