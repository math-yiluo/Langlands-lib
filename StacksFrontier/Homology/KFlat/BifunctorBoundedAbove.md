# K-flatness of bounded-above complexes for a bifunctor

Module `StacksFrontier.Homology.KFlat.BifunctorBoundedAbove`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a bifunctor `F : A ⥤ B ⥤ D` additive in each variable, with `D` abelian, `B` having a zero object and binary biproducts, and all total complexes defined, `kFlat_single_of_exact`: an object `M` of `B` placed in one degree is K-flat for `F` if the complex `p ↦ F(Gᵖ, M)` (`rowComplex`) is acyclic for every acyclic `G`. The comparison `mapBifunctorSingleIso` identifies the double complex with one concentrated in a single row, whose total complex is a shift of that row. K-flatness is invariant under isomorphism and holds for the middle complex of a degreewise split short exact sequence with K-flat ends.

The theorem `kFlat_of_isStrictlyLE` extends the single-degree criterion to a bounded-above complex when each term, placed in its degree, is K-flat. Its finite brutal truncations are K-flat by the degreewise split filtration. Their sequential colimit is the original complex. The theorem assumes that the partial bifunctors preserve sequential colimits and that such colimits of acyclic complexes remain acyclic, so the total complex test passes to the colimit (`kFlat_of_isColimit`, for a colimit of any shape).

The module docstring also lists the outer implications of two-out-of-three in a degreewise split sequence and a separate statement for complexes bounded on both sides; these are not in the file, the bounded case being only a private step of the proof.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.5.1 | `truncDiagram` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorBoundedAbove.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 23 are kept. The 4 left out are not needed by the results for which the extract is made: `CochainComplex.KFlatBifunctor.kFlat_X₁_of_degreewiseSplit`, `CochainComplex.KFlatBifunctor.kFlat_X₃_of_degreewiseSplit`, `CochainComplex.KFlatBifunctor.kFlat_of_isStrictlyLE_of_isStrictlyGE`, `CochainComplex.KFlatBifunctor.totFunctor_obj`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
