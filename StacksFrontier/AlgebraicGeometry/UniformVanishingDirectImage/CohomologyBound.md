# A cohomology vanishing bound from finite covers

Module `StacksFrontier.AlgebraicGeometry.UniformVanishingDirectImage.CohomologyBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite family of opens U i with union W, `isZero_cohomology_of_cover_bound_of_iSup_eq` assumes that all nonempty finite intersections of the U i are quasi-compact, and that within each U i the intersection of two affine opens is affine. If every nonempty set s of indices satisfies |s| + affineCoverNum(⋂_{i ∈ s} U i) − 1 ≤ d, then Hᵖ(W, F) = 0 for all p ≥ d and every quasi-coherent 𝒪_X-module F. The proof bounds the cohomology of each intersection by its affine covering number (the Ext form of Tag 01XI over a quasi-compact open) and combines the bounds by the Mayer–Vietoris induction over the cover; in degree 0 the hypothesis forces every U i, hence W, to be empty.

`isZero_cohomology_of_affine_cover_bound` specializes to affine U i and uses supplied affine covers of each nonempty finite intersection, of size c with |s| + c − 1 ≤ d, to bound its affine covering number and show its quasi-compactness. The compactness lemmas `isCompact_iSup_of_finite` and `isCompact_finsetInf_of_isQuasiSeparated` cover finite unions and nonempty finite intersections within a quasi-separated region.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 3.2.3 | `isZero_sheafCohomology_of_affineCoverNum_le` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/UniformVanishingDirectImage/CohomologyBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
