# Affine cover sizes and bounds for inverse images

Module `StacksFrontier.AlgebraicGeometry.Cohomology.AffineCoveringNumber.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The number `minimalAffineCoverCardinality U` is the least size of a finite affine cover of an open U, with value zero if there is no finite affine cover; it has the same definition as the imported `AlgebraicGeometry.minimalAffineCoverCardinality` but is a separate constant. `FiniteAffineCoversWithBound` records a quasi-compact quasi-separated morphism f over a quasi-compact base, with a chosen nonempty finite affine cover of the base and finite affine covers of the inverse images. `localBound` takes the maximum of the subset size plus the affine covering number of the corresponding intersection inside an inverse image; `bound` maximizes over base opens. These are data and formulas, not a cohomology vanishing theorem: the module docstring announces a finite affine cover lemma and the vanishing results of Tag 01XI, none of which is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoveringNumber/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 21 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
