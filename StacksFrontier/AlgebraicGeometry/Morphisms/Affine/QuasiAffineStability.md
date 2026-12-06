# Quasi-affineness and principal-open tests

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineStability`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Scheme.isQuasiAffine_basicOpen` proves that a principal open of a quasi-affine scheme defined by a global function is quasi-affine. It is quasi-compact and immerses into the original scheme. Conversely, `Scheme.IsQuasiAffine.stacks_of_forall_exists_isQuasiAffine_basicOpen` proves quasi-affineness of a quasi-compact scheme covered by such quasi-affine principal opens: their retrocompactness gives quasi-separatedness, and the maps to the spectra of sections identify the canonical map locally with open immersions. `Scheme.IsQuasiAffine.of_span_eq_top` gives the same conclusion for a scheme whose principal opens of a family of global sections generating the unit ideal are quasi-affine; quasi-compactness comes from a finite subfamily.

`hasAffineProperty_isQuasiAffineHom` packages relative quasi-affineness as an affine-local property of the target, tested by quasi-affineness of the source over an affine target. The principal-open results establish its locality, yielding `isZariskiLocalAtTarget_isQuasiAffineHom`.

The module docstring also announces stability under composition and base change, a test on one affine open covering, and quasi-affineness of the source of a quasi-affine morphism to a quasi-affine scheme; these are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.1.1 | `hasAffineProperty_isQuasiAffineHom` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Affine/QuasiAffineStability.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.IsQuasiAffine.of_isQuasiAffineHom`, `AlgebraicGeometry.isQuasiAffineHom_iff_of_iSup_eq_top`, `AlgebraicGeometry.isQuasiAffineHom_isStableUnderBaseChange`, `AlgebraicGeometry.isQuasiAffineHom_isStableUnderComposition`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.IsQuasiAffine.of_forall_exists_isQuasiAffine_basicOpen` is `AlgebraicGeometry.Scheme.IsQuasiAffine.stacks_of_forall_exists_isQuasiAffine_basicOpen` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
