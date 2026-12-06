# Pointwise equality from equality of composites

Module `StacksFrontier.AlgebraicGeometry.Morphisms.HenselianLocalFinitePiece`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Scheme.Hom.stacks_apply_eq_of_comp_eq`: if a ≫ b = c for morphisms of schemes, then b (a x) = c x for every point x of the source. It is proved by rewriting with the evaluation of a composite.

The finite open neighbourhood over a henselian local base that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/HenselianLocalFinitePiece.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsAffineOpen.mem_opensRange_specAway_fromSpec_iff`, `AlgebraicGeometry.exists_isFinite_forall_eq_of_locallyQuasiFinite`, `AlgebraicGeometry.exists_isFinite_forall_eq_of_opens`, `AlgebraicGeometry.isFinite_iso_hom_comp_iff`, `RingHom.QuasiFiniteAt.comp_ringEquiv`, `RingHom.quasiFiniteAt_iff_quasiFinite_comp`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Hom.apply_eq_of_comp_eq` is `AlgebraicGeometry.Scheme.Hom.stacks_apply_eq_of_comp_eq` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
