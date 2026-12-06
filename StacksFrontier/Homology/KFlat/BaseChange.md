# The projection formula for modules under scalar extension

Module `StacksFrontier.Homology.KFlat.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : R →+* R'` be a homomorphism of commutative rings in one universe, and write `ρ` for restriction of scalars along `φ`. For an `R'`-module `V` and an `R`-module `W`, `projectionFormulaIso` gives an isomorphism of `R`-modules

    ρ(V ⊗_{R'} (R' ⊗_R W)) ≅ ρ(V) ⊗_R W

by cancelling scalar extension against the `R'`-action. `projectionFormulaIso_hom_tmul` computes it on pure tensors, `v ⊗ (r' ⊗ w) ↦ (r' • v) ⊗ w` (by `rfl`); `projectionFormulaIso_natural_left` proves naturality in `V`, checked on pure tensors.

The module docstring announces that base change preserves K-flat complexes; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `HomologicalComplex.ι_tensorObj_d`, `baseChangeTensorIso`, `baseChangeTensorIsoX`, `baseChangeTensorIsoX_comm`, `baseChangeTensorIsoX_hom_ι`, `baseChangeTensorIsoX_inv_ι`, `kFlat_baseChange`, `projectionFormulaIso_natural_right`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
