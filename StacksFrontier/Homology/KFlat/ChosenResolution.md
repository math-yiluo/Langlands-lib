# Choosing a K-flat resolution

Module `StacksFrontier.Homology.KFlat.ChosenResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structure `Resolution` packages a complex, a map to the given module complex, its K-flatness, and the quasi-isomorphism property of the map. The definition `chosenResolution` chooses all four pieces together from the K-flat resolution theorem over a commutative ring, so the asserted properties concern precisely the chosen map and complex. It does not specify a functorial choice.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/ChosenResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.Resolution` is `CochainComplex.StacksKFlat.Resolution` here; `CochainComplex.KFlat.Resolution.complex` is `CochainComplex.StacksKFlat.Resolution.complex` here; `CochainComplex.KFlat.Resolution.ctorIdx` is `CochainComplex.StacksKFlat.Resolution.ctorIdx` here; `CochainComplex.KFlat.Resolution.kFlat` is `CochainComplex.StacksKFlat.Resolution.kFlat` here; `CochainComplex.KFlat.Resolution.mk` is `CochainComplex.StacksKFlat.Resolution.mk` here; `CochainComplex.KFlat.Resolution.quasiIso` is `CochainComplex.StacksKFlat.Resolution.quasiIso` here; `CochainComplex.KFlat.Resolution.π` is `CochainComplex.StacksKFlat.Resolution.π` here; `CochainComplex.KFlat.chosenResolution` is `CochainComplex.StacksKFlat.chosenResolution` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
