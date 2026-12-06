# Invariance of K-flatness under isomorphism

Module `StacksFrontier.Homology.KFlat.Iso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `CochainComplex.StacksKFlat.of_iso` transports K-flatness along an isomorphism of module complexes over a commutative ring. Tensoring with the isomorphism gives an isomorphism of total complexes against every acyclic test complex. Thus acyclicity, and hence the K-flat test, is unchanged.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/Iso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.of_iso` is `CochainComplex.StacksKFlat.of_iso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
