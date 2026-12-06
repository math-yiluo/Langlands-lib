# Tensoring with acyclic K-flat module complexes

Module `StacksFrontier.Homology.KFlat.AcyclicModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring \(R\), `kFlatLeft_of_kFlat` uses the symmetry of tensor product to move K-flatness to the first variable. `acyclic_tensorObj_of_kFlat_of_acyclic` then shows that for acyclic K-flat \(C\), the total complex \(G\otimes_R C\) is acyclic for every \(G\): use a K-flat resolution of \(G\) in the first variable and preserve its quasi-isomorphism by K-flatness in the second.

`acyclic_tensorObj_extendScalars_of_kFlat_of_acyclic` proves acyclicity of \(G\otimes_S(S\otimes_R C)\) for arbitrary \(G\) over \(S\), for a homomorphism \(R\to S\) of commutative rings. The projection formula after restriction of scalars identifies the result with a tensor product against \(C\) over \(R\), and restriction reflects acyclicity. Flatness of the scalar map is not assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/AcyclicModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.acyclic_tensorObj_extendScalars_of_kFlat_of_acyclic` is `CochainComplex.StacksKFlat.acyclic_tensorObj_extendScalars_of_kFlat_of_acyclic` here; `CochainComplex.KFlat.acyclic_tensorObj_of_kFlat_of_acyclic` is `CochainComplex.StacksKFlat.acyclic_tensorObj_of_kFlat_of_acyclic` here; `CochainComplex.KFlat.kFlatLeft_of_kFlat` is `CochainComplex.StacksKFlat.kFlatLeft_of_kFlat` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
