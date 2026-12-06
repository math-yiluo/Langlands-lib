# Right tensoring with the cochain tensor unit

Module `StacksFrontier.Homology.TensorComplex.TensorUnitIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Tensoring an integer-indexed cochain complex on the right with the cochain tensor unit gives a functor naturally isomorphic to the identity on cochain complexes.

`trightCochainTensorUnitIso` constructs this isomorphism for `TrightCochain` evaluated at `HomologicalComplex.tensorUnit`. It assumes a preadditive monoidal category C with a zero object, all colimits, and preadditive monoidal structure `MonoidalPreadditive`.

Its components are the cochain right unitors. Naturality is proved degreewise using the formula on the tensor summand and naturality of the right unitor in C.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TensorComplex/TensorUnitIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
