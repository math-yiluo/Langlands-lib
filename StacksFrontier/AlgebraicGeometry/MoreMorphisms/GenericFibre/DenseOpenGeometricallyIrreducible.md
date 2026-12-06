# Geometric irreducibility and dense opens

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.DenseOpenGeometricallyIrreducible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an integral scheme S with a subsingleton space of points, geometric irreducibility can be carried from a dense open to the ambient scheme. This target condition covers spectra of fields.

`AlgebraicGeometry.geometricallyIrreducible_of_dense_isOpenImmersion` shows that if an open immersion j into X has dense image and its composite to S is geometrically irreducible, then X is geometrically irreducible over S. `geometricallyIrreducible_of_dense_open` takes an open subscheme. `geometricallyIrreducible_dense_open_comp_iff` adds nonemptiness of X to obtain the equivalence with geometric irreducibility of a specified dense open.

In each base change along a field point of S, the projection to X is open by universal openness over S, so the inverse image of the dense open is dense. That inverse image is the base change of U, hence irreducible, and its closure, the whole base change of X, is irreducible.

`geometricallyIrreducible_fiberToSpecResidueField_of_dense_open` applies the extension direction to a fibre when the trace of an open from the total space is dense and geometrically irreducible over the residue field.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/DenseOpenGeometricallyIrreducible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
