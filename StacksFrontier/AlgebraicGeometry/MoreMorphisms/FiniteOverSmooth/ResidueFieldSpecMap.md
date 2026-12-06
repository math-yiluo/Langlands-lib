# Residue-field maps for the spectrum of a ring map

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldSpecMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring homomorphism `φ : R ⟶ S` and a prime `𝔮` of `S`, the scheme residue-field map of `Spec φ` at `𝔮` agrees with `Ideal.ResidueField.map` from `κ(φ⁻¹(𝔮))` to `κ(𝔮)`, under the isomorphisms `Scheme.Spec.residueFieldIso` (`AlgebraicGeometry.residueFieldMap_specMap`). Both come from the same local-ring map after identifying the stalks with the localizations at the prime and its contraction. The file also gives the elementwise equality (`AlgebraicGeometry.residueFieldMap_specMap_apply`), and a form in which the prime below is named separately (`AlgebraicGeometry.residueFieldMap_specMap_apply_of_eq`). Tag 052E uses this identification.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/ResidueFieldSpecMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
