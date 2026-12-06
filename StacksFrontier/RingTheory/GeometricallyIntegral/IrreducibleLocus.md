# Irreducibility as a property of affine fibres

Module `StacksFrontier.RingTheory.GeometricallyIntegral.IrreducibleLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Algebra.geometricallyIrreducibleFibreLocus_eq_fibreLocus`: for a ring map `A → C`, `Algebra.geometricallyIrreducibleFibreLocus A C` is by definition `Algebra.fibreLocus A C` for the property that `PrimeSpectrum R` is irreducible.
- `Algebra.irreducibleSpace_primeSpectrum_congr`: a ring isomorphism `R ≃+* S` gives `IrreducibleSpace (PrimeSpectrum R) ↔ IrreducibleSpace (PrimeSpectrum S)`, through the induced homeomorphism of spectra.

The module docstring announces constructibility of the geometrically irreducible fibre locus and the results leading to Stacks 05FT; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/IrreducibleLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Algebra.exists_basicOpen_geometricallyIntegral`, `Algebra.geometricallyIntegralFibreLocus_eq_fibreLocus`, `Algebra.isConstructible_geometricallyIntegralFibreLocus_of_spreadOut`, `Algebra.isConstructible_geometricallyIrreducibleFibreLocus`, `Algebra.isDomain_congr`, `Algebra.projective_of_geometricallyIntegral_fibres_of_spreadOut`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
