# Tensoring a dualizing complex by an invertible object

Module `StacksFrontier.RingTheory.Dualizing.Complexes.TensorInvertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian ring, with modules in the universe of `A` and the standard model of `D(A)`. `isDualizingComplex_derivedTensor_of_isLocallyShiftedUnit` proves that the canonical derived tensor product `X ⊗ᴸ L` of a dualizing complex `X` with an object `L` that is locally a shifted unit (every prime has a principal open `D(f)` on which `L` becomes `A_f` in some degree `n`) is a dualizing complex. The elements `f` with this property generate the unit ideal; on each `D(f)` the tensor product is a shift of the localized dualizing complex, and the criterion that being dualizing can be checked on such a cover gives the conclusion over `A`.

`isDualizingComplex_tensor_of_isInvertible` deduces that `X ⊗ L` is dualizing for every invertible object `L` of the chosen symmetric monoidal structure on `D(A)`, since invertible objects are exactly the locally shifted units.

The module docstring also lists the independence of derived base change from the choice of dualizing complex; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Complexes/TensorInvertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Dualizing.exists_isLocallyShiftedUnit_iso_derivedTensor`, `Dualizing.isDualizingComplex_derivedExtensionScalars_congr`, `Dualizing.isInvertible_of_derivedTensor_iso_single`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
