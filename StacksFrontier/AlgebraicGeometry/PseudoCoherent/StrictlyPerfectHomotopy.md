# Vanishing cohomology makes the map to cycles epimorphic

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StrictlyPerfectHomotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cochain complex F of module sheaves, if its degree-i cohomology is zero, `epi_toCycles_of_isZero_homology` proves that the canonical map from F in degree i−1 to the degree-i cycles is epi. Its cokernel is exactly the degree-i cohomology. The module docstring describes a degree-by-degree construction of null homotopies and a local factorization result; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectHomotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_local_factorization_of_isZero_homology`, `CochainComplex.IsNullHomotopyAt`, `CochainComplex.isNullHomotopyAt_of_isZero`, `CochainComplex.nonempty_homotopy_zero_of_exists_lift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
