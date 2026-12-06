# Binary direct sums of quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.BiproductQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The direct sum of two quasi-coherent sheaves of modules over a sheaf of rings on a topological space is quasi-coherent.

`AlgebraicGeometry.directSum_isQuasicoherent` supplies the instance for the binary biproduct of sheaves of modules. `AlgebraicGeometry.directSum_isQuasicoherent_scheme` specializes it to two modules over the structure sheaf of a scheme.

The proof refines the covers admitting presentations of the two modules to a common cover by intersections. Restriction commutes with the binary biproduct, and the biproduct of two local cokernel presentations is a presentation with the disjoint unions of the original generator and relation index types. Quasi-coherence then follows from the local presentations.

The file cites Tag 01BF for this binary direct sum result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/BiproductQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
