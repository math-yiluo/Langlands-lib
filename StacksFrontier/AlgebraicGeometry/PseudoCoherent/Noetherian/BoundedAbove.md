# Boundedness above of pseudo-coherent objects on quasi-compact schemes

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.Noetherian.BoundedAbove`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `X` a quasi-compact scheme, `isBoundedAbove_of_isPseudoCoherentFrom` proves that an `m`-pseudo-coherent object `E` of `D(𝒪_X)` has `Hʲ(E) = 0` for all `j` above a single integer bound (`DerivedCategoryB.IsBoundedAbove E`). The statement also assumes that the derived categories of `𝒪_X`-modules and of their restrictions to the opens of `X` exist (`HasDerivedCategory` instances). Local strictly perfect approximations give such bounds on neighborhoods. Choose a finite subcover and a common upper bound for the finitely many local bounds. Above that bound cohomology restricts to zero on every member, so its support is empty and the module is zero. The bound need not be `m`; no Noetherian condition is required.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.2.1 | `isBoundedAbove_of_isPseudoCoherentFrom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/Noetherian/BoundedAbove.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
