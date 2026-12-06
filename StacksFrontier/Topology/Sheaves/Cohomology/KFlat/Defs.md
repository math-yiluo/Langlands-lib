# K-flat complexes on a ringed site

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (C, J) be a site and R a sheaf of commutative rings on it. The file defines K-flatness of a complex of sheaves of R-modules.

`Stacks.SheafOfModules.IsKFlat` says that a cochain complex K of sheaves of R-modules, indexed by ℤ, is K-flat when for every acyclic cochain complex F of sheaves of R-modules the total complex of F ⊗ K is acyclic. The tensor product is `sheafTensor`, the sheafification of the sectionwise tensor product U ↦ F(U) ⊗_{R(U)} G(U), and the total complex is `Stacks.SheafOfModules.Tensor.tensorComplex`, with K in the second slot. The abbreviation unfolds directly to this acyclicity condition.

The setup assumes weak sheafification for abelian groups with local bijectivity characterizing sheafification equivalences, binary biproducts, additivity of the tensor in each variable, and the existence of the countable coproducts for the tensor total complexes.

This is the ringed-site formulation of Tag 06Y9, which is stated for a ringed space.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Y9](https://stacks.math.columbia.edu/tag/06Y9) | `IsKFlat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
