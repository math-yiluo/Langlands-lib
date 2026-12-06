# The sign-free shift comparison in the DG module variable

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG (A, B)-bimodule N and a right DG A-module M, `DifferentialGraded.Bimodule.tensorShiftIso` returns the DG B-module isomorphism (M ⊗_A N)[k] ≅ M[k] ⊗_A N for any integer k, together with the formula that its forward map sends x ⊗ y to the same pure tensor. There is no sign on pure tensors in this comparison, which shifts the module variable.

The tensor universal property gives the maps from balanced bilinear pairings built from the pure tensor maps on the same underlying modules. The signs in the differential compatibility cancel against the change of degree in M. The construction in the forward direction also uses the cancellation of opposite shifts. The composites agree with the identities on pure tensors, so uniqueness for the tensor product gives the two inverse laws.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQN](https://stacks.math.columbia.edu/tag/0FQN) | `tensorShiftIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
