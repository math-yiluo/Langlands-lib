# A dimension bound for global functions on a finite reduced scheme

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.ReducedFiniteSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be an algebraically closed field and `g : Z → Spec k` finite, with Z reduced and its point set finite. `AlgebraicGeometry.finrank_globalSections_le_natCard_of_isReduced` gives `dim_k Γ(Z, 𝒪_Z) ≤ |Z|`, with the k-algebra structure given by g. The finite reduced k-algebra of global functions is a product of its residue fields at maximal ideals. Each is finite over k, hence has k-dimension one, and the maximal ideals inject into the points of the affine scheme Z. The statement is an inequality for global functions, not an equality or a bound for sections of an arbitrary module.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/ReducedFiniteSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
