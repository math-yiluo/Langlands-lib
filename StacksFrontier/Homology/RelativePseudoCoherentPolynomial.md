# Relative pseudo-coherence of a polynomial extension

Module `StacksFrontier.Homology.RelativePseudoCoherentPolynomial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`PseudoCoherence.isModuleRelativelyPseudoCoherent_mvPolynomial_of_relative`: let A be a finite-type algebra over a commutative ring R that is pseudo-coherent relative to R as a module over itself (`IsModuleRelativelyPseudoCoherent`, Stacks 065I). Then for every n the polynomial ring A[y₁, …, yₙ] is pseudo-coherent relative to R.

The proof applies Stacks 067D (`relativelyPseudoCoherent_iff_of_comp`) to the tower R → A → A[y₁, …, yₙ]; its top step is relatively pseudo-coherent by the imported `isModuleRelativelyPseudoCoherent_mvPolynomial_self`. The module docstring also announces a statement in a fixed degree m, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/RelativePseudoCoherentPolynomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `PseudoCoherence.isModuleRelativelyPseudoCoherentFrom_mvPolynomial_of_relative`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
