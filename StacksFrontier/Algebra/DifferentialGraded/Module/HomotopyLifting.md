# Lifting null-homotopies through complete filtrations

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HomotopyLifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a right DG module I over a DG algebra A over a commutative ring, suppose Fᵢ is a decreasing filtration of I by DG modules embedded injectively in I, with F₀ = I, admissible inclusions Fᵢ₊₁ ↪ Fᵢ, DG quotients Gᵢ, and zero intersection. Assume degreewise completeness: if homogeneous xᵢ ∈ Iⁿ satisfy xᵢ₊₁ − xᵢ ∈ Fᵢⁿ, some z ∈ Iⁿ satisfies z − xᵢ ∈ Fᵢⁿ for every i. If all Gᵢ are right orthogonal to acyclics in K(A), so is I (`DifferentialGradedModule.rightOrthogonal_acyclic_of_completeFiltration`). Right orthogonality is read through `rightOrthogonal_acyclic_iff`: every DG map from an acyclic module is null-homotopic.

For f : N → I with N acyclic, begin with the zero homotopy modulo F₀. If f − (dh + hd) lands in Fᵢ, factor it through Fᵢ (`exists_factor_of_range_le`) and take a null-homotopy of the induced map to Gᵢ. Lift that homotopy via a graded splitting of the quotient to correct h by a degree −1 map into Fᵢ (`exists_homotopy_mod_next_stage`). Degreewise completeness gives limits of these corrections, and separatedness makes the limit right A-linear and makes its residual vanish.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HomotopyLifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
