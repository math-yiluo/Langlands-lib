# Extending null-homotopies along exhaustive filtrations

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HomotopyExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules over a DG algebra A over a commutative ring, `DifferentialGradedModule.commutatorHom` sends a right A-linear degree −1 map h : M → N to the DG map d_N h + h d_M. `leftOrthogonal_acyclic_iff` says that M is left orthogonal to the acyclic objects of K(A) exactly when every DG map from M to an acyclic module is null-homotopic. In `exists_homotopy_zero_extension`, let F₁ ↪ F₂ ↠ Q be exact with admissible inclusion, and suppose all DG maps Q → N are null-homotopic. Any prescribed null-homotopy of the restriction of g : F₂ → N to F₁ extends to a null-homotopy of g. Extend it first using a graded retraction of the inclusion, then subtract its commutator from g; the remaining map descends to Q, so a null-homotopy there supplies the correction.

`leftOrthogonal_acyclic_of_admissibleFiltration` applies this to a compatible sequence of injective stages Fᵢ → P whose images exhaust P, with admissible transition inclusions Fᵢ ↪ Fᵢ₊₁ and DG cokernels Qᵢ. If F₀ and all Qᵢ are left orthogonal to acyclics in K(A), then so is P. For a map from P to an acyclic module, recursively extend the null-homotopies from the bottom stage and glue them over the union. The extension of the prescribed homotopy, rather than mere existence stage by stage, ensures the gluing.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HomotopyExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
