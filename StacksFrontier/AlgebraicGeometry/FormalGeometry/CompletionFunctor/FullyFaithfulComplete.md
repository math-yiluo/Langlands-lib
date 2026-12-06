# Finiteness of coherent cohomology over a Noetherian ring base

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFunctor.FullyFaithfulComplete`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → Spec A proper over a Noetherian ring and F coherent, `moduleFinite_cohomologyOverBase` proves that Hᵖ(X,F) is finite over A in every degree p. The proof starts with finiteness over Γ(Spec A,𝒪), then restricts scalars along the inverse of the spectrum sections isomorphism: surjectivity of that ring map lets the same finite generators work over A.

No completeness hypothesis enters this result. The theorem on formal functions and the full faithfulness of the completion functor, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/FullyFaithfulComplete.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.completionSystem_map_eq`, `Stacks.Algebraization.eqToHom_hom_eq_zero_iff`, `Stacks.Algebraization.fullyFaithful_completionFunctor_of_isProper`, `Stacks.Algebraization.isIso_cohomologyToLimit_of_isProper_of_isAdicComplete`, `Stacks.Algebraization.isIso_globalSectionsToLimit_of_isProper`, `Stacks.Algebraization.rightDerived_map_completionProjection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
