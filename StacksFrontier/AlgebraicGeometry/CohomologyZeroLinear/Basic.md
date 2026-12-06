# Degree-zero cohomology over a field is global sections linearly

Module `StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X → Spec k be a scheme over a field. `restrictScalarsOverBase` gives modules over Γ(X,𝒪ₓ) their k-action along the structure morphism. For any 𝒪ₓ-module F, `cohomologyOverFieldZeroLinearIso` identifies H⁰(X,F) with Γ(X,F) as k-modules. Global sections are left exact, so their zeroth right derived functor is global sections; restricting scalars along k → Γ(X,𝒪ₓ) carries that isomorphism to the asserted one. Here k and X live in the same universe.

The module docstring also announces the naturality of this isomorphism and a descent result for spans along faithfully flat extensions; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CohomologyZeroLinear/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.cohomologyOverFieldZeroLinearIso_cohomologyOverFieldMap`, `AlgebraicGeometry.cohomologyOverFieldZeroLinearIso_naturality`, `Submodule.eq_top_of_span_image_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
