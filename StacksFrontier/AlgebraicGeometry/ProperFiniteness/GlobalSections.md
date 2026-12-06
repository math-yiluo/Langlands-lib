# The finite global-sections property for proper morphisms

Module `StacksFrontier.AlgebraicGeometry.ProperFiniteness.GlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`FiniteGlobalSectionsOfProper` is the property that every proper g : V → Spec A for a Noetherian commutative ring A induces a finite ring map Γ(Spec A, 𝒪) → Γ(V, 𝒪_V) (the degree-zero case of Tag 02O6 for the structure sheaf). This file states the property and gives its module-form consequence, not the proper finiteness proof.

For an arbitrary commutative ring A, `module_finite_globalSections` assumes that the section map of g is finite. It composes that map with the canonical isomorphism A → Γ(Spec A, 𝒪) to deduce that Γ(V, 𝒪_V) is a finite A-module for the resulting scalar action. No properness is needed when finiteness of the section map is supplied. The module docstring also announces the reduction of finiteness to finite type for universally closed morphisms and the affine case; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperFiniteness/GlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finite_appTop_iff_finiteType`, `AlgebraicGeometry.finite_appTop_of_isAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
