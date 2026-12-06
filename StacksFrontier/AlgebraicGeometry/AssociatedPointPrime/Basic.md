# Scalars from sections acting on a stalk

Module `StacksFrontier.AlgebraicGeometry.AssociatedPointPrime.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `𝒪_X`-module `F` on a scheme `X`, an open `U`, a point `x ∈ U` and `r : Γ(X, U)`, `smul_stalk_eq` states that `r` acts on the stalk `F_x` as its germ in `𝒪_{X,x}` does; with the module structures given by `stalkModule` and `sectionsStalkModule`, this holds by definition.

The `Γ(X, U)`-module structure on the stalk, the linear germ map `germₗ` and the presentation of the stalk as a localization of `Γ(F, U)` (`isLocalizedModule_germₗ`) are imported from `Stacks.ModuleStalkSpecialization` and re-exported here. The module docstring announces that, for `X` locally Noetherian, `F` quasi-coherent and `U` affine, `x` is an associated point of `F` exactly when its prime is an associated prime of `Γ(F, U)`; this is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AssociatedPointPrime/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.AssociatedPointPrime.associatedPrimes_eq_image_associatedPoints`, `Stacks.AlgebraicGeometry.AssociatedPointPrime.isAssociatedPoint_iff_mem_associatedPrimes`, `Stacks.AlgebraicGeometry.AssociatedPointPrime.isAssociatedPoint_of_mem_associatedPrimes`, `Stacks.AlgebraicGeometry.AssociatedPointPrime.isSchemeAssociatedPoint_iff_mem_associatedPrimes`, `Stacks.AlgebraicGeometry.AssociatedPointPrime.mem_associatedPrimes_of_isAssociatedPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
