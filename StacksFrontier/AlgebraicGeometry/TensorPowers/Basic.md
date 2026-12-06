# Integer tensor powers of invertible module sheaves

Module `StacksFrontier.AlgebraicGeometry.TensorPowers.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module sheaf over a commutative ring sheaf on a site, this file constructs the integer tensor powers and their addition isomorphisms. Here `𝒪 : Cᵒᵖ ⥤ CommRingCat` has underlying ring presheaf a sheaf (`h𝒪`), and the site has weak sheafification of abelian-group presheaves, with the maps inverted by sheafification characterized by local bijectivity.

- `isInvertible_iff_isEquivalence_tensorLeft` identifies the library's sheaf-level `IsInvertible` with left tensoring being an equivalence. `tensorInverse` chooses a two-sided inverse, whose underlying sheaf is `tensorInv`.
- `unitIso` and `tensorIso` identify the monoidal unit and tensor product with `SheafOfModules.unit` and the sheafified tensor functor.
- `tensorPow` iterates the sheaf tensor product of `L` in nonnegative degree and of the chosen inverse in negative degree; `tensorPow_natCast` says that in nonnegative degree it is the iterated tensor product of `L`, by `rfl`. `tensorPowZeroIso`, `tensorPowOneIso` and `tensorPowSuccIso` give `L^⊗0 ≅ 𝒪`, `L^⊗1 ≅ L` and `L^⊗(n + 1) ≅ L^⊗n ⊗ L`.
- `tensorPowAddIso` gives `L^⊗n ⊗ L^⊗m ≅ L^⊗(n + m)` for integer exponents. `tensorPowAddIsoSheaf` expresses it using the sheafified tensor functor explicitly.
- `isInvertible_tensorPow` makes every power invertible, with `tensorPowMulNegIso` exhibiting the product with the opposite power as the unit; `tensorInvMulIso` is `L ⊗ L⁻¹ ≅ 𝟙`. `isInvertible_tensor` gives closure under tensor product.

The file applies the monoidal construction of integer powers using `tensorLeftFunctorIso`, which identifies the sheafified tensor functor with monoidal left tensoring.

The statements using monoidal notation use the library's local monoidal instance. The addition results give the isomorphisms of Tag 01CU. Their associativity and commutativity constraints are not proved. The module docstring also announces the formula for negative powers, the invertibility of the inverse and the identification of the inverse with the dual; these are not in the file.

References include Tag 01CS, clause (1) of Tag 01CT, and Tag 01CU.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowers/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 17 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.isInvertible_tensorInv`, `AlgebraicGeometry.SheafOfModules.tensorInvIsoIhomUnit`, `AlgebraicGeometry.SheafOfModules.tensorPowNegOneIso`, `AlgebraicGeometry.SheafOfModules.tensorPowNegOneIsoIhomUnit`, `AlgebraicGeometry.SheafOfModules.tensorPowPredIso`, `AlgebraicGeometry.SheafOfModules.tensorPow_neg_natCast_succ`, `AlgebraicGeometry.SheafOfModules.tensorPow_zero`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
