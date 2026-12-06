# Semilinearity of the module germ map

Module `StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, an `𝒪_X`-module L, an open U, a point y ∈ U and sections `r ∈ Γ(X, U)`, `t ∈ Γ(L, U)`, `AlgebraicGeometry.Scheme.Modules.stacks_germ_smul` states that the germ of `r • t` at y is the germ of r times the germ of t in the stalk of L. It is the semilinearity of the germ map of the underlying presheaf of modules. No local freeness or invertibility of L is assumed.

The module docstring also announces stalk bases, trivializations near a point and results on them, the semilinearity of specialization maps and an order-of-vanishing lemma; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/MeromorphicOrder/Stalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.stalkSpecializes_smul`, `AlgebraicGeometry.Scheme.ord_algebraMap_of_isUnit`, `Stacks.Divisors.IsStalkBasis`, `Stacks.Divisors.IsStalkBasis.smul_of_isUnit`, `Stacks.Divisors.IsTrivializedNear`, `Stacks.Divisors.exists_isUnit_smul_eq`, `Stacks.Divisors.isStalkBasis_germ_of_bijective_smul`, `Stacks.Divisors.isTrivializedNear_of_bijective_smul`, `Stacks.Divisors.isTrivializedNear_unit`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.germ_smul` is `AlgebraicGeometry.Scheme.Modules.stacks_germ_smul` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
