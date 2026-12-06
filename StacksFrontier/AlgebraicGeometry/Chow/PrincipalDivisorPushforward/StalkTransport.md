# Transport of stalk maps along equalities of points

Module `StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf of commutative rings F and an equality h : x = y of points, `eqToHom_stalkCongr` identifies the `eqToHom` of the induced equality of stalks with the inverse of Mathlib's stalk congruence `F.stalkCongr` for the reversed equality y = x, and `stalkCongr_inv_hom` identifies that inverse with the forward map for the reversed equality. For a morphism of schemes f and an equality f(x) = y, `stalkMap_cast_target` describes the stalk map of f transported to have source the stalk at y: the congruence from the stalk at y to the stalk at f(x) followed by the original stalk map. Each proof reduces to the case of a reflexive equality.

The module docstring also announces transport results for function fields, orders of vanishing and residue degrees; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPushforward/StalkTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 3 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
