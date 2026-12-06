# Cohomology after restriction and through a local model

Module `StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.RestrictHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations are in the namespace `Stacks.AlgebraicGeometry.PerfectCohomology`. `mapHomologyIso` gives `Hⁱ(F K) ≅ F(Hⁱ(K))` for a cochain complex `K` and an additive functor `F` between abelian categories preserving finite limits and colimits, by applying `F` to the short complex defining each cohomology. For an open `U` of a scheme `X` and a quasi-isomorphism `P ⟶ E|_U` of cochain complexes, from a complex `P` of modules on the restricted ringed space to the restriction of `E`, exactness of restriction (`RingedSpace.restrictModules`) then gives `strictModelHomologyIso`: `Hⁿ(P) ≅ Hⁿ(E)|_U`. If `E` represents `K` in the derived category, `derivedHomologyRestrictIso` gives `Hⁿ(P) ≅ Hⁿ(K)|_U`. The comparison needs a quasi-isomorphism, not strict perfectness of `P`.

`restrictModulesIsoRestrict` identifies `RingedSpace.restrictModules X U` with `Scheme.Modules.restrictFunctor U.ι`. `isZero_stalk_of_isZero` shows a zero module has zero stalks. With these and the identification of stalks on an open, `notMem_supp_of_isZero_restrictModules` shows that if the restriction of a module to `U` vanishes, no point of `U` lies in its support.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/RestrictHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
