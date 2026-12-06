# Unbounded derived sections of sheaves of modules over an open

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedCategory.CohomologyOnAnOpenSubspace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in `TopCat.{u}`, O a sheaf of rings on X with values in `RingCat.{u}`, and U ⊆ X open. Complexes are unbounded and indexed by ℤ, and the derived categories of O-modules and of abelian groups are given by arbitrary `HasDerivedCategory` instances, not a fixed model.

## Main definitions and results

- `sectionsOnOpen O U`: the functor from sheaves of O-modules to abelian groups, M ↦ M(U), with the O(U)-module structure forgotten; `sectionsOnOpen_additive` makes it additive.
- `homotopySectionsOnOpen O U`: that functor applied termwise on the homotopy category of complexes of O-modules, followed by the localization to the derived category D(Ab).
- `hasRightDerivedFunctor_of_moduleKInjectives`: every functor S from the homotopy category of complexes of O-modules to any category has a total right derived functor with respect to quasi-isomorphisms. Sheaves of O-modules form a Grothendieck abelian category (`Stacks.SheafOfModules.sheafModulesGrothendieck`), so every complex K admits a quasi-isomorphism K → I to a K-injective complex (`enoughKInjectives`), and that suffices for a pointwise right derived functor.
- `derivedSectionsOnOpen O U`: RΓ(U, −) : D(O) ⥤ D(Ab), the total right derived functor of `homotopySectionsOnOpen O U`.

## Watch for

`hasRightDerivedFunctor_of_moduleKInjectives` is a theorem, not an instance; its docstring has the quasi-isomorphism going from a K-injective complex, while the proof uses K → I. The module docstring announces the comparison H^p(U, K) ≅ H^p(U, K|_U) of Tag 0D5V and the derived restriction to U; the file holds neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/CohomologyOnAnOpenSubspace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 5 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.OpenSubspace.cohomologyOnOpenIsoRestriction`, `Stacks.Cohomology.OpenSubspace.derivedRestriction`, `Stacks.Cohomology.OpenSubspace.derivedSectionsOnOpenSubspace`, `Stacks.Cohomology.OpenSubspace.homotopyRestriction`, `Stacks.Cohomology.OpenSubspace.homotopySectionsOnOpenSubspace`, `Stacks.Cohomology.OpenSubspace.sectionsOnOpenSubspace`, `Stacks.Cohomology.OpenSubspace.sectionsOnOpenSubspace_additive`, `Stacks.Cohomology.OpenSubspace.sectionsRestrictionIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
