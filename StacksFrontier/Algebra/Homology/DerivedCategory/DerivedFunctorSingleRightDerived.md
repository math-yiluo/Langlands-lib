# Classical derived functors from the derived value on a stalk

Module `StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorSingleRightDerived`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be abelian categories with chosen derived categories, A with enough injectives, and w : A ⥤ B additive. Suppose Rw with unit α is a right derived functor of the induced homotopy functor followed by localization, and every complex in A has a K-injective resolution. Then `Stacks.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived` gives Hⁿ(Rw(X[0])) ≅ Rⁿw(X), naturally in X, for n ≥ 0, where Rⁿw is Mathlib's classical `Functor.rightDerived`. The proof replaces the stalk by the chosen injective resolution of X extended by zero (`singleIsoResCompQh`) and uses invertibility of the unit there (`isIso_unit_app_resH_obj`, `resCompUnitIso`), then computes cohomology after applying w degreewise.

If Rw commutes with integer shifts, `singleShiftCompDerivedCompHomologyIsoRightDerived` gives the same identification with Rⁿw(X) for the stalk in degree a and cohomology in degree m when m − a = n. The existence of K-injective resolutions is a hypothesis. The module docstring also lists a lemma computing the components of the isomorphism; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/DerivedFunctorSingleRightDerived.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived_hom_app_res`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
