# Preservation of countable coproducts by derived localization

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Coproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian category with exact countable direct sums, expressed by the library's structure `HasExactCountableDirectSums A`: countable coproducts exist in A and, for every countable J in `Type`, the coproduct functor on J-indexed families preserves finite limits and finite colimits. Then `derivedCategory_Q_preservesCoproductsOfShape` proves that Q : C(A) ⥤ D(A), from cochain complexes to the derived category, preserves J-indexed coproducts for every countable J (Tag 0A5L).

## Main definitions and results

- `homotopyCategory_hasCoproductsOfShape` and `homotopyCategory_quotient_preservesCoproducts`: if A has J-coproducts (J countable), so does K(A), and the quotient C(A) ⥤ K(A) preserves them; no exactness is used.
- `homotopyCategory_homologyFunctor_preservesCoproducts` and `homotopyCategory_quasiIso_stableUnderCoproducts`: under `HasExactCountableDirectSums A`, each Hⁿ on K(A) commutes with countable coproducts, so the quasi-isomorphisms are stable under them.
- `derivedCategory_Qh_preservesCoproductsOfShape`: Qh : K(A) ⥤ D(A) then preserves countable coproducts.
- General results: `functor_pi_isLocalization_of_hasLeftCalculusOfFractions` (a product of localizations, for any index type in `Type`, is a localization when each class has a left calculus of fractions), its consequence `localizationFunctorCategory_discrete_isLocalization_of_countable` for J-indexed families, `localization_preservesCoproductsOfShape` (for countable J, a localization of a category with J-coproducts at a class containing identities and stable under J-coproducts preserves them, provided J-indexed families also localize), and `isColimit_mapCofan_of_exists_map_bijective` (a functor carries a colimit cofan to a colimit cofan when every object of the target is isomorphic to the image of an object I such that the functor is bijective on morphisms into I).
- `exists_map_bijective_Qh_of_exists_quasiIso_isKInjective`: if every complex has a quasi-isomorphism to a K-injective complex, every object of D(A) is isomorphic to Qh of some I with Qh bijective on morphisms into I. `exists_map_bijective_Qh` supplies the hypothesis when A has enough injectives and exact products indexed by ℕ.

## Proofs

Maps and homotopies out of a termwise coproduct of complexes assemble from those on the summands. Exactness of countable coproducts gives commutation with cohomology. The localization step is the colimit dual of Mathlib's `Localization.preservesProductsOfShape`, with the finiteness of Mathlib's product of localizations replaced by a left calculus of fractions. Finally Q is the quotient followed by Qh.

## Watch for

- `HasExactCountableDirectSums` is passed as an explicit argument, not found as an instance.
- The countable index types are in `Type`; the homotopy-category step (`HomotopyCategoryCoproduct.cleanColimit`) allows any universe.
- The module docstring also announces that D(A) has countable coproducts computed by termwise direct sums, and that Q preserves coproducts of every shape when A has enough injectives; these statements are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 2.3.6 | `isColimitCoconeOfAdj` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Coproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 56 declarations of the source file 53 are kept. The 3 left out are not needed by the results for which the extract is made: `derivedCategory_Q_preservesCoproductsOfShape_of_enoughInjectives`, `derivedCategory_hasCountableCoproducts`, `derivedCategory_termwiseDirectSum_isColimit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
