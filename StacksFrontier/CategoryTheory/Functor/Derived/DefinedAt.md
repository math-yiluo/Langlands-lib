# Pointwise derived values, derivability and computing objects

Module `StacksFrontier.CategoryTheory.Functor.Derived.DefinedAt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : D ⥤ D′ and let W be a class of arrows of D. At X the right diagram sends a W-arrow X ⟶ Y to F(Y), and the left diagram sends a W-arrow Y ⟶ X to F(Y). Transition maps come from arbitrary commuting triangles in the under or over category.

`CategoryTheory.Functor.IsRightDerivedValueAt` requires a cocone with a section of the leg at an index s₀. For any index s, there must be arrows from s and s₀ to a common t so that the transition F(s) ⟶ F(t) factors as the leg from F(s) to the cocone vertex, the section to F(s₀), and the transition to F(t). The dual predicate `CategoryTheory.Functor.IsLeftDerivedValueAt` requires a cone, a retraction of its leg at s₀, and the dual factorization from a common earlier index. `CategoryTheory.Functor.IsRightDerivable` asks for such a right value at every X. If W contains identities, `CategoryTheory.Functor.ComputesRightDerived` and `CategoryTheory.Functor.ComputesLeftDerived` additionally require invertibility of the appropriate leg at the identity of X.

The right-hand equivalences `isRightDerivedValueAt_iff`, `exists_isRightDerivedValueAt_iff` and `computesRightDerived_iff` identify the witnesses with essential constancy of the outgoing diagram, by rearranging the same factorization data. In particular `IsRightDerivedValueAt.isColimit` uses the essential-constancy witness to show that the given cocone is a colimit. These are pointwise conditions; they do not construct a functor on the localization. The module docstrings also announce a left-derivability predicate, the identification of the incoming index category with a full subcategory of the over category, the statement that a left derived value is a limit, and the left-hand versions of the three equivalences; these are not in the file.

`CategoryTheory.MorphismProperty.underEquivStructuredArrow` identifies the outgoing index with the full subcategory of the ordinary under category on W-arrows. Its comparison functor `CategoryTheory.MorphismProperty.underToStructuredArrow` is shown to be full, faithful and essentially surjective. If W admits a left calculus of fractions, `CategoryTheory.MorphismProperty.isFiltered_under_of_hasLeftCalculusOfFractions` proves filteredness using identities for nonemptiness, the Ore condition for common targets, and cancellation for parallel arrows.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05S9](https://stacks.math.columbia.edu/tag/05S9) | `IsRightDerivedValueAt` |  |
| [05S9](https://stacks.math.columbia.edu/tag/05S9) | `IsLeftDerivedValueAt` |  |
| [05SV](https://stacks.math.columbia.edu/tag/05SV) | `IsRightDerivable` |  |
| [05SX](https://stacks.math.columbia.edu/tag/05SX) | `ComputesRightDerived` |  |
| [05SX](https://stacks.math.columbia.edu/tag/05SX) | `ComputesLeftDerived` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.2.1 | `IsRightDerivedValueAt` | (ii) |
| SGA | 4 XVII 5.5.5 | `IsRightDerivedValueAt` | right derivable at K |
| SGA | 4 XVII 5.5.5 | `IsLeftDerivedValueAt` | left derivable at K |
| SGA | 4 XVII 1.2.1 | `IsRightDerivable` | (iii) |
| SGA | 4 XVII 1.2.1 | `ComputesRightDerived` |  |
| SGA | 4 XVII 5.5.5 | `ComputesRightDerived` |  |
| SGA | 4 XVII 5.5.5 | `ComputesLeftDerived` |  |
| SGA | 4 VI 6.5 | `isFiltered_under_of_hasLeftCalculusOfFractions` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/DefinedAt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 21 are kept. The 10 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.IsLeftDerivable`, `CategoryTheory.Functor.IsLeftDerivedValueAt.isLimit`, `CategoryTheory.Functor.computesLeftDerived_iff`, `CategoryTheory.Functor.exists_isLeftDerivedValueAt_iff`, `CategoryTheory.Functor.isLeftDerivedValueAt_iff`, `CategoryTheory.MorphismProperty.instIsEquivalenceOverTopFullSubcategoryOverHomOverToCostructuredArrow`, `CategoryTheory.MorphismProperty.overEquivCostructuredArrow`, `CategoryTheory.MorphismProperty.overToCostructuredArrow`, `CategoryTheory.MorphismProperty.overToCostructuredArrow_map`, `CategoryTheory.MorphismProperty.overToCostructuredArrow_obj_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
