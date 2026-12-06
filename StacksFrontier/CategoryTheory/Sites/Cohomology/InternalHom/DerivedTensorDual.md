# Derived dual and its canonical map to internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedTensorDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site whose topology admits sheafification of abelian groups and satisfies `WEqualsLocallyBijective`. The derived dual Lᵛ = `derivedDual X L` is the derived internal Hom from L to the structure sheaf in degree zero. `derivedInternalHomOfBifunctor` is the derived internal Hom datum (Stacks 0A97) whose bifunctor is RSheafHom(−,−) itself (`derivedInternalHomOfBifunctor_hom`). For a supplied derived tensor datum `T`, and assuming the sheaf tensor product is additive in each variable and the tensor bicomplex of any two complexes exists, `derivedTensorDualToSheafHom` constructs M ⊗ᴸ Lᵛ → RSheafHom(L,M). It first identifies M with RSheafHom(O,M), then applies composition of derived internal Homs (Stacks 0A98) with intermediate object O.

The module docstring also announces the induced map on degree-zero global hypercohomology and naturality statements in M; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JD](https://stacks.math.columbia.edu/tag/08JD) | `derivedTensorDualToSheafHom` | the canonical map |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedTensorDualGlobalSectionsMap`, `AlgebraicGeometry.RingedSite.derivedTensorDualGlobalSectionsMap_apply`, `AlgebraicGeometry.RingedSite.derivedTensorDualSectionsMap`, `AlgebraicGeometry.RingedSite.derivedTensorDualSectionsMap_naturality`, `AlgebraicGeometry.RingedSite.derivedTensorDualSections_naturality`, `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom_eq_composition`, `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
