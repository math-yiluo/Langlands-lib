# Shift coherence and exactness of internal and derived Hom

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomCommShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be DG algebras over a commutative ring R, with algebras and modules in one universe, and N a right DG B-module with a compatible left DG A-action. The internal Hom functor P ↦ Hom^•_B(N, P) (`homModuleFunctor`, from another file) has sign-free target-shift comparisons Hom^•_B(N, P)[k] ≅ Hom^•_B(N, P[k]). The file proves their zero and addition coherences: the structural composites `shiftZeroCompare` and `shiftAddCompare` have the characterizing property of the comparison (`isShiftComparison_shiftZeroCompare`, `isShiftComparison_shiftAddCompare`), checked on values of homogeneous elements. This gives the commutation-with-shift instances `DifferentialGradedModule.homModuleFunctorCommShift` on DG modules and `homHomotopyCategoryFunctorCommShift` on homotopy categories, the latter transported from the descent `homHomotopyLift` along `homHomotopyLiftIso`. The file also equips derived Hom with its shift comparison (`derivedHomFunctorCommShift`), so that the derived comparison transformation respects shifts (`derivedHomComparisonCommShift`).

Postcomposing the splittings of an admissible short exact sequence gives splittings of its image. The calculation of the connecting map, read through the shift comparison (`homPostcomp_connectingHom`), identifies the functorial image of the associated triangle with a triangle of the image sequence (`homMapTriangleIso`). This gives the triangulated instance `homHomotopyCategoryFunctor_isTriangulated` for internal Hom K(B) ⥤ K(A).

For derived Hom, every object of D(B) is represented by one right orthogonal to the acyclic modules (`exists_rightOrthogonal_resolution`, from the property (I) resolutions via `exists_quasiIso_rightOrthogonal_acyclic`). A morphism can be lifted between such representatives; its distinguished triangle stays in that class, where the derived comparison is invertible. Mathlib's `Functor.isTriangulated_of_leftExtension` then gives `derivedHomFunctor_isTriangulated`: R Hom(N, −) : D(B) ⥤ D(A) is triangulated.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LH](https://stacks.math.columbia.edu/tag/09LH) | `homHomotopyCategoryFunctor_isTriangulated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomCommShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 32 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.homModuleFunctor_commShiftIso_hom_app`, `DifferentialGradedModule.homModuleFunctor_map_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
