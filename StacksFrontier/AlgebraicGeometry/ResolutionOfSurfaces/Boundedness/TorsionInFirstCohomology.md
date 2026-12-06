# Torsion in first cohomology from the connecting map

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.TorsionInFirstCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Multiplication by a global section b on a sheaf of modules (`AlgebraicGeometry.Scheme.smulEnd`) induces multiplication by b on every right-derived global-sections functor: `AlgebraicGeometry.Scheme.rightDerived_sectionsFunctor_map_smulEnd`. The proof extends multiplication degreewise to an injective resolution (`Stacks.Cohomology.endComplex`) and uses its compatibility with the augmentation.

For X → Spec A, suppose 0 ⟶ 𝒪_X ⟶ 𝒪_X ⟶ C ⟶ 0 is short exact with first map multiplication by a ∈ A (`AlgebraicGeometry.baseSmulModules`). Then `exists_connecting_firstCohomology` produces an A-linear map H⁰(X, C) → H¹(X, 𝒪_X), both regarded as A-modules (`globalSectionsAsBaseModule`, `firstCohomologyAsBaseModule`). Its kernel is the image of H⁰(X, 𝒪_X), and its image is precisely the submodule killed by a. The map is obtained from the long exact sequence of the derived functors of global sections, with R⁰Γ identified with Γ, so the statement is existential in it.

The module docstring also announces that the a-torsion of H¹(X, 𝒪_X) and the cokernel of H⁰(X, 𝒪_X) → H⁰(X, C) have equal length; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/TorsionInFirstCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.length_torsionBy_firstCohomology_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
