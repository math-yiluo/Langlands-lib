# Cohomology and homogeneous pieces for graded proper cohomology

Module `StacksFrontier.AlgebraicGeometry.GradedProperCohomology.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The abbreviation `cohomologyOf` takes the p-th right derived functor of global sections of an 𝒪_X-module, giving `Hᵖ(X,N)` as a module over the ring of global functions. For a morphism `g : Y ⟶ Spec R`, `specAlgebraRingHom` composes the identification of R with the global functions of `Spec R` with the map g induces on global functions; restriction of scalars gives the R-action. The proposition `Tag02O6` (a statement, not proved in this file) says finiteness of cohomology of coherent modules on schemes proper over a Noetherian ring.

For a graded module F over a graded sheaf algebra, `pieceModule` reads a homogeneous piece as a module on the scheme and `gradedCohomologySum` is the direct sum `⨁ₙ Hᵖ(X,Fₙ)` over integer grades in a fixed cohomological degree p. It gives the underlying type, not an action of a graded base ring. The file sets up these objects; the finiteness, the twists of the pieces and the uniform twist vanishing described in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedProperCohomology/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.GradedProperCohomology.exists_isZero_pieceTwistCohomology`, `Stacks.AlgebraicGeometry.GradedProperCohomology.pieceTwist`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
