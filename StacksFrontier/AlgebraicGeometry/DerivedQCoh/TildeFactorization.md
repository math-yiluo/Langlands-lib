# Factorization through the derived quasi-coherent comparison

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.TildeFactorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instance `hasDerivedCategoryQuasicoherent` gives, for any scheme X, a locally small model of D(QCoh(𝒪_X)), the quasi-coherent modules being Grothendieck abelian; all derived categories here are the locally small models. For R commutative, `derivedTildeEquivCompComparisonIso` identifies affine derived sheafification `derivedTilde R`, D(R) → D_QCoh(𝒪_{Spec R}), with the composite of D(R) ≌ D(QCoh(𝒪_{Spec R})) and the comparison functor `derivedQuasicoherentComparison` to the full subcategory of D(𝒪_{Spec R}) of objects with quasi-coherent cohomology. The proof composes the two functor comparisons after inclusion into the ambient derived category, then lifts the resulting isomorphism back through the fully faithful inclusion.

`derivedTilde_isEquivalence_iff_comparison` cancels the first equivalence, so derived sheafification is an equivalence exactly when the comparison is. `derivedTilde_isEquivalence` is the implication from right to left: it takes the equivalence of the comparison functor as a hypothesis, which is not proved here. The functor `tildeSheafOfModules` that the module docstring lists as a main definition is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/TildeFactorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.DerivedQCoh.tildeSheafOfModules`, `Stacks.DerivedQCoh.tildeSheafOfModules_additive`, `Stacks.DerivedQCoh.tildeSheafOfModules_preservesFiniteColimits`, `Stacks.DerivedQCoh.tildeSheafOfModules_preservesFiniteLimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
