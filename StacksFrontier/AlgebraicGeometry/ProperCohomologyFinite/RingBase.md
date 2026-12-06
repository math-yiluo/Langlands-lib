# Coherence from finite cohomology over a Noetherian ring

Module `StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.RingBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any ring map R → A of commutative rings, `moduleFinite_of_compHom` shows that an A-module finite after restriction to R is finite over A: any finite R-spanning family spans over A. There is no surjectivity hypothesis in this direction.

For A Noetherian, f : X → Spec A quasi-compact and quasi-separated, and F quasi-coherent, `isCoherent_rightDerived_of_moduleFinite_cohomology_ringBase` concludes that Rⁿf_*F is coherent if Hⁿ(X, F) is finite over A with the scalar action induced by f. Here the finiteness comparison passes through A ≅ Γ(Spec A, 𝒪), then uses the affine-base criterion. Properness is not required for this conditional result. The module docstring also announces Tag 02O6 over a ring base from coherence of Rⁿf_*F, the resulting equivalence, the case of a finite morphism and the variants in the ℤ-indexing; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/RingBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperCohomologyFinite.forall_moduleFinite_cohomology_ringBase_iff_forall_isCoherent_rightDerived`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinitePlus_cohomology_ringBase_of_isCoherent`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinitePlus_cohomology_ringBase_of_isFinite`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinitePlus_of_moduleFinite`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_ringBase_iff_isCoherent`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_ringBase_of_isCoherent`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_ringBase_of_isFinite`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_ringBase_of_isFiniteType`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
