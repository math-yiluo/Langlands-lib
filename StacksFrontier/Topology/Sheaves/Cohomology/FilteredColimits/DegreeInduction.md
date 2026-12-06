# Cohomology and filtered colimits: the induction on the degree

Module `StacksFrontier.Topology.Sheaves.Cohomology.FilteredColimits.DegreeInduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : Type u` be a topological space and `R` a `RingCat.{u}`-valued sheaf on it, with sheafification for abelian groups, `WEqualsLocallyBijective` and enough injectives in `SheafOfModules.{u} R`. Let U be an open of X and I a small filtered category in `Type u`; write Hᑫ(U, −) for `Hfunctor R U q`. Both theorems conclude that for every system F : I ⥤ Mod(𝒪_X) and every q the canonical map colimᵢ Hᑫ(U, Fᵢ) → Hᑫ(U, colimᵢ Fᵢ) (`colimit.post`) is an isomorphism, and both assume that Hⁿ⁺¹(U, colimᵢ Eᵢ) = 0 for every n and every system E of injective modules.

- `isIso_colimit_post_Hfunctor_of_degreeZero_of_isZero` also assumes the degree-zero comparison is an isomorphism for every system.
- `isIso_colimit_post_Hfunctor_of_preservesColimitsOfShape` assumes instead that F ↦ F(U) preserves colimits of shape I, and uses H⁰(U, −) ≅ Γ(U, −).

The first is the induction on q of Tag 01FF, run by `CategoryTheory.DeltaFunctor.isIso_colimit_post_of_isIso_zero` on `cohomologyDeltaFunctor R U`. Quasi-compactness appears nowhere: in Tag 01FF it serves to supply the two hypotheses (Tags 009F, 01EW).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/DegreeInduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
