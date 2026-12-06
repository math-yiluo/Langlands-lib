# Cohomological conditions and the vanishing setup for modifications

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a domain A, `LerayFirstCohomologyExact` asks that for any two normal modifications `X′ → X → Spec A` there be an injective A-linear map on first structure-sheaf cohomology, with surjectivity implying trivial global sections of `R¹g_* 𝒪_X′` for `g : X′ → X`. `FlatBaseChangeFirstCohomologyVanishing` asks that vanishing of `R¹g_* 𝒪_X′` for proper g imply first-cohomology vanishing on each base change to a stalk spectrum. `NormalModificationIsIsoAwayFromClosedPoint` is the proposition that a normal modification of an integral stalk spectrum at a closed point of a normal modification over A becomes an isomorphism over the inverse image of the punctured open. These are predicates.

`surjective_of_injective_of_length_le` uses length additivity and cancellation of a finite length to show that an injection from a finite-length module into a module of no greater length has zero cokernel. `isZero_of_generatingSections_of_subsingleton_sections` shows that a sheaf with a family of global generators and trivial global sections is zero, since the generator epimorphism is zero. `vanishingSituationOfModification` takes a modification of the spectrum of a two-dimensional Noetherian normal local domain and enumerates the irreducible components of its Noetherian special fibre.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedBlowUpRationalSingularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 6 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BlowUpIsQuasiProjective`, `AlgebraicGeometry.NormalizedBlowUpSeq.isProjectiveMorphism`, `AlgebraicGeometry.SpreadOutIsNormalModificationOverSpec`, `AlgebraicGeometry.exists_isAmple_of_isProjectiveMorphism`, `AlgebraicGeometry.exists_normalizedBlowUpSeq_definesRationalSingularity_stalk`, `AlgebraicGeometry.isFiniteType_of_isLocallyNoetherian`, `AlgebraicGeometry.isProjectiveMorphism_of_isFinite`, `AlgebraicGeometry.isProjectiveMorphism_of_isQuasiProjective`, `AlgebraicGeometry.isQuasiProjective_of_isFinite`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
