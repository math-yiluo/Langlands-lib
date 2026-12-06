# Cohomology sheaves of a derived pushforward vanishing on a basis

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ConnectivityOnABasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`), ℬ a basis of the topology of Y (`Opens.IsBasis B`) and K an object of the unbounded derived category D(𝒪_X), with standard models of the derived categories (a local instance). `isZero_homologyDerivedPushforward_of_isBasis` proves, for a fixed degree i: if H^i(f⁻¹V, K) = 0 for every V ∈ ℬ, then the i-th cohomology sheaf of Rf_*K is zero. The statement holds degree by degree, with no sign condition on i; Tag 0D66 applies it to negative degrees.

The proof writes the cohomology sheaf as the sheafification of the presheaf V ↦ H^i(f⁻¹V, K) (`higherDirectImageIsoSheafifyPreimageCohomology` and `preimageCohomologyEvaluationIso`) and uses that a presheaf of modules vanishing on a basis has zero sheafification (the private lemma `isZero_sheafification_of_isBasis`).

The module docstring also announces the extension of the vanishing to all opens, the sheaf property of V ↦ H^0(f⁻¹V, K) and part (2) of Tag 0D66 about Hom and Ext; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D66](https://stacks.math.columbia.edu/tag/0D66) | `isZero_homologyDerivedPushforward_of_isBasis` | negative_sheaves |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ConnectivityOnABasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.UnboundedHigherDirectImage.derivedPreimageHomPresheafValueEquiv`, `Stacks.Cohomology.UnboundedHigherDirectImage.isSheaf_derivedPreimageHomPresheaf`, `Stacks.Cohomology.UnboundedHigherDirectImage.isSheaf_zerothDerivedPreimageCohomologyPresheaf`, `Stacks.Cohomology.UnboundedHigherDirectImage.isZero_homologyDerivedPreimageSections_homSheafObject_iff`, `Stacks.Cohomology.UnboundedHigherDirectImage.isZero_homologyDerivedPreimageSections_of_isBasis`, `Stacks.Cohomology.UnboundedHigherDirectImage.preimageRestrict`, `Stacks.Cohomology.UnboundedHigherDirectImage.preimageSectionsHomologyEquivShiftedHom`, `Stacks.Cohomology.UnboundedHigherDirectImage.preimageSectionsKInjectiveIso`, `Stacks.Cohomology.UnboundedHigherDirectImage.subsingleton_shiftedHom_preimageRestrict_of_isBasis`.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
