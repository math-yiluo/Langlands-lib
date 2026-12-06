# Injective amplitude under derived coextension

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring homomorphism `f : A →+* B` (rings in one universe, no finiteness or Noetherian hypothesis), derived coextension `RHom_A(B, −)` does not increase injective amplitude.

## Main results

- `Dualizing.injective_coextendScalars_obj` (Stacks Tag 08XR): `Hom_A(B, M)` is an injective `B`-module for every injective `A`-module `M`, because coextension is right adjoint to the exact restriction of scalars.
- `Dualizing.injective_coextendComplex_obj_X`, `Dualizing.isStrictlyGE_coextendComplex_obj`, `Dualizing.isStrictlyLE_coextendComplex_obj`: degreewise coextension sends a complex of injectives to one, in the same degrees.
- `Dualizing.isIso_app_of_isKInjective`, `Dualizing.rightDerivedCoextendObjIso`: for any right derived functor `RF` of coextension (given with its structure map `α`) and a K-injective complex `I`, `RF(I) ≅ Hom_A(B, I)`.
- `Dualizing.hasInjectiveAmplitude_obj`: such an `RF` sends an object of injective amplitude in `[a, b]` to one of injective amplitude in `[a, b]`, since a bounded complex of injectives is K-injective.
- `Dualizing.hasInjectiveAmplitude_derivedHom_obj`, `Dualizing.hasFiniteInjectiveDimension_derivedHom_obj`: the same for the canonical functor `Dualizing.derivedHom f`, and hence finite injective dimension is preserved.

The file also proves that cohomology vanishes outside the degrees of a bounded complex (`Dualizing.isZero_homologyFunctor_obj_q_obj_of_isStrictlyGE`, `…_of_isStrictlyLE`), so an object of finite injective dimension is cohomologically bounded (`Dualizing.isBounded_of_hasInjectiveAmplitude`, `Dualizing.isBounded_of_hasFiniteInjectiveDimension`), and a dualizing complex over a Noetherian ring lies in `D⁺_Coh(A)` (`Dualizing.derivedCategoryBPlus_of_isDualizingComplex`).

The module docstring also lists a finite-injective-dimension statement for an arbitrary right derived functor, which the file does not hold.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08XR](https://stacks.math.columbia.edu/tag/08XR) | `injective_coextendScalars_obj` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.hasFiniteInjectiveDimension_obj`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
