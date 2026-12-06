# Strictly perfect complexes are closed under mapping cones

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.ConeOfAMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a sheaf of rings `R` (sections in universe `w`) on a site admitting weak sheafification of abelian groups with `WEqualsLocallyBijective`, `IsDirectSummandOfFiniteFree F` asks for `n` and maps `i`, `r` with `i ≫ r = 𝟙` between `F` and the free module `SheafOfModules.free (ULift (Fin n))`, both raised by `moduleULift` to the common universe `max m w`. `isDirectSummandOfFiniteFree_iff_free` shows that when the module universe equals `w` this is the plain retract condition, the lift being fully faithful. `IsDirectSummandOfFiniteFree.of_iso` transports the retract across an isomorphism, and `IsDirectSummandOfFiniteFree.biprod` gives it for `F ⊞ G` from retracts of `O^{⊕a}` and `O^{⊕b}`, using `O^{⊕a} ⊞ O^{⊕b} ≅ O^{⊕(a+b)}`.

`IsStrictlyPerfect` means that only finitely many terms are nonzero and every term is a finite-free summand. For a map `f : A ⟶ B` of strictly perfect complexes with the homotopy cofiber available, `mappingCone_isStrictlyPerfect` shows that `CochainComplex.mappingCone f` is strictly perfect, using `Cone(f)^i ≅ A^{i+1} ⊞ B^i`. This gives both the finite set of possible nonzero degrees and the termwise retract condition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08FM](https://stacks.math.columbia.edu/tag/08FM) | `mappingCone_isStrictlyPerfect` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/ConeOfAMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
