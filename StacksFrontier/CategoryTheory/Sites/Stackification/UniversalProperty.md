# Factoring maps into sheaves through local bijections

Module `StacksFrontier.CategoryTheory.Sites.Stackification.UniversalProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let φ:P→Q be locally injective and locally surjective, and let ψ:P→T with T a sheaf of types. The theorem `existsUnique_hom_of_isLocallyBijective` gives a unique factorization of ψ through φ. A section of Q can be lifted locally to P; equal images under φ give local equality in P and hence equality of their ψ-images in the separated sheaf T. The images of local lifts therefore glue uniquely, defining the new map and ensuring its compatibility with restrictions. This uses the sheaf condition directly, without requiring a sheafification functor or a universe hypothesis; the uniquely determined value of a section is `existsUnique_section`. The module docstring also announces the application to morphism presheaves of a stackification and universe-lift stability results, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.5.6 | `existsUnique_hom_of_isLocallyBijective` | Set-valued presheaves |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Stackification/UniversalProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.existsUnique_morPresheafMap_fac`, `CategoryTheory.Functor.existsUnique_morPresheafMap_fac_of_isStack`, `CategoryTheory.Presheaf.isLocallyInjective_whiskerRight_typeUliftFunctor`, `CategoryTheory.Presheaf.isLocallySurjective_of_whiskerRight_typeUliftFunctor`, `CategoryTheory.Presheaf.isLocallySurjective_whiskerRight_typeUliftFunctor`, `CategoryTheory.Presheaf.isLocallySurjective_whiskerRight_typeUliftFunctor_iff`, `CategoryTheory.Presheaf.isSheaf_whiskerRight_typeUliftFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
