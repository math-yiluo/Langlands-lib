# Target quasi-isomorphisms for locally finite-free single terms

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.LocallyFiniteFreeSummandSource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The property `IsLocallyFiniteFreeSummand` asks for a family covering the final object on whose slices the module sheaf is a retract of a finite sum of structure modules. If A has this property and is placed in degree k, then `homMap_single_quasiIso_of_isLocallyFiniteFreeSummand` proves that ordinary internal Hom out of A in that degree preserves quasi-isomorphisms of targets.

The proof uses `restrictSingleIso` to place the restricted module in the same degree. The global finite-free-summand result applies on the slices and is carried back along the restriction isomorphism of internal Hom complexes (`sheafHomRestrictionComplexIso`), and exact restriction and the locality of cohomological isomorphisms give the claim on the site.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 II 2.0 | `IsLocallyFiniteFreeSummand` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocallyFiniteFreeSummandSource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
