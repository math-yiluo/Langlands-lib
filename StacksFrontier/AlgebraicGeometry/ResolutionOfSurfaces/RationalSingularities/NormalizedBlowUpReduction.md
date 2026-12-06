# Maximal cohomology length and normalized blowup domination

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_maximal_length_normal_modification`: for a normal local domain `A` for which reduction to rational singularities is possible (a uniform finite bound on the `A`-length of first structure-sheaf cohomology over normal modifications), that length attains a maximum on some normal modification of `Spec A`. The set of attained lengths is nonempty, using the identity modification, and bounded in the natural numbers.

`exists_normalizedBlowUpSeq_dominating` restates [Stacks, Tag 0BBT]: a proper birational morphism onto a Noetherian normal Nagata scheme of dimension two is dominated, up to isomorphism, by a finite sequence of normalized blowups in closed points of that scheme (`NormalizedBlowUpSeq`); the initial normalization of the tag's chain is removed because the base is normal (`factorsAsNormalizedPointBlowups_of_normalizedBlowUpChain`). `exists_normalizedBlowUpSeq_isModification_dominating`: over the spectrum of a two-dimensional normal Nagata local domain, each modification is dominated by such a sequence whose total space is normal and whose structure morphism is a modification.

The file also checks that the blowup steps (`isModification_normalizedBlowUp`, for a closed point that is not the only point), composites of modifications (`IsModification.comp`) and whole sequences over an integral, normal, locally Noetherian Nagata base of dimension two (`NormalizedBlowUpSeq.isModification`) are modifications; `surjective_of_isProper_of_isBirational` gives surjectivity of proper birational morphisms onto integral schemes. It does not assert projectivity of the sequence, nor rational singularity of its local rings, which the module docstring's opening paragraph announces.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.2.9 | `surjective_of_isProper_of_isBirational` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedBlowUpReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
