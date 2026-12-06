# Immersions from high powers of an ample module

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.AmbientImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The unit ideal defines the empty closed subscheme (`Stacks.SectionsVanishingOnSubscheme.isEmpty_subscheme_top`), whose open complement is all of X (`openComplement_top`, `isIso_openComplement_top_ι`). Every global section of every integer tensor power of an invertible module vanishes on that empty subscheme (`vanishingSections_top_eq_top`).

If X is nonempty and proper over a field k, and L is ample and invertible, `exists_bound_isImmersive_ambientFamilyDivisors` gives an integer threshold such that for every exponent above or equal to it there is a finite nonempty basis of the complete section space that generates the power and in which the complete linear system `ambientFamilyDivisors` is immersive, that is, defines an immersion into projective space (hypotheses (2) and (3) of Stacks Tag 0FD6). The proof is Stacks Tag 0FD5 at the unit ideal: apply the generation and immersion result off the support of the unit ideal, then identify the complement with X and the vanishing section space with the full space. Properness gives finite dimension, while generation at a point of the nonempty X supplies a nonzero section.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/AmbientImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
