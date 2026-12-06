# Epimorphisms of abelian sheaves are locally surjective

Module `StacksFrontier.CategoryTheory.Sites.LocalImageSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume abelian sheafification exists and is left exact. For a morphism `g : F ⟶ G` of abelian sheaves on (C, J), `epi_localSurjective` says that if g is epic, every section of G lifts along g on a covering sieve. It does not assert surjectivity on sections over each object.

The local image consists of sections admitting local lifts. Common refinements make these sections a subgroup under addition and negation; the transitivity axiom and gluing in G make the resulting subpresheaf a sheaf. The morphism factors through its inclusion, which is monic and inherits epicity from g. In the abelian-sheaf setting this inclusion is invertible, so all sections are locally in the image.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/LocalImageSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Sites.LocalImage.isLocallySurjective_toSheafify`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
