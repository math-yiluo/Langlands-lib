# Projective amplitude

Module `StacksFrontier.Homology.Perfect.ProjectiveAmplitude`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring `R` (not necessarily commutative) and an object `K` of `D(R)`, `HasProjectiveAmplitude K a b` means that some cochain complex `P` of `R`-modules has `Q(P) ≅ K`, every `P^i` projective, and `P` strictly zero outside `[a, b]` (`IsStrictlyGE a`, `IsStrictlyLE b`). The bounds concern terms of a representative, not just cohomology. Finite generation of the terms is not part of this predicate. The module docstring announces consequences for morphisms, splittings into truncations and a recognition of perfect objects; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/ProjectiveAmplitude.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 1 are kept. The 44 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
