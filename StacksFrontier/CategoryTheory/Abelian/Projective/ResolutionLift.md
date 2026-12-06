# Exactness at the augmentation of a nonnegative resolution

Module `StacksFrontier.CategoryTheory.Abelian.Projective.ResolutionLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Q : ChainComplex C ℕ` be a complex in an abelian category with an augmentation `ε : Q ⟶ Z[0]`. `d_one_zero_comp_f_zero` says that `Q.d 1 0 ≫ ε.f 0 = 0`. If `ε` is a quasi-isomorphism, `exact₀_and_epi_of_quasiIso` says that `Q₁ → Q₀ → Z` is exact and `ε.f 0` is an epimorphism; it is the short-complex form of the isomorphism on degree-zero homology. `epi_f_zero_of_quasiIso` records the epimorphism as an instance. No projectivity hypothesis is used.

The module docstring also announces exactness in positive degrees, lifts of projective resolutions into such a resolution and their homotopy uniqueness; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/Projective/ResolutionLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 4 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
