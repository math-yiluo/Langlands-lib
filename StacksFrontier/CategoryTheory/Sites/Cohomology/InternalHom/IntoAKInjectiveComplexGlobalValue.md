# The localization equivalence on a represented morphism

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.IntoAKInjectiveComplexGlobalValue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a chain map f : K ⟶ I with K-injective target I in an abelian category with a derived category, `homotopyHomDerivedCategoryEquiv_quotient_map` shows that the Hom equivalence `homotopyHomDerivedCategoryEquiv` sends the homotopy class of f to `Q.map f`. The proof uses naturality of the comparison between the quotient directly from complexes and the one through the homotopy category, then cancels the comparison isomorphisms.

The module docstring announces the evaluation of the global identification of Tag 0A94 at the class of a morphism of complexes, with the global sections, cycles and classes it uses; none of these is in the file, which holds only the lemma above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplexGlobalValue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 1 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
