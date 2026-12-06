# Homology under an exact functor

Module `StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive exact functor E : A ⥤ B between abelian categories, `exactHomologyIso` is the natural isomorphism Hⁿ(E K) ≅ E(Hⁿ K) for integer cochain complexes K; its components use preservation of the homology of each three-term short complex. The isomorphism descends to homotopy categories by the universal property of the homotopy quotient (`quotHomologyIso`, `homotopyHomologyIso`). Separately, `mapHomotopyCategoryIso` sends an isomorphism between additive functors of preadditive categories to an isomorphism of the induced functors on homotopy categories.

For additive F : A ⥤ P and exact E : P ⥤ G between abelian categories, with chosen derived categories for P and G, `derivedSourceIso` identifies E ∘ H^q ∘ Qh ∘ K(F) with H^q ∘ Qh ∘ K(F ⋙ E) as functors out of K(A). Here K(−) is the induced functor on homotopy categories of integer cochain complexes and Qh is `DerivedCategory.Qh` for P, respectively G. It uses the homotopy comparison and the factorizations of homology through Qh. This is a comparison on the source homotopy category, not a claim about derived functors of F.

The comparison on the derived category, the statement about the identity functor and the compatibilities with classes of cycles, all listed in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/HomotopyCategory/ExactFunctorHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 5 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
