# Countable direct sums in derived categories of module presheaves

Module `StacksFrontier.CategoryTheory.Sites.Modules.DerivedCountableCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`hasExactCountableDirectSums_of_isGrothendieckAbelian` obtains exact countable direct sums in a Grothendieck abelian category by restricting its coproduct existence and AB4 exactness to discrete countable diagrams. For a presheaf of rings `O`, `presheafOfModules_hasExactCountableDirectSums` applies this to presheaves of `O`-modules with module universe `max u v r t`, above the site and ring universes, using their Grothendieck abelian structure. Assuming the derived category, `derivedCategoryQ_preservesCountableCoproducts` applies exactness to show that localization of cochain complexes at quasi-isomorphisms preserves coproducts indexed by a countable type `J : Type`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 3.1.1 | `presheafOfModules_hasExactCountableDirectSums` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/DerivedCountableCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
