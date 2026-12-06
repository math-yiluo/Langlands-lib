# Derived subcategories defined by cohomology

Module `StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a class B of objects of an abelian category A, `derivedCategoryB B` is the class of objects of D(A) whose cohomology belongs to B in every degree. The file also defines cohomological boundedness below and above, the bounded-below class `derivedCategoryBPlus B`, and the bounded class `derivedCategoryBBounded B`. These bounds mean vanishing of cohomology, not termwise vanishing of a representative.

A weak Serre class (`WeakSerre.IsWeakSerre`) is a class B closed under isomorphisms, nonempty, and containing the middle term of every five-term exact sequence (`WeakSerre.Exact5`) whose four outer terms lie in B; it contains every zero object (`zero_mem_of_isWeakSerre`). For such B the cohomology condition is invariant under isomorphism and shifts, contains zero, and passes from the outer terms of a distinguished triangle to its middle term (`derivedCategoryB_mem_obj₂_of_distinguished`). The last step uses the weak Serre property on a five-term portion of the cohomology exact sequence. This gives the triangulated class `derivedCategoryB_isTriangulated`. Boundedness conditions likewise pass through triangles by cohomology vanishing, and the intersection with boundedness below is triangulated (`derivedCategoryBPlus_isTriangulated`). The bounded class is only shown invariant under isomorphism; the file does not identify these subcategories with a derived category of B itself.

The module docstring and the statement list in the file also announce results that are not in this file: the functor from D(A) to the derived category of a Serre quotient and when it is a localization, the comparison of D⁻(B) with D⁻_B(A), saturation, the bounded-above class, and triangulatedness of the bounded class.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 Vbis 2.4.1 | `derivedCategoryB` | partial |
| SGA | 4 Vbis 2.4.2 | `derivedCategoryB` | partial |
| SGA | 4 XVII 5.1.13 | `derivedCategoryB` | more general |
| SGA | 4½ Dualite 1.1 | `derivedCategoryB` | more general |
| SGA | 5 I App.1.1 | `derivedCategoryB` | more general |
| SGA | 5 I App.1.2 | `derivedCategoryB` |  |
| SGA | 5 III 6.1 | `derivedCategoryB` | more general |
| SGA | 5 IIIB 6.1 | `derivedCategoryB` | more general |
| SGA | 6 II 3.7 | `derivedCategoryB` | more general |
| SGA | 6 IV 1.6 | `derivedCategoryB` |  |
| EGA | 0 11.2.1 | `IsBoundedBelow` | special case |
| SGA | 4 Vbis 1.3.8 | `IsBoundedBelow` | partial |
| SGA | 4 Vbis 2.4.1 | `IsBoundedBelow` |  |
| SGA | 4½ Etat_0 1.2.3 | `IsBoundedBelow` |  |
| SGA | 4½ Etat_0 3.1.3 | `IsBoundedBelow` |  |
| EGA | 0 11.2.1 | `IsBoundedAbove` | special case |
| SGA | 4½ Etat_0 1.2.3 | `IsBoundedAbove` |  |
| SGA | 4½ Etat_0 3.1.3 | `IsBoundedAbove` |  |
| SGA | 4½ Rapport 4.1 | `IsBoundedAbove` |  |
| SGA | 4½ Etat_0 1.2.3 | `IsBounded` |  |
| SGA | 4½ Etat_0 3.1.3 | `IsBounded` |  |
| SGA | 4½ Rapport 4.1 | `IsBounded` |  |
| SGA | 6 IV 2.1 | `IsBounded` | partial |
| SGA | 4 Vbis 1.3.8 | `derivedCategoryBPlus` | more general |
| SGA | 4 Vbis 2.4.1 | `derivedCategoryBPlus` |  |
| SGA | 4 Vbis 2.4.2 | `derivedCategoryBPlus` | more general |
| SGA | 4½ Rapport 4.1 | `derivedCategoryBPlus` | more general |
| SGA | 6 II 3.5 | `derivedCategoryBPlus` | more general |
| SGA | 6 I 1.1.5 | `derivedCategoryBBounded` | partial |
| SGA | 6 IV 1.6 | `derivedCategoryBBounded` |  |
| SGA | 5 I App.1.2 | `derivedCategoryB_isTriangulated` | more general |
| SGA | 6 IV 1.6 | `derivedCategoryB_isTriangulated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/SerreSubcategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 133 declarations of the source file 54 are kept. The 79 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 9 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 32 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 14 others belong to declarations left out.
