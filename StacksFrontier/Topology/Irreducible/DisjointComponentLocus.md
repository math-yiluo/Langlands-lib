# The disjoint locus of irreducible components

Module `StacksFrontier.Topology.Irreducible.DisjointComponentLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Deleting from a space the pairwise intersections of a family of sets leaves a locus on which each point lies on at most one member. The file defines this locus and its pieces and proves that they are open when the family is a finite closed cover, in particular for a finite enumeration of all the irreducible components.

## Main definitions and results

In `Stacks.Topology.Irreducible`, for an indexed family Z : ι → Set X, `disjointLocus Z` is the set of points lying in no Zᵢ ∩ Zⱼ with i ≠ j; `mem_disjointLocus` unfolds it and `disjointLocus_eq_compl` writes it as the complement of ⋃_{i ≠ j} Zᵢ ∩ Zⱼ. The piece `componentPart Z i` is `disjointLocus Z ∩ Z i`, with `mem_componentPart` and `componentPart_subset`. These need no topology. If the Zᵢ cover X, `componentPart_eq_diff` writes the piece at i as the locus minus the union of the Zⱼ with j ≠ i.

- `isOpen_disjointLocus`: for finite ι and closed Zᵢ, the locus is open, being the complement of a finite union of closed sets.
- `isOpen_componentPart`: for finite ι and a closed cover, each piece is open in X, not only in the locus, by the description of `componentPart_eq_diff`.
- `eq_of_isGenericPoint_mem`: if a generic point of an irreducible component Z lies on an irreducible component W, then Z = W; the closure of the point lies in W, and Z is maximal.
- `iUnion_eq_univ_of_forall_exists_eq`: a family in which every irreducible component of X occurs covers X.

For an equivalence e between ι and the subtype of irreducible components of X, `componentsOfEquiv e` is the corresponding family; `exists_componentsOfEquiv_eq` and `iUnion_componentsOfEquiv` show that every component occurs and that the family covers X, and `isOpen_componentPart_componentsOfEquiv` makes its pieces open when ι is finite.

## Watch for

The module docstring also announces that the locus is dense when every member has a generic point, that the pieces are pairwise disjoint and cover the locus, and that each piece is dense in its component (Tags 004V and 004W); the file proves none of these.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.6 | `eq_of_isGenericPoint_mem` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Irreducible/DisjointComponentLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 15 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
