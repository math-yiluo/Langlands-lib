# The homological kernel and its localization class

Module `StacksFrontier.CategoryTheory.Triangulated.Quotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a pre-triangulated category and `H : C ⥤ A` a homological functor to an abelian category. The file proves that the kernel `H.homologicalKernel` (the objects `X` with `H (X⟦n⟧) = 0` for all `n : ℤ`) is a thick subcategory, and describes its class of morphisms `H.homologicalKernel.trW`.

## Main definitions and results

- `ObjectProperty.IsSaturated P` (on a category with zero morphisms): whenever `X ⊞ Y` is isomorphic to an object of `P`, so are `X` and `Y`. `IsSaturated.of_isStableUnderRetracts` and `isSaturated_of_isStableUnderRetracts_isoClosure` deduce it from stability under retracts of `P`, respectively of its isomorphism closure.
- `Functor.isTriangulated_and_isSaturated_homologicalKernel`: `H.homologicalKernel` is pre-triangulated (`IsTriangulated`) and saturated.
- `Functor.isSaturated_homologicalKernel_and_mem_trW_iff_and_exists_lift`: assume moreover `C` triangulated (`IsTriangulated C`) and `L : C ⥤ D` a localization at `H.homologicalKernel.trW`. Then the kernel is closed under isomorphisms, pre-triangulated and saturated; the class `trW` is saturated, compatible with the triangulation, and consists of the `f` with `H.map (f⟦i⟧')` an isomorphism for every `i : ℤ`; and `H` and each `shiftFunctor C i ⋙ H` factor through `L` up to isomorphism (existence only).

Saturation comes from stability under retracts: a retract of `X` gives retracts of all `H (X⟦n⟧)`, and a retract of a zero object is zero, so no exactness is used there. The description of `trW` is Mathlib's `mem_homologicalKernel_trW_iff` for the tautological shift sequence; the factorizations are the universal property of the localization.

## Watch for

- The module docstring also announces the kernel of an exact functor, the multiplicative system of a general triangulated subcategory, the kernel of the quotient functor, the correspondence between saturated multiplicative systems and thick subcategories, bounded subcategories and the universal properties of the Verdier quotient; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05RB](https://stacks.math.columbia.edu/tag/05RB) | `IsSaturated` |  |
| [05RD](https://stacks.math.columbia.edu/tag/05RD) | `isTriangulated_and_isSaturated_homologicalKernel` |  |
| [05RM](https://stacks.math.columbia.edu/tag/05RM) | `isSaturated_homologicalKernel_and_mem_trW_iff_and_exists_lift` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 2.1.1 | `IsSaturated` | partial |
| SGA | 4½ Etat_0 2.4.1 | `isTriangulated_and_isSaturated_homologicalKernel` | thickness |
| SGA | 4½ Etat_0 2.4.1 | `homologicalKernel_trW_iff_isIso_map` | more general |
| SGA | 6 I 1.4.2 | `homologicalKernel_trW_iff_isIso_map` | partial |
| SGA | 4½ Etat_0 2.4.1 | `isSaturated_homologicalKernel_and_mem_trW_iff_and_exists_lift` |  |
| SGA | 4½ Etat_0 3.1.6 | `isSaturated_homologicalKernel_and_mem_trW_iff_and_exists_lift` | factors through quotient |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/Quotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 68 declarations of the source file 14 are kept. The 54 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 9 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 24 others belong to declarations left out.
