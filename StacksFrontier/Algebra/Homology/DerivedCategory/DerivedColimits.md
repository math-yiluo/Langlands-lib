# Homological functors on sequential homotopy colimits

Module `StacksFrontier.Algebra.Homology.DerivedCategory.DerivedColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : ℕ ⥤ D be a system in a pretriangulated category D whose coproduct ∐ Fₙ exists, and take a distinguished triangle ∐ Fₙ → ∐ Fₙ → K → (∐ Fₙ)[1] whose first map is one minus the transition maps (K is a derived colimit of the system). `CategoryTheory.Pretriangulated.exists_iso_colimit_of_isHomotopyColimit` proves that a homological functor H : D ⥤ A preserving ℕ-indexed coproducts, with A abelian with colimits over ℕ that exist and are exact, sends K to the ordinary colimit of H ∘ F, by an isomorphism matching the coprojections (Tag 0CRK).

Applying H to the triangle and its rotations gives an exact sequence. H applied to the shift of the first map is a monomorphism, since H preserves ℕ-indexed coproducts and colimits over ℕ are exact in A. Thus H(K) is the cokernel of one minus the transition maps on ∐ H(Fₙ), which is the colimit.

`CategoryTheory.Pretriangulated.exists_iso_colimit_preadditiveCoyoneda_of_isHomotopyColimit` specializes to the functor Hom(X, -) into abelian groups for an object X such that this functor preserves ℕ-indexed coproducts: Hom(X, K) is the colimit of the Hom(X, Fₙ) (Tag 094A). The exactness of colimits over ℕ in `AddCommGrpCat` that this needs is obtained from Mathlib's AB5 instance by lowering the universe of the shape.

The triangle is a hypothesis written out, not the predicate `IsHomotopyColimit`. The module docstring also describes termwise colimits of complexes in the derived category and passage to a subsequence; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CRK](https://stacks.math.columbia.edu/tag/0CRK) | `exists_iso_colimit_of_isHomotopyColimit` |  |
| [094A](https://stacks.math.columbia.edu/tag/094A) | `exists_iso_colimit_preadditiveCoyoneda_of_isHomotopyColimit` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 3.1.1 | `hasExactColimitsOfShape_addCommGrpCat` | special case |
| SGA | 6 II 3.1 | `hasExactColimitsOfShape_addCommGrpCat` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/DerivedColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 7 are kept. The 43 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 9 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
